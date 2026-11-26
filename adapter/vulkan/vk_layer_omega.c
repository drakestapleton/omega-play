/*
 * SPDX-License-Identifier: Apache-2.0
 * adapter/vulkan/vk_layer_omega.c
 *
 * Official Khronos Vulkan implicit layer (`VK_LAYER_OMEGA_play`) using standard
 * Vulkan C ABI typedefs so it builds cleanly with `gcc -shared -fPIC` and zero
 * external Vulkan SDK header dependency.
 *
 * Anti-cheat & safety posture:
 *   - Pure official Khronos Vulkan loader layer interface (v2 negotiate + dispatch chain).
 *   - Zero memory injection, zero LD_PRELOAD, zero game binary patching.
 *   - `vkCreateShaderModule`: deterministic FNV-1a 64-bit SPIR-V fingerprint tracking
 *     (strict pass-through of original SPIR-V bytecode).
 *   - `vkAcquireNextImageKHR`: CLOCK_MONOTONIC frame-interval telemetry + optional JIT
 *     pre-acquire pacing sleep when `OMEGA_PLAY_TARGET_HZ` is set (40/45/60/90).
 */

#define _POSIX_C_SOURCE 200809L

#include <pthread.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* ---- Minimal standard Khronos Vulkan 1.3 C ABI typedefs ---- */

typedef int32_t  VkResult;
typedef uint32_t VkFlags;
typedef uint32_t VkBool32;
typedef uint64_t VkDeviceSize;

#define VK_SUCCESS                        0
#define VK_ERROR_INITIALIZATION_FAILED   (-3)
#define VK_ERROR_LAYER_NOT_PRESENT       (-6)

typedef struct VkInstance_T       *VkInstance;
typedef struct VkPhysicalDevice_T *VkPhysicalDevice;
typedef struct VkDevice_T         *VkDevice;
typedef struct VkShaderModule_T   *VkShaderModule;
typedef struct VkSwapchainKHR_T   *VkSwapchainKHR;
typedef struct VkSemaphore_T      *VkSemaphore;
typedef struct VkFence_T          *VkFence;

typedef void (*PFN_vkVoidFunction)(void);
typedef PFN_vkVoidFunction (*PFN_vkGetInstanceProcAddr)(VkInstance instance, const char *pName);
typedef PFN_vkVoidFunction (*PFN_vkGetDeviceProcAddr)(VkDevice device, const char *pName);

typedef struct VkAllocationCallbacks VkAllocationCallbacks;

typedef struct VkBaseInStructure {
    int32_t sType;
    const struct VkBaseInStructure *pNext;
} VkBaseInStructure;

/* Khronos loader layer link info structures (vk_layer.h ABI v2) */
#define VK_STRUCTURE_TYPE_LOADER_INSTANCE_CREATE_INFO 47
#define VK_STRUCTURE_TYPE_LOADER_DEVICE_CREATE_INFO   48
#define VK_LAYER_FUNCTION_LINK                        0

typedef struct VkLayerInstanceLink {
    struct VkLayerInstanceLink *pNext;
    PFN_vkGetInstanceProcAddr   pfnNextGetInstanceProcAddr;
    PFN_vkVoidFunction          pfnNextGetPhysicalDeviceProcAddr;
} VkLayerInstanceLink;

typedef struct VkLayerInstanceCreateInfo {
    int32_t sType;
    const void *pNext;
    int32_t function;
    union {
        VkLayerInstanceLink *pLayerInfo;
        void *pOpaque;
    } u;
} VkLayerInstanceCreateInfo;

typedef struct VkLayerDeviceLink {
    struct VkLayerDeviceLink *pNext;
    PFN_vkGetInstanceProcAddr pfnNextGetInstanceProcAddr;
    PFN_vkGetDeviceProcAddr   pfnNextGetDeviceProcAddr;
} VkLayerDeviceLink;

typedef struct VkLayerDeviceCreateInfo {
    int32_t sType;
    const void *pNext;
    int32_t function;
    union {
        VkLayerDeviceLink *pLayerInfo;
        void *pOpaque;
    } u;
} VkLayerDeviceCreateInfo;

typedef struct VkInstanceCreateInfo {
    int32_t sType;
    const void *pNext;
    VkFlags flags;
    const void *pApplicationInfo;
    uint32_t enabledLayerCount;
    const char *const *ppEnabledLayerNames;
    uint32_t enabledExtensionCount;
    const char *const *ppEnabledExtensionNames;
} VkInstanceCreateInfo;

typedef struct VkDeviceCreateInfo {
    int32_t sType;
    const void *pNext;
    VkFlags flags;
    uint32_t queueCreateInfoCount;
    const void *pQueueCreateInfos;
    uint32_t enabledLayerCount;
    const char *const *ppEnabledLayerNames;
    uint32_t enabledExtensionCount;
    const char *const *ppEnabledExtensionNames;
    const void *pEnabledFeatures;
} VkDeviceCreateInfo;

typedef struct VkShaderModuleCreateInfo {
    int32_t sType;
    const void *pNext;
    VkFlags flags;
    size_t codeSize;
    const uint32_t *pCode;
} VkShaderModuleCreateInfo;

typedef struct VkNegotiateLayerInterface {
    int32_t sType;
    void *pNext;
    uint32_t loaderLayerInterfaceVersion;
    PFN_vkGetInstanceProcAddr pfnGetInstanceProcAddr;
    PFN_vkGetDeviceProcAddr   pfnGetDeviceProcAddr;
    PFN_vkVoidFunction        pfnGetPhysicalDeviceProcAddr;
} VkNegotiateLayerInterface;

typedef VkResult (*PFN_vkCreateInstance)(
    const VkInstanceCreateInfo *pCreateInfo,
    const VkAllocationCallbacks *pAllocator,
    VkInstance *pInstance);
typedef void (*PFN_vkDestroyInstance)(
    VkInstance instance,
    const VkAllocationCallbacks *pAllocator);
typedef VkResult (*PFN_vkCreateDevice)(
    VkPhysicalDevice physicalDevice,
    const VkDeviceCreateInfo *pCreateInfo,
    const VkAllocationCallbacks *pAllocator,
    VkDevice *pDevice);
typedef void (*PFN_vkDestroyDevice)(
    VkDevice device,
    const VkAllocationCallbacks *pAllocator);
typedef VkResult (*PFN_vkCreateShaderModule)(
    VkDevice device,
    const VkShaderModuleCreateInfo *pCreateInfo,
    const VkAllocationCallbacks *pAllocator,
    VkShaderModule *pShaderModule);
typedef VkResult (*PFN_vkAcquireNextImageKHR)(
    VkDevice device,
    VkSwapchainKHR swapchain,
    uint64_t timeout,
    VkSemaphore semaphore,
    VkFence fence,
    uint32_t *pImageIndex);

/* ---- Telemetry & Dispatch State ---- */

typedef struct OmegaPlayLayerStats {
    uint64_t shader_modules_seen;
    uint64_t shader_cache_hits;
    uint64_t shader_cache_misses;
    uint64_t acquires_seen;
    uint64_t last_frame_interval_ns;
    uint64_t target_frame_ns;
    uint64_t jit_sleeps_applied;
} OmegaPlayLayerStats;

#define OMEGA_SHADER_CACHE_SLOTS 256
#define OMEGA_MAX_DISPATCH       16

typedef struct InstanceEntry {
    VkInstance                instance;
    PFN_vkGetInstanceProcAddr next_gipa;
    PFN_vkDestroyInstance     next_destroy;
    PFN_vkCreateDevice        next_create_device;
} InstanceEntry;

typedef struct DeviceEntry {
    VkDevice                 device;
    PFN_vkGetDeviceProcAddr  next_gdpa;
    PFN_vkDestroyDevice      next_destroy;
    PFN_vkCreateShaderModule next_create_shader;
    PFN_vkAcquireNextImageKHR next_acquire;
} DeviceEntry;

static pthread_mutex_t g_lock = PTHREAD_MUTEX_INITIALIZER;
static InstanceEntry   g_instances[OMEGA_MAX_DISPATCH];
static DeviceEntry     g_devices[OMEGA_MAX_DISPATCH];
static uint64_t        g_shader_hashes[OMEGA_SHADER_CACHE_SLOTS];
static uint64_t        g_last_acquire_ns = 0;
static OmegaPlayLayerStats g_stats;

static uint64_t monotonic_now_ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) {
        return 0;
    }
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static uint64_t target_ns_from_env(void) {
    const char *env = getenv("OMEGA_PLAY_TARGET_HZ");
    if (!env || env[0] == '\0') {
        return 0;
    }
    long hz = strtol(env, NULL, 10);
    if (hz == 40) return 25000000ULL;
    if (hz == 45) return 22222222ULL;
    if (hz == 60) return 16666666ULL;
    if (hz == 90) return 11111111ULL;
    return 0;
}

static uint64_t fnv1a_64(const void *data, size_t len) {
    const uint8_t *p = (const uint8_t *)data;
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < len; ++i) {
        h ^= (uint64_t)p[i];
        h *= 1099511628211ULL;
    }
    return h ? h : 1ULL;
}

static InstanceEntry *find_instance_locked(VkInstance inst) {
    for (size_t i = 0; i < OMEGA_MAX_DISPATCH; ++i) {
        if (g_instances[i].instance == inst && inst != NULL) {
            return &g_instances[i];
        }
    }
    return NULL;
}

static DeviceEntry *find_device_locked(VkDevice dev) {
    for (size_t i = 0; i < OMEGA_MAX_DISPATCH; ++i) {
        if (g_devices[i].device == dev && dev != NULL) {
            return &g_devices[i];
        }
    }
    return NULL;
}

static VkLayerInstanceCreateInfo *find_instance_chain(const VkInstanceCreateInfo *pCreateInfo) {
    VkLayerInstanceCreateInfo *chain = (VkLayerInstanceCreateInfo *)pCreateInfo->pNext;
    while (chain) {
        if (chain->sType == VK_STRUCTURE_TYPE_LOADER_INSTANCE_CREATE_INFO &&
            chain->function == VK_LAYER_FUNCTION_LINK) {
            return chain;
        }
        chain = (VkLayerInstanceCreateInfo *)chain->pNext;
    }
    return NULL;
}

static VkLayerDeviceCreateInfo *find_device_chain(const VkDeviceCreateInfo *pCreateInfo) {
    VkLayerDeviceCreateInfo *chain = (VkLayerDeviceCreateInfo *)pCreateInfo->pNext;
    while (chain) {
        if (chain->sType == VK_STRUCTURE_TYPE_LOADER_DEVICE_CREATE_INFO &&
            chain->function == VK_LAYER_FUNCTION_LINK) {
            return chain;
        }
        chain = (VkLayerDeviceCreateInfo *)chain->pNext;
    }
    return NULL;
}

/* ---- Layer Hook Implementations ---- */

static VkResult omega_vkCreateInstance(
    const VkInstanceCreateInfo *pCreateInfo,
    const VkAllocationCallbacks *pAllocator,
    VkInstance *pInstance) {
    if (!pCreateInfo || !pInstance) {
        return VK_ERROR_INITIALIZATION_FAILED;
    }
    VkLayerInstanceCreateInfo *chain = find_instance_chain(pCreateInfo);
    if (!chain || !chain->u.pLayerInfo || !chain->u.pLayerInfo->pfnNextGetInstanceProcAddr) {
        return VK_ERROR_INITIALIZATION_FAILED;
    }
    PFN_vkGetInstanceProcAddr next_gipa = chain->u.pLayerInfo->pfnNextGetInstanceProcAddr;
    chain->u.pLayerInfo = chain->u.pLayerInfo->pNext;

    PFN_vkCreateInstance next_create =
        (PFN_vkCreateInstance)next_gipa(NULL, "vkCreateInstance");
    if (!next_create) {
        return VK_ERROR_INITIALIZATION_FAILED;
    }
    VkResult res = next_create(pCreateInfo, pAllocator, pInstance);
    if (res != VK_SUCCESS) {
        return res;
    }

    pthread_mutex_lock(&g_lock);
    for (size_t i = 0; i < OMEGA_MAX_DISPATCH; ++i) {
        if (g_instances[i].instance == NULL) {
            g_instances[i].instance = *pInstance;
            g_instances[i].next_gipa = next_gipa;
            g_instances[i].next_destroy =
                (PFN_vkDestroyInstance)next_gipa(*pInstance, "vkDestroyInstance");
            g_instances[i].next_create_device =
                (PFN_vkCreateDevice)next_gipa(*pInstance, "vkCreateDevice");
            break;
        }
    }
    pthread_mutex_unlock(&g_lock);
    return VK_SUCCESS;
}

static void omega_vkDestroyInstance(
    VkInstance instance,
    const VkAllocationCallbacks *pAllocator) {
    PFN_vkDestroyInstance next_destroy = NULL;
    pthread_mutex_lock(&g_lock);
    InstanceEntry *ent = find_instance_locked(instance);
    if (ent) {
        next_destroy = ent->next_destroy;
        memset(ent, 0, sizeof(*ent));
    }
    pthread_mutex_unlock(&g_lock);
    if (next_destroy) {
        next_destroy(instance, pAllocator);
    }
}

static VkResult omega_vkCreateDevice(
    VkPhysicalDevice physicalDevice,
    const VkDeviceCreateInfo *pCreateInfo,
    const VkAllocationCallbacks *pAllocator,
    VkDevice *pDevice) {
    if (!pCreateInfo || !pDevice) {
        return VK_ERROR_INITIALIZATION_FAILED;
    }
    VkLayerDeviceCreateInfo *chain = find_device_chain(pCreateInfo);
    if (!chain || !chain->u.pLayerInfo ||
        !chain->u.pLayerInfo->pfnNextGetInstanceProcAddr ||
        !chain->u.pLayerInfo->pfnNextGetDeviceProcAddr) {
        return VK_ERROR_INITIALIZATION_FAILED;
    }
    PFN_vkGetInstanceProcAddr next_gipa = chain->u.pLayerInfo->pfnNextGetInstanceProcAddr;
    PFN_vkGetDeviceProcAddr   next_gdpa = chain->u.pLayerInfo->pfnNextGetDeviceProcAddr;
    chain->u.pLayerInfo = chain->u.pLayerInfo->pNext;

    PFN_vkCreateDevice next_create =
        (PFN_vkCreateDevice)next_gipa(NULL, "vkCreateDevice");
    if (!next_create) {
        return VK_ERROR_INITIALIZATION_FAILED;
    }
    VkResult res = next_create(physicalDevice, pCreateInfo, pAllocator, pDevice);
    if (res != VK_SUCCESS) {
        return res;
    }

    pthread_mutex_lock(&g_lock);
    for (size_t i = 0; i < OMEGA_MAX_DISPATCH; ++i) {
        if (g_devices[i].device == NULL) {
            g_devices[i].device = *pDevice;
            g_devices[i].next_gdpa = next_gdpa;
            g_devices[i].next_destroy =
                (PFN_vkDestroyDevice)next_gdpa(*pDevice, "vkDestroyDevice");
            g_devices[i].next_create_shader =
                (PFN_vkCreateShaderModule)next_gdpa(*pDevice, "vkCreateShaderModule");
            g_devices[i].next_acquire =
                (PFN_vkAcquireNextImageKHR)next_gdpa(*pDevice, "vkAcquireNextImageKHR");
            break;
        }
    }
    g_stats.target_frame_ns = target_ns_from_env();
    pthread_mutex_unlock(&g_lock);
    return VK_SUCCESS;
}

static void omega_vkDestroyDevice(
    VkDevice device,
    const VkAllocationCallbacks *pAllocator) {
    PFN_vkDestroyDevice next_destroy = NULL;
    pthread_mutex_lock(&g_lock);
    DeviceEntry *ent = find_device_locked(device);
    if (ent) {
        next_destroy = ent->next_destroy;
        memset(ent, 0, sizeof(*ent));
    }
    pthread_mutex_unlock(&g_lock);
    if (next_destroy) {
        next_destroy(device, pAllocator);
    }
}

static VkResult omega_vkCreateShaderModule(
    VkDevice device,
    const VkShaderModuleCreateInfo *pCreateInfo,
    const VkAllocationCallbacks *pAllocator,
    VkShaderModule *pShaderModule) {
    PFN_vkCreateShaderModule next_fn = NULL;

    pthread_mutex_lock(&g_lock);
    DeviceEntry *ent = find_device_locked(device);
    if (ent) {
        next_fn = ent->next_create_shader;
    }
    if (pCreateInfo && pCreateInfo->pCode && pCreateInfo->codeSize >= 4) {
        uint64_t h = fnv1a_64(pCreateInfo->pCode, pCreateInfo->codeSize);
        size_t slot = (size_t)(h & (OMEGA_SHADER_CACHE_SLOTS - 1));
        g_stats.shader_modules_seen++;
        if (g_shader_hashes[slot] == h) {
            g_stats.shader_cache_hits++;
        } else {
            g_shader_hashes[slot] = h;
            g_stats.shader_cache_misses++;
        }
    }
    pthread_mutex_unlock(&g_lock);

    if (!next_fn) {
        return VK_ERROR_INITIALIZATION_FAILED;
    }
    /* Strict anti-cheat-safe pass-through: unmodified SPIR-V payload */
    return next_fn(device, pCreateInfo, pAllocator, pShaderModule);
}

static VkResult omega_vkAcquireNextImageKHR(
    VkDevice device,
    VkSwapchainKHR swapchain,
    uint64_t timeout,
    VkSemaphore semaphore,
    VkFence fence,
    uint32_t *pImageIndex) {
    PFN_vkAcquireNextImageKHR next_fn = NULL;
    uint64_t sleep_ns = 0;

    uint64_t now_ns = monotonic_now_ns();
    pthread_mutex_lock(&g_lock);
    DeviceEntry *ent = find_device_locked(device);
    if (ent) {
        next_fn = ent->next_acquire;
    }
    g_stats.acquires_seen++;
    if (g_last_acquire_ns != 0 && now_ns >= g_last_acquire_ns) {
        uint64_t dt = now_ns - g_last_acquire_ns;
        g_stats.last_frame_interval_ns = dt;
        if (g_stats.target_frame_ns > 0) {
            /* Conservative JIT pacing guard margin = 800 us */
            uint64_t margin_ns = 800000ULL;
            if (dt + margin_ns < g_stats.target_frame_ns) {
                sleep_ns = g_stats.target_frame_ns - dt - margin_ns;
                if (sleep_ns > 5000000ULL) {
                    /* Bound single-step sleep for responsiveness in synthetic tests */
                    sleep_ns = 5000000ULL;
                }
                g_stats.jit_sleeps_applied++;
            }
        }
    }
    g_last_acquire_ns = now_ns;
    pthread_mutex_unlock(&g_lock);

    if (sleep_ns > 0) {
        struct timespec req;
        req.tv_sec = (time_t)(sleep_ns / 1000000000ULL);
        req.tv_nsec = (long)(sleep_ns % 1000000000ULL);
        nanosleep(&req, NULL);
    }

    if (!next_fn) {
        return VK_ERROR_INITIALIZATION_FAILED;
    }
    return next_fn(device, swapchain, timeout, semaphore, fence, pImageIndex);
}

/* ---- Exported Khronos Loader Entry Points & Telemetry Readout ---- */

__attribute__((visibility("default")))
PFN_vkVoidFunction omega_vkGetDeviceProcAddr(VkDevice device, const char *pName) {
    if (!pName) return NULL;
    if (strcmp(pName, "vkGetDeviceProcAddr") == 0)
        return (PFN_vkVoidFunction)omega_vkGetDeviceProcAddr;
    if (strcmp(pName, "vkDestroyDevice") == 0)
        return (PFN_vkVoidFunction)omega_vkDestroyDevice;
    if (strcmp(pName, "vkCreateShaderModule") == 0)
        return (PFN_vkVoidFunction)omega_vkCreateShaderModule;
    if (strcmp(pName, "vkAcquireNextImageKHR") == 0)
        return (PFN_vkVoidFunction)omega_vkAcquireNextImageKHR;

    PFN_vkGetDeviceProcAddr next_gdpa = NULL;
    pthread_mutex_lock(&g_lock);
    DeviceEntry *ent = find_device_locked(device);
    if (ent) next_gdpa = ent->next_gdpa;
    pthread_mutex_unlock(&g_lock);

    return next_gdpa ? next_gdpa(device, pName) : NULL;
}

__attribute__((visibility("default")))
PFN_vkVoidFunction omega_vkGetInstanceProcAddr(VkInstance instance, const char *pName) {
    if (!pName) return NULL;
    if (strcmp(pName, "vkGetInstanceProcAddr") == 0)
        return (PFN_vkVoidFunction)omega_vkGetInstanceProcAddr;
    if (strcmp(pName, "vkCreateInstance") == 0)
        return (PFN_vkVoidFunction)omega_vkCreateInstance;
    if (strcmp(pName, "vkDestroyInstance") == 0)
        return (PFN_vkVoidFunction)omega_vkDestroyInstance;
    if (strcmp(pName, "vkCreateDevice") == 0)
        return (PFN_vkVoidFunction)omega_vkCreateDevice;
    if (strcmp(pName, "vkGetDeviceProcAddr") == 0)
        return (PFN_vkVoidFunction)omega_vkGetDeviceProcAddr;
    if (strcmp(pName, "vkCreateShaderModule") == 0)
        return (PFN_vkVoidFunction)omega_vkCreateShaderModule;
    if (strcmp(pName, "vkAcquireNextImageKHR") == 0)
        return (PFN_vkVoidFunction)omega_vkAcquireNextImageKHR;

    PFN_vkGetInstanceProcAddr next_gipa = NULL;
    pthread_mutex_lock(&g_lock);
    InstanceEntry *ent = find_instance_locked(instance);
    if (ent) next_gipa = ent->next_gipa;
    pthread_mutex_unlock(&g_lock);

    return next_gipa ? next_gipa(instance, pName) : NULL;
}

__attribute__((visibility("default")))
VkResult vkNegotiateLoaderLayerInterfaceVersion(VkNegotiateLayerInterface *pVersionStruct) {
    if (!pVersionStruct) {
        return VK_ERROR_INITIALIZATION_FAILED;
    }
    if (pVersionStruct->loaderLayerInterfaceVersion > 2) {
        pVersionStruct->loaderLayerInterfaceVersion = 2;
    }
    pVersionStruct->pfnGetInstanceProcAddr = omega_vkGetInstanceProcAddr;
    pVersionStruct->pfnGetDeviceProcAddr = omega_vkGetDeviceProcAddr;
    pVersionStruct->pfnGetPhysicalDeviceProcAddr = NULL;
    return VK_SUCCESS;
}

__attribute__((visibility("default")))
void omega_play_get_layer_stats(OmegaPlayLayerStats *out) {
    if (!out) return;
    pthread_mutex_lock(&g_lock);
    *out = g_stats;
    pthread_mutex_unlock(&g_lock);
}
