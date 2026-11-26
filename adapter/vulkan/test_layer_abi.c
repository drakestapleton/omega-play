/*
 * SPDX-License-Identifier: Apache-2.0
 * adapter/vulkan/test_layer_abi.c
 *
 * Standalone ABI & dispatch-chain verification harness for libVkLayer_omega_play.so.
 * Exercises Khronos loader interface v2 negotiation, instance/device dispatch chaining,
 * vkCreateShaderModule fingerprint cache hits/misses + bytecode intactness, and
 * vkAcquireNextImageKHR monotonic frame-pacing hook.
 */

#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef int32_t  VkResult;
typedef uint32_t VkFlags;
#define VK_SUCCESS 0
#define VK_STRUCTURE_TYPE_LOADER_INSTANCE_CREATE_INFO 47
#define VK_STRUCTURE_TYPE_LOADER_DEVICE_CREATE_INFO   48
#define VK_LAYER_FUNCTION_LINK                        0

typedef struct VkInstance_T       *VkInstance;
typedef struct VkPhysicalDevice_T *VkPhysicalDevice;
typedef struct VkDevice_T         *VkDevice;
typedef struct VkShaderModule_T   *VkShaderModule;
typedef struct VkSwapchainKHR_T   *VkSwapchainKHR;
typedef struct VkSemaphore_T      *VkSemaphore;
typedef struct VkFence_T          *VkFence;
typedef struct VkAllocationCallbacks VkAllocationCallbacks;

typedef void (*PFN_vkVoidFunction)(void);
typedef PFN_vkVoidFunction (*PFN_vkGetInstanceProcAddr)(VkInstance, const char *);
typedef PFN_vkVoidFunction (*PFN_vkGetDeviceProcAddr)(VkDevice, const char *);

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

typedef struct OmegaPlayLayerStats {
    uint64_t shader_modules_seen;
    uint64_t shader_cache_hits;
    uint64_t shader_cache_misses;
    uint64_t acquires_seen;
    uint64_t last_frame_interval_ns;
    uint64_t target_frame_ns;
    uint64_t jit_sleeps_applied;
} OmegaPlayLayerStats;

typedef VkResult (*PFN_vkNegotiate)(VkNegotiateLayerInterface *);
typedef void (*PFN_getStats)(OmegaPlayLayerStats *);
typedef VkResult (*PFN_vkCreateInstance)(const VkInstanceCreateInfo *, const VkAllocationCallbacks *, VkInstance *);
typedef void (*PFN_vkDestroyInstance)(VkInstance, const VkAllocationCallbacks *);
typedef VkResult (*PFN_vkCreateDevice)(VkPhysicalDevice, const VkDeviceCreateInfo *, const VkAllocationCallbacks *, VkDevice *);
typedef void (*PFN_vkDestroyDevice)(VkDevice, const VkAllocationCallbacks *);
typedef VkResult (*PFN_vkCreateShaderModule)(VkDevice, const VkShaderModuleCreateInfo *, const VkAllocationCallbacks *, VkShaderModule *);
typedef VkResult (*PFN_vkAcquireNextImageKHR)(VkDevice, VkSwapchainKHR, uint64_t, VkSemaphore, VkFence, uint32_t *);

/* ---- Mock Vulkan ICD Backend ---- */
static int g_mock_shaders_created = 0;
static int g_mock_acquires_called = 0;
static uint32_t g_last_spirv_magic = 0;

static VkResult mock_vkCreateInstance(const VkInstanceCreateInfo *ci, const VkAllocationCallbacks *a, VkInstance *out) {
    (void)ci; (void)a;
    *out = (VkInstance)(uintptr_t)0x1001;
    return VK_SUCCESS;
}

static void mock_vkDestroyInstance(VkInstance inst, const VkAllocationCallbacks *a) {
    (void)inst; (void)a;
}

static VkResult mock_vkCreateDevice(VkPhysicalDevice pd, const VkDeviceCreateInfo *ci, const VkAllocationCallbacks *a, VkDevice *out) {
    (void)pd; (void)ci; (void)a;
    *out = (VkDevice)(uintptr_t)0x2002;
    return VK_SUCCESS;
}

static void mock_vkDestroyDevice(VkDevice dev, const VkAllocationCallbacks *a) {
    (void)dev; (void)a;
}

static VkResult mock_vkCreateShaderModule(VkDevice dev, const VkShaderModuleCreateInfo *ci, const VkAllocationCallbacks *a, VkShaderModule *out) {
    (void)dev; (void)a;
    if (!ci || !ci->pCode || ci->codeSize < 4) return -1;
    g_last_spirv_magic = ci->pCode[0];
    g_mock_shaders_created++;
    *out = (VkShaderModule)(uintptr_t)(0x3000 + g_mock_shaders_created);
    return VK_SUCCESS;
}

static VkResult mock_vkAcquireNextImageKHR(VkDevice dev, VkSwapchainKHR sc, uint64_t t, VkSemaphore s, VkFence f, uint32_t *idx) {
    (void)dev; (void)sc; (void)t; (void)s; (void)f;
    *idx = (uint32_t)(g_mock_acquires_called % 3);
    g_mock_acquires_called++;
    return VK_SUCCESS;
}

static PFN_vkVoidFunction mock_gdpa(VkDevice dev, const char *name) {
    (void)dev;
    if (strcmp(name, "vkDestroyDevice") == 0) return (PFN_vkVoidFunction)mock_vkDestroyDevice;
    if (strcmp(name, "vkCreateShaderModule") == 0) return (PFN_vkVoidFunction)mock_vkCreateShaderModule;
    if (strcmp(name, "vkAcquireNextImageKHR") == 0) return (PFN_vkVoidFunction)mock_vkAcquireNextImageKHR;
    return NULL;
}

static PFN_vkVoidFunction mock_gipa(VkInstance inst, const char *name) {
    (void)inst;
    if (strcmp(name, "vkCreateInstance") == 0) return (PFN_vkVoidFunction)mock_vkCreateInstance;
    if (strcmp(name, "vkDestroyInstance") == 0) return (PFN_vkVoidFunction)mock_vkDestroyInstance;
    if (strcmp(name, "vkCreateDevice") == 0) return (PFN_vkVoidFunction)mock_vkCreateDevice;
    return NULL;
}

int main(int argc, char **argv) {
    const char *so_path = (argc > 1) ? argv[1] : "./build/libVkLayer_omega_play.so";
    setenv("OMEGA_PLAY_TARGET_HZ", "60", 1);

    void *lib = dlopen(so_path, RTLD_NOW);
    if (!lib) {
        fprintf(stderr, "FAIL dlopen(%s): %s\n", so_path, dlerror());
        return 1;
    }

    PFN_vkNegotiate neg = (PFN_vkNegotiate)dlsym(lib, "vkNegotiateLoaderLayerInterfaceVersion");
    PFN_getStats get_stats = (PFN_getStats)dlsym(lib, "omega_play_get_layer_stats");
    if (!neg || !get_stats) {
        fprintf(stderr, "FAIL missing exported symbols\n");
        return 1;
    }

    VkNegotiateLayerInterface iface;
    memset(&iface, 0, sizeof(iface));
    iface.loaderLayerInterfaceVersion = 2;
    if (neg(&iface) != VK_SUCCESS || !iface.pfnGetInstanceProcAddr || !iface.pfnGetDeviceProcAddr) {
        fprintf(stderr, "FAIL negotiate loader interface v2\n");
        return 1;
    }

    /* Wire instance dispatch chain */
    VkLayerInstanceLink inst_link;
    memset(&inst_link, 0, sizeof(inst_link));
    inst_link.pfnNextGetInstanceProcAddr = mock_gipa;

    VkLayerInstanceCreateInfo inst_chain;
    memset(&inst_chain, 0, sizeof(inst_chain));
    inst_chain.sType = VK_STRUCTURE_TYPE_LOADER_INSTANCE_CREATE_INFO;
    inst_chain.function = VK_LAYER_FUNCTION_LINK;
    inst_chain.u.pLayerInfo = &inst_link;

    VkInstanceCreateInfo ici;
    memset(&ici, 0, sizeof(ici));
    ici.pNext = &inst_chain;

    PFN_vkCreateInstance fn_ci = (PFN_vkCreateInstance)iface.pfnGetInstanceProcAddr(NULL, "vkCreateInstance");
    VkInstance inst = NULL;
    if (!fn_ci || fn_ci(&ici, NULL, &inst) != VK_SUCCESS || !inst) {
        fprintf(stderr, "FAIL vkCreateInstance\n");
        return 1;
    }

    /* Wire device dispatch chain */
    VkLayerDeviceLink dev_link;
    memset(&dev_link, 0, sizeof(dev_link));
    dev_link.pfnNextGetInstanceProcAddr = mock_gipa;
    dev_link.pfnNextGetDeviceProcAddr = mock_gdpa;

    VkLayerDeviceCreateInfo dev_chain;
    memset(&dev_chain, 0, sizeof(dev_chain));
    dev_chain.sType = VK_STRUCTURE_TYPE_LOADER_DEVICE_CREATE_INFO;
    dev_chain.function = VK_LAYER_FUNCTION_LINK;
    dev_chain.u.pLayerInfo = &dev_link;

    VkDeviceCreateInfo dci;
    memset(&dci, 0, sizeof(dci));
    dci.pNext = &dev_chain;

    PFN_vkCreateDevice fn_cd = (PFN_vkCreateDevice)iface.pfnGetInstanceProcAddr(inst, "vkCreateDevice");
    VkDevice dev = NULL;
    if (!fn_cd || fn_cd((VkPhysicalDevice)(uintptr_t)0x55, &dci, NULL, &dev) != VK_SUCCESS || !dev) {
        fprintf(stderr, "FAIL vkCreateDevice\n");
        return 1;
    }

    /* Test vkCreateShaderModule: 2 identical shaders (1 miss + 1 hit) + 1 distinct shader (1 miss) */
    PFN_vkCreateShaderModule fn_csm =
        (PFN_vkCreateShaderModule)iface.pfnGetDeviceProcAddr(dev, "vkCreateShaderModule");
    uint32_t spirv_a[4] = { 0x07230203U, 0x00010300U, 0x00000000U, 0x00000010U };
    uint32_t spirv_b[4] = { 0x07230203U, 0x00010300U, 0x00000000U, 0x00000020U };
    VkShaderModuleCreateInfo sci_a = { 0, NULL, 0, sizeof(spirv_a), spirv_a };
    VkShaderModuleCreateInfo sci_b = { 0, NULL, 0, sizeof(spirv_b), spirv_b };
    VkShaderModule sm = NULL;
    if (!fn_csm ||
        fn_csm(dev, &sci_a, NULL, &sm) != VK_SUCCESS ||
        fn_csm(dev, &sci_a, NULL, &sm) != VK_SUCCESS ||
        fn_csm(dev, &sci_b, NULL, &sm) != VK_SUCCESS) {
        fprintf(stderr, "FAIL vkCreateShaderModule\n");
        return 1;
    }
    if (g_last_spirv_magic != 0x07230203U || g_mock_shaders_created != 3) {
        fprintf(stderr, "FAIL SPIR-V pass-through mismatch\n");
        return 1;
    }

    /* Test vkAcquireNextImageKHR monotonic frame pacing hook */
    PFN_vkAcquireNextImageKHR fn_acq =
        (PFN_vkAcquireNextImageKHR)iface.pfnGetDeviceProcAddr(dev, "vkAcquireNextImageKHR");
    uint32_t img_idx = 99;
    if (!fn_acq ||
        fn_acq(dev, (VkSwapchainKHR)(uintptr_t)0x99, 0, NULL, NULL, &img_idx) != VK_SUCCESS ||
        fn_acq(dev, (VkSwapchainKHR)(uintptr_t)0x99, 0, NULL, NULL, &img_idx) != VK_SUCCESS) {
        fprintf(stderr, "FAIL vkAcquireNextImageKHR\n");
        return 1;
    }

    OmegaPlayLayerStats st;
    get_stats(&st);
    if (st.shader_modules_seen != 3 || st.shader_cache_hits != 1 || st.shader_cache_misses != 2 ||
        st.acquires_seen != 2 || st.target_frame_ns != 16666666ULL || st.jit_sleeps_applied < 1 ||
        g_mock_acquires_called != 2) {
        fprintf(stderr, "FAIL layer stats mismatch: seen=%lu hits=%lu misses=%lu acq=%lu sleeps=%lu\n",
                (unsigned long)st.shader_modules_seen, (unsigned long)st.shader_cache_hits,
                (unsigned long)st.shader_cache_misses, (unsigned long)st.acquires_seen,
                (unsigned long)st.jit_sleeps_applied);
        return 1;
    }

    PFN_vkDestroyDevice fn_dd = (PFN_vkDestroyDevice)iface.pfnGetDeviceProcAddr(dev, "vkDestroyDevice");
    PFN_vkDestroyInstance fn_di = (PFN_vkDestroyInstance)iface.pfnGetInstanceProcAddr(inst, "vkDestroyInstance");
    if (fn_dd) fn_dd(dev, NULL);
    if (fn_di) fn_di(inst, NULL);
    dlclose(lib);

    printf("PASS vulkan_layer_abi shaders=%lu cache_hits=%lu cache_misses=%lu acquires=%lu jit_sleeps=%lu target_ns=%lu\n",
           (unsigned long)st.shader_modules_seen, (unsigned long)st.shader_cache_hits,
           (unsigned long)st.shader_cache_misses, (unsigned long)st.acquires_seen,
           (unsigned long)st.jit_sleeps_applied, (unsigned long)st.target_frame_ns);
    return 0;
}
