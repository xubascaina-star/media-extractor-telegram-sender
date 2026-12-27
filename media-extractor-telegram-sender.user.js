// ==UserScript==
// @name         Media Extractor & Telegram Sender (Universal Pro)
// @namespace    http://tampermonkey.net/
// @version      17.7.7
// @description  Player próprio com velocidade até 10x, qualidade padrão e acesso Reddit ao Pholder.
// @homepageURL  https://github.com/xubascaina-star/media-extractor-telegram-sender
// @updateURL    https://raw.githubusercontent.com/xubascaina-star/media-extractor-telegram-sender/main/media-extractor-telegram-sender.user.js
// @downloadURL  https://raw.githubusercontent.com/xubascaina-star/media-extractor-telegram-sender/main/media-extractor-telegram-sender.user.js
// @match        *://x.com/*
// @match        *://*.x.com/*
// @match        *://twitter.com/*
// @match        *://*.twitter.com/*
// @match        *://reddit.com/*
// @match        *://*.reddit.com/*
// @match        *://redgifs.com/*
// @match        *://*.redgifs.com/*
// @match        *://playfetish.com/*
// @match        *://*.playfetish.com/*
// @match        *://theblowers.com/*
// @match        *://*.theblowers.com/*
// @match        *://pholder.com/*
// @match        *://*.pholder.com/*
// @match        *://instagram.com/*
// @match        *://*.instagram.com/*
// @grant        GM_xmlhttpRequest
// @grant        GM_setValue
// @grant        GM_getValue
// @grant        GM_download
// @grant        GM_setClipboard
// @connect      api.telegram.org
// @connect      api.vxtwitter.com
// @connect      api.fxtwitter.com
// @connect      syndication.twitter.com
// @connect      translate.googleapis.com
// @connect      api.redgifs.com
// @connect      *
// @run-at       document-idle
// ==/UserScript==

(function() {
    'use strict';

    // ==========================================
    // 1. ESTADO GLOBAL E CONFIGURA\u00c7\u00d5ES
    // ==========================================
    let tgConfig = (typeof GM_getValue === 'function') ? GM_getValue('tg_config', { token: '', chatId: '' }) : { token: '', chatId: '' };
    if (!tgConfig || typeof tgConfig !== 'object') tgConfig = { token: '', chatId: '' };

    // Configura\u00e7\u00f5es do Filtro NSFW (3 Op\u00e7\u00f5es Combin\u00e1veis)
    let nsfwConfig = (typeof GM_getValue === 'function') ? GM_getValue('tg_nsfw_config', {
        autoDiscard: false,     // 1: Descartar automaticamente m\u00eddias NSFW
        enableBadge: true,      // 2: Identificar com tag \ud83d\udd1e e abas
        confirmBeforeSend: true // 3: Confirmar antes de enviar ao Telegram
    }) : { autoDiscard: false, enableBadge: true, confirmBeforeSend: true };
    nsfwConfig = {
        autoDiscard: Boolean(nsfwConfig?.autoDiscard),
        enableBadge: nsfwConfig?.enableBadge !== false,
        confirmBeforeSend: nsfwConfig?.confirmBeforeSend !== false
    };

    let localizationConfig = (typeof GM_getValue === 'function') ? GM_getValue('tg_localization_config', {
        convertUnits: true
    }) : { convertUnits: true };
    localizationConfig = { convertUnits: localizationConfig?.convertUnits !== false };

    let detectionVisibilityConfig = (typeof GM_getValue === 'function') ? GM_getValue('tg_detection_visibility_config', {
        hideHandled: false
    }) : { hideHandled: false };
    detectionVisibilityConfig = { hideHandled: Boolean(detectionVisibilityConfig?.hideHandled) };

    const VIDEO_QUALITY_MODES = ['auto', '2160', '1440', '1080', '720', '480'];

    let videoQualityConfig = (typeof GM_getValue === 'function') ? GM_getValue('tg_video_quality_config', {
        defaultQuality: 'auto'
    }) : { defaultQuality: 'auto' };

    function normalizeVideoQualityMode(value) {
        const mode = String(value || 'auto');
        if (VIDEO_QUALITY_MODES.includes(mode)) return mode;
        const numeric = Number(mode);
        return Number.isFinite(numeric) && numeric >= 144 && numeric <= 4320 ? String(Math.round(numeric)) : 'auto';
    }
    videoQualityConfig = { defaultQuality: normalizeVideoQualityMode(videoQualityConfig?.defaultQuality) };

    const isMobileDevice = /Android|webOS|iPhone|iPad|iPod|BlackBerry|IEMobile|Opera Mini/i.test(navigator.userAgent) || (window.innerWidth <= 768);
    let viewMode = (typeof GM_getValue === 'function') ? GM_getValue('tg_view_mode', isMobileDevice ? 'feed' : 'grid') : (isMobileDevice ? 'feed' : 'grid');
    if (!['grid', 'grid2', 'list', 'feed'].includes(viewMode)) viewMode = isMobileDevice ? 'feed' : 'grid';

    // 3 Abas de Status
    let currentStatusTab = 'detected'; // 'detected' | 'archived' | 'sending' | 'completed' | 'failed' | 'saved'
    let activeFilter = 'all'; // all, sfw, nsfw, person, video, photo, selected, textOnly
    let searchQuery = '';
    let mediaSort = 'newest';
    let currentPreviewIndex = -1;
    let advancedFiltersOpen = false;
    let advancedFilters = {
        site: 'all',
        mediaType: 'all',
        status: 'all',
        author: '',
        subreddit: '',
        dateRange: 'all',
        groupSize: 'all'
    };

    // mediaMap indexado pela CHAVE CAN\u00d4NICA \u00daNICA (Deduplica\u00e7\u00e3o)
    const mediaMap = new Map();
    // Blobs salvos aqui ficam no armazenamento interno do navegador, sem criar arquivo na galeria.
    const LOCAL_MEDIA_DB_NAME = 'tg_media_local_v1';
    const LOCAL_MEDIA_STORE_NAME = 'media';
    const localMediaChecks = new Set();
    const localMediaKeys = new Set();
    let localMediaCount = 0;
    const localMediaObjectUrls = new Map();
    let localMediaRenderToken = 0;
    const metaQueue = [];
    const metaQueuedKeys = new Set();
    const videoVariantMetaQueue = [];
    const videoVariantMetaQueuedKeys = new Set();
    const sendQueue = [];
    const personDetectionQueue = [];
    const twitterResolveQueue = [];
    const redditResolveQueue = [];
    const activeSendKeys = new Set();
    const sendButtonPendingKeys = new Map();
    const sendButtonsWithFailure = new WeakSet();
    const dismissedKeys = new Set();
    const resolvedTwitterPostIds = new Set();
    const resolvedRedditPermalinks = new Set();
    const translationCache = new Map();
    const scannedScriptNodes = new WeakSet();
    const scannedMediaSignatures = new WeakMap();
    const pendingScanRoots = new Set();
    let isProcessingQueue = false;
    let activeVideoVariantMetadata = 0;
    let isSendQueueRunning = false;
    let isSendQueuePaused = false;
    let activeSendJob = null;
    let sendProgressTotal = 0;
    let sendProgressSettled = 0;
    let activePersonDetections = 0;
    let activeTwitterResolutions = 0;
    let activeRedditResolutions = 0;
    let refreshPanelDebounceTimer = null;
    let badgeUpdateTimer = null;
    let incrementalScanTimer = null;
    let navigationDebounceTimer = null;
    let scrollDebounceTimer = null;
    let toastTimer = null;
    let liveMutationObserver = null;
    let maintenanceInterval = null;
    let lastKnownUrl = window.location.href;
    let isPanelExpanded = (typeof GM_getValue === 'function') ? Boolean(GM_getValue('tg_panel_expanded', false)) : false;

    const MAX_COMPLETED_HISTORY = 600;
    const MAX_DETECTED_ITEMS = 1200;
    const MAX_DISMISSED_KEYS = 2400;
    const MAX_TRANSLATION_CACHE = 300;
    const MAX_PERSON_DETECTION_CONCURRENCY = 2;
    const MAX_TWITTER_RESOLVE_CONCURRENCY = 2;
    const MAX_REDDIT_RESOLVE_CONCURRENCY = 2;
    const MAX_RESOLVED_TWITTER_IDS = 500;
    const MAX_RESOLVED_REDDIT_POSTS = 500;

    const isSocialNetwork = window.location.hostname.includes('twitter.com') ||
                            window.location.hostname.includes('x.com') ||
                            window.location.hostname.includes('reddit.com');

    const blockedExtensionRegex = /\.(m3u8|ts|svg|ico|css|js)$/i;
    const blockedAssetNameRegex = /(?:^|[\/_.-])(?:twemoji|emoji|icon|avatar|profile|logo|banner|tracker|ads|inapp|grok)(?:[\/_.-]|$)/i;

    const sleep = ms => new Promise(r => setTimeout(r, ms));

    const SVG_ICONS = {
        inbox: '<path d="M4 4h16v12h-5l-2 3h-2l-2-3H4z"/><path d="M4 13h4l2 3h4l2-3h4"/>',
        settings: '<circle cx="12" cy="12" r="3"/><path d="M19.4 15a1.7 1.7 0 0 0 .34 1.88l.06.06-2.12 2.12-.06-.06A1.7 1.7 0 0 0 15.74 18a1.7 1.7 0 0 0-1.04 1.56V20h-3v-.44A1.7 1.7 0 0 0 10.66 18a1.7 1.7 0 0 0-1.88.34l-.06.06L6.6 16.28l.06-.06A1.7 1.7 0 0 0 7 14.34 1.7 1.7 0 0 0 5.44 13.3H5v-3h.44A1.7 1.7 0 0 0 7 9.26 1.7 1.7 0 0 0 6.66 7.38L6.6 7.32 8.72 5.2l.06.06A1.7 1.7 0 0 0 10.66 5a1.7 1.7 0 0 0 1.04-1.56V3h3v.44A1.7 1.7 0 0 0 15.74 5a1.7 1.7 0 0 0 1.88-.34l.06-.06 2.12 2.12-.06.06A1.7 1.7 0 0 0 19.4 8.66 1.7 1.7 0 0 0 20.96 9.7h.44v3h-.44A1.7 1.7 0 0 0 19.4 15z"/>',
        close: '<path d="m6 6 12 12M18 6 6 18"/>',
        clock: '<circle cx="12" cy="12" r="8"/><path d="M12 8v4l3 2"/>',
        check: '<path d="m5 12 4 4L19 6"/>',
        search: '<circle cx="11" cy="11" r="6"/><path d="m16 16 4 4"/>',
        shield: '<path d="M12 3 5 6v5c0 4.4 3 7.2 7 10 4-2.8 7-5.6 7-10V6z"/><path d="m9 12 2 2 4-4"/>',
        warning: '<path d="M12 4 3 20h18L12 4z"/><path d="M12 9v4M12 17h.01"/>',
        user: '<circle cx="12" cy="8" r="3"/><path d="M5 20c.7-4 3-6 7-6s6.3 2 7 6"/>',
        video: '<rect x="3" y="6" width="13" height="12" rx="2"/><path d="m16 10 5-3v10l-5-3z"/>',
        image: '<rect x="3" y="5" width="18" height="14" rx="2"/><circle cx="8" cy="10" r="1.5"/><path d="m4 17 5-5 3 3 3-3 5 5"/>',
        grid: '<rect x="4" y="4" width="6" height="6" rx="1"/><rect x="14" y="4" width="6" height="6" rx="1"/><rect x="4" y="14" width="6" height="6" rx="1"/><rect x="14" y="14" width="6" height="6" rx="1"/>',
        gridWide: '<rect x="4" y="4" width="16" height="6" rx="1"/><rect x="4" y="14" width="16" height="6" rx="1"/>',
        list: '<path d="M9 6h11M9 12h11M9 18h11"/><circle cx="5" cy="6" r="1"/><circle cx="5" cy="12" r="1"/><circle cx="5" cy="18" r="1"/>',
        feed: '<rect x="4" y="4" width="16" height="16" rx="2"/><path d="M7 8h10M7 12h10M7 16h6"/>',
        filters: '<path d="M4 6h16M7 12h10M10 18h4"/>',
        select: '<rect x="4" y="4" width="16" height="16" rx="2"/><path d="m8 12 2.5 2.5L16 9"/>',
        trash: '<path d="M4 7h16M10 11v5M14 11v5M9 7l1-3h4l1 3M6 7l1 13h10l1-13"/>',
        archive: '<rect x="4" y="5" width="16" height="15" rx="2"/><path d="M4 9h16M9 13h6"/>',
        restore: '<path d="M20 11a8 8 0 1 0 1 4"/><path d="M20 5v6h-6"/>',
        expand: '<path d="M8 3H3v5M16 3h5v5M8 21H3v-5M21 16v5h-5"/>',
        scan: '<path d="M4 9V5h4M20 9V5h-4M4 15v4h4M20 15v4h-4"/><path d="M7 12h10"/>',
        send: '<path d="m3 11 18-8-6 18-3.5-7z"/><path d="m11.5 14.5 3.5-3.5M3 11l8.5 3.5"/>',
        share: '<circle cx="18" cy="5" r="2"/><circle cx="6" cy="12" r="2"/><circle cx="18" cy="19" r="2"/><path d="m8 11 8-5M8 13l8 5"/>',
        pause: '<path d="M8 5v14M16 5v14"/>',
        play: '<path d="m8 5 11 7-11 7z"/>',
        stop: '<rect x="6" y="6" width="12" height="12" rx="1"/>',
        volume: '<path d="M4 10v4h4l5 4V6L8 10z"/><path d="M16 9a4 4 0 0 1 0 6M18.5 6.5a7 7 0 0 1 0 11"/>',
        volumeOff: '<path d="M4 10v4h4l5 4V6L8 10z"/><path d="m16 10 4 4m0-4-4 4"/>',
        fullscreen: '<path d="M8 3H3v5M16 3h5v5M3 16v5h5M21 16v5h-5"/>',
        download: '<path d="M12 3v11M8 10l4 4 4-4M4 20h16"/>',
        copy: '<rect x="8" y="8" width="11" height="11" rx="2"/><path d="M16 8V6a2 2 0 0 0-2-2H6a2 2 0 0 0-2 2v8a2 2 0 0 0 2 2h2"/>',
        retry: '<path d="M20 11a8 8 0 1 0 1 4"/><path d="M20 5v6h-6"/>',
        link: '<path d="M10 13a4 4 0 0 0 5.7.1l2-2a4 4 0 0 0-5.7-5.7l-1.1 1.1"/><path d="M14 11a4 4 0 0 0-5.7-.1l-2 2a4 4 0 0 0 5.7 5.7l1.1-1.1"/>',
        album: '<rect x="3" y="6" width="14" height="12" rx="2"/><rect x="7" y="3" width="14" height="12" rx="2"/>',
        export: '<path d="M12 3v11M8 10l4 4 4-4M5 20h14"/>',
        history: '<path d="M3 12a9 9 0 1 0 3-6.7"/><path d="M3 4v5h5M12 7v5l3 2"/>',
        chevronLeft: '<path d="m15 18-6-6 6-6"/>',
        chevronRight: '<path d="m9 18 6-6-6-6"/>'
    };

    function icon(name, className = '') {
        const body = SVG_ICONS[name] || SVG_ICONS.warning;
        return `<svg class="tg-icon ${className}" viewBox="0 0 24 24" aria-hidden="true" focusable="false" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round">${body}</svg>`;
    }

    function escapeHtml(value) {
        return String(value ?? '').replace(/[&<>"']/g, char => ({
            '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;'
        }[char]));
    }

    function parseHttpUrl(rawUrl, baseUrl = window.location.href) {
        if (!rawUrl || typeof rawUrl !== 'string') return null;
        const clean = rawUrl.trim()
            .replace(/&amp;/gi, '&')
            .replace(/\\u002f/gi, '/')
            .replace(/\\u0026/gi, '&')
            .replace(/\\\//g, '/')
            .replace(/\\/g, '');
        if (clean.length <= 5 || clean.startsWith('data:') || clean.startsWith('blob:')) return null;
        try {
            const parsed = new URL(clean, baseUrl);
            if (parsed.protocol !== 'http:' && parsed.protocol !== 'https:') return null;
            parsed.hash = '';
            return parsed;
        } catch(e) {
            return null;
        }
    }

    function createHttpError(message, response = null) {
        const error = new Error(message);
        error.status = response?.status || 0;
        error.response = response;
        return error;
    }

    function gmRequest(options, timeout = 15000) {
        return new Promise((resolve, reject) => {
            if (typeof GM_xmlhttpRequest !== 'function') {
                reject(new Error('GM_xmlhttpRequest indispon\u00edvel'));
                return;
            }

            let settled = false;
            let requestHandle = null;
            let timeoutId = null;
            const finish = (callback, value) => {
                if (settled) return;
                settled = true;
                clearTimeout(timeoutId);
                callback(value);
            };

            try {
                timeoutId = setTimeout(() => {
                    try { requestHandle?.abort?.(); } catch(e) {}
                    finish(reject, new Error(`Timeout ap\u00f3s ${timeout} ms`));
                }, timeout + 250);
                requestHandle = GM_xmlhttpRequest({
                    ...options,
                    timeout,
                    onload: response => finish(resolve, response),
                    onerror: response => finish(reject, createHttpError('Erro de rede', response)),
                    ontimeout: response => finish(reject, createHttpError(`Timeout ap\u00f3s ${timeout} ms`, response)),
                    onabort: response => finish(reject, createHttpError('Requisi\u00e7\u00e3o cancelada', response))
                });
            } catch(e) {
                finish(reject, e instanceof Error ? e : new Error(String(e)));
            }
        });
    }

    async function gmRequestWithRetry(options, settings = {}) {
        const timeout = settings.timeout || 15000;
        const retries = Number.isInteger(settings.retries) ? settings.retries : 1;
        const accepted = settings.acceptedStatuses || (status => status >= 200 && status < 400);
        let lastError;

        for (let attempt = 0; attempt <= retries; attempt++) {
            try {
                const response = await gmRequest(options, timeout);
                if (accepted(response.status)) return response;
                const error = createHttpError(`HTTP ${response.status}`, response);
                const retryableStatus = [408, 425, 429, 500, 502, 503, 504].includes(response.status);
                if (!retryableStatus) error.nonRetryable = true;
                if (!retryableStatus || attempt === retries) {
                    throw error;
                }
                lastError = error;
            } catch(e) {
                lastError = e;
                if (e?.nonRetryable || attempt === retries) throw e;
            }
            await sleep(400 * Math.pow(2, attempt));
        }
        throw lastError || new Error('Falha de rede');
    }

    function rememberDismissedKey(canonicalKey) {
        if (!canonicalKey) return;
        dismissedKeys.delete(canonicalKey);
        dismissedKeys.add(canonicalKey);
        while (dismissedKeys.size > MAX_DISMISSED_KEYS) {
            dismissedKeys.delete(dismissedKeys.values().next().value);
        }
        try {
            if (typeof GM_setValue === 'function') GM_setValue('tg_dismissed_media_v1', Array.from(dismissedKeys));
        } catch (_) {}
    }

    function loadDismissedKeys() {
        try {
            if (typeof GM_getValue !== 'function') return;
            const saved = GM_getValue('tg_dismissed_media_v1', []);
            if (!Array.isArray(saved)) return;
            saved.slice(-MAX_DISMISSED_KEYS).forEach(key => {
                if (typeof key === 'string' && key) dismissedKeys.add(key);
            });
        } catch (_) {}
    }

    function isPreviouslySentPost(postUrl) {
        const target = getPostGroupKey({ postUrl, canonicalKey: '__post__' });
        return Array.from(mediaMap.values()).some(item => item.status === 'success' && getPostGroupKey(item) === target);
    }

    function shouldHideHandledDetection(canonicalKey) {
        if (!detectionVisibilityConfig.hideHandled || !canonicalKey) return false;
        const existing = mediaMap.get(canonicalKey);
        return dismissedKeys.has(canonicalKey) || localMediaKeys.has(canonicalKey) || existing?.status === 'success' || existing?.status === 'archived';
    }

    function hideHandledDetectedItems() {
        if (!detectionVisibilityConfig.hideHandled) return;
        let removed = 0;
        Array.from(mediaMap.values()).forEach(item => {
            if (item.status !== 'detected') return;
            if (!dismissedKeys.has(item.canonicalKey) && !localMediaKeys.has(item.canonicalKey)) return;
            mediaMap.delete(item.canonicalKey);
            removed++;
        });
        if (removed) {
            updateTabBadges();
            schedulePanelRefresh();
        }
    }

    function pruneDetectedItems() {
        const pending = Array.from(mediaMap.values())
            .filter(item => (!item.status || item.status === 'detected') && !item.selected && !activeSendKeys.has(item.canonicalKey))
            .sort((a, b) => (a.timestamp || 0) - (b.timestamp || 0));

        const excess = pending.length - MAX_DETECTED_ITEMS;
        if (excess <= 0) return;
        pending.slice(0, excess).forEach(item => {
            mediaMap.delete(item.canonicalKey);
            rememberDismissedKey(item.canonicalKey);
        });
    }

    // ==========================================
    // 2. CHAVE CAN\u00d4NICA E NORMALIZA\u00c7\u00c3O (SEM DUPLICATAS)
    // ==========================================
    function getCanonicalMediaInfo(rawUrl) {
        const parsed = parseHttpUrl(rawUrl);
        if (!parsed || !urlIsValid(parsed.href)) return null;

        const clean = parsed.href;
        const hostname = parsed.hostname.toLowerCase();
        const pathname = parsed.pathname;
        const lowerPath = pathname.toLowerCase();

        // Filtro de imagens deletadas do Reddit/Imgur
        if (/(?:^|\/)(?:removed|deleted|error-image)(?:[./_-]|$)/i.test(lowerPath)) return null;

        let canonicalKey = '';
        let finalUrl = clean;
        let ext = 'jpg';
        let type = 'photo';

        // 1. Reddit: cada CDN possui um formato diferente.
        if (hostname === 'v.redd.it') {
            const segments = pathname.split('/').filter(Boolean);
            const mediaId = segments[0];
            if (!mediaId) return null;
            const rawExt = (segments.at(-1)?.split('.').pop() || '').toLowerCase();
            if (!['mp4', 'webm', 'mov', 'm4v'].includes(rawExt)) return null;
            ext = rawExt;
            type = 'video';
            canonicalKey = `reddit_video_${mediaId}`;
            finalUrl = clean;
        } else if (hostname === 'i.redd.it' || hostname === 'preview.redd.it') {
            const rawFilename = pathname.split('/').filter(Boolean).at(-1) || '';
            const dotIndex = rawFilename.lastIndexOf('.');
            if (dotIndex <= 0) return null;
            const mediaId = rawFilename.slice(0, dotIndex);
            const rawExt = rawFilename.slice(dotIndex + 1).toLowerCase();
            ext = rawExt === 'jpeg' ? 'jpg' : rawExt;
            if (!['jpg', 'png', 'webp', 'gif'].includes(ext)) return null;
            type = 'photo';
            canonicalKey = `reddit_image_${mediaId}`;
            // The preview can remain available after the original stops working.
            // Deduplicate by ID, but keep the actual host, extension and signed query.
            finalUrl = clean;
        } else if (hostname.endsWith('.redd.it')) {
            ext = (pathname.split('.').pop() || '').toLowerCase();
            if (!['mp4', 'webm', 'mov', 'm4v', 'jpg', 'jpeg', 'png', 'webp', 'gif'].includes(ext)) return null;
            type = ['mp4', 'webm', 'mov', 'm4v'].includes(ext) ? 'video' : 'photo';
            canonicalKey = `reddit_external_${parsed.origin}${pathname}`;
            finalUrl = clean;
        }
        // 2. Twitter / X (Deduplica\u00e7\u00e3o por ID de m\u00eddia)
        else if (hostname === 'pbs.twimg.com' && pathname.includes('/media/')) {
            const rawFilename = pathname.split('/').pop() || '';
            const mediaId = rawFilename.split('.')[0];
            ext = (parsed.searchParams.get('format') || rawFilename.split('.').pop() || 'jpg').toLowerCase();
            ext = ext === 'jpeg' ? 'jpg' : ext;
            if (!mediaId || !['jpg', 'png', 'webp', 'gif'].includes(ext)) return null;
            canonicalKey = `tw_${mediaId}`;
            finalUrl = `https://pbs.twimg.com/media/${encodeURIComponent(mediaId)}?format=${ext}&name=orig`;
            type = 'photo';
        } else if (hostname === 'video.twimg.com') {
            const segments = pathname.split('/').filter(Boolean);
            const markerIndex = segments.findIndex(segment => ['ext_tw_video', 'amplify_video', 'tweet_video'].includes(segment));
            const rootId = markerIndex >= 0 ? segments[markerIndex + 1] : null;
            const fallbackId = `${parsed.origin}${pathname}`;
            canonicalKey = `tw_vid_${rootId || fallbackId}`;
            finalUrl = clean;
            type = 'video';
            ext = (pathname.split('.').pop() || 'mp4').toLowerCase();
            if (!['mp4', 'webm', 'mov', 'm4v'].includes(ext)) return null;
        }
        // 3. URLs Gen\u00e9ricas
        else {
            ext = (pathname.split('.').pop() || '').toLowerCase();
            ext = ext === 'jpeg' ? 'jpg' : ext;
            canonicalKey = `${parsed.origin}${pathname}`;
            finalUrl = clean;
            type = ['mp4', 'webm', 'mov', 'm4v'].includes(ext) ? 'video' : 'photo';
        }

        const validExts = ['mp4', 'webm', 'mov', 'm4v', 'jpg', 'jpeg', 'png', 'webp', 'gif'];
        if (!validExts.includes(ext) && !clean.includes('v.redd.it') && !clean.includes('twimg.com')) return null;

        return { canonicalKey, url: finalUrl, originalUrl: clean, type, ext };
    }

    function urlIsValid(url) {
        const parsed = parseHttpUrl(url);
        if (!parsed) return false;
        const target = `${parsed.hostname}${parsed.pathname}`;
        return !blockedExtensionRegex.test(parsed.pathname) && !blockedAssetNameRegex.test(target);
    }

    function getVideoQualityScore(url) {
        const value = String(url || '');
        const dimensions = value.match(/(?:\/|_)(\d{2,4})x(\d{2,4})(?:\/|_)/i);
        if (dimensions) return Number(dimensions[2]);
        const match = value.match(/(?:DASH_|\/)(\d{3,4})(?:p|\.mp4|\/)/i);
        return match ? Number(match[1]) : 0;
    }

    function normalizeVideoVariants(formats, fallbackUrl = '') {
        const source = Array.isArray(formats) ? formats.slice() : [];
        const hasDirectFormat = source.some(format => {
            const url = typeof format === 'string' ? format : format?.url;
            const container = typeof format === 'object' ? String(format.container || '') : '';
            return Boolean(url && container.toLowerCase() !== 'm3u8' && !/\.m3u8(?:$|[?#])/i.test(url));
        });
        if (fallbackUrl && !hasDirectFormat) source.push({ url: fallbackUrl });
        const seen = new Set();
        return source
            .map((format, index) => {
                const url = typeof format === 'string' ? format : format?.url;
                const container = typeof format === 'object' ? String(format.container || '') : '';
                if (!url || seen.has(url) || container.toLowerCase() === 'm3u8' || /\.m3u8(?:$|[?#])/i.test(url)) return null;
                seen.add(url);
                const height = Number(format?.height) || getVideoQualityScore(url);
                const bitrate = Number(format?.bitrate) || Number(format?.size) || 0;
                const size = Number(format?.size) || Number(format?.content_length) || Number(format?.contentLength) || null;
                return { url, height, bitrate, size, index };
            })
            .filter(Boolean)
            .sort((a, b) => b.height - a.height || b.bitrate - a.bitrate || a.index - b.index);
    }

    function chooseVideoFormat(formats, requestedMode = 'auto') {
        const candidates = normalizeVideoVariants(formats);
        if (!candidates.length) return null;
        if (requestedMode === 'auto') return candidates[0];

        const maxHeight = Number(requestedMode) || 0;
        const knownHeight = candidates.filter(candidate => candidate.height > 0);
        if (!knownHeight.length) return candidates[0];
        const atOrBelow = knownHeight.filter(candidate => candidate.height <= maxHeight);
        if (atOrBelow.length) return atOrBelow[0];
        const above = knownHeight.filter(candidate => candidate.height > maxHeight).sort((a, b) => a.height - b.height || b.bitrate - a.bitrate);
        return above[0] || candidates[0];
    }

    function getItemVideoVariants(item) {
        if (!item || item.type !== 'video') return [];
        const variants = normalizeVideoVariants(item.videoVariants, item.url);
        item.videoVariants = variants;
        return variants;
    }

    function getVideoQualityLabel(variant, fallback = 'Original', metadataDone = false) {
        if (!variant) return fallback;
        const quality = variant.height > 0 ? `${variant.height}p` : fallback;
        const size = variant.size ? formatBytes(variant.size) : (metadataDone ? 'tamanho indisponível' : 'tamanho calculando');
        return `${quality} \u2022 ${size}`;
    }

    function applyVideoQuality(item, requestedMode) {
        if (!item || item.type !== 'video') return null;
        const mode = normalizeVideoQualityMode(requestedMode);
        const selected = chooseVideoFormat(getItemVideoVariants(item), mode);
        if (!selected?.url) return null;
        item.selectedVideoQuality = mode;
        item.url = selected.url;
        item.originalUrl = selected.url;
        item.size = selected.size || null;
        item.metadataError = '';
        return selected;
    }

    function buildVideoQualityOptions(item) {
        const variants = getItemVideoVariants(item);
        if (!variants.length) return '';
        const selectedMode = normalizeVideoQualityMode(item.selectedVideoQuality);
        const availableModes = Array.from(new Set(variants.map(variant => variant.height).filter(Boolean).map(String)));
        const labels = { '2160': '4K', '1440': '1440p', '1080': '1080p', '720': '720p', '480': '480p' };
        const best = variants[0];
        const options = [`<option value="auto" ${selectedMode === 'auto' ? 'selected' : ''}>Autom\u00e1tica \u2022 ${escapeHtml(getVideoQualityLabel(best, 'melhor', item.videoVariantMetadataDone))}</option>`];
        availableModes.forEach(mode => {
            const variant = chooseVideoFormat(variants, mode);
            const label = labels[mode] || `${mode}p`;
            const size = variant?.size ? ` \u2022 ${formatBytes(variant.size)}` : (item.videoVariantMetadataDone ? ' \u2022 tamanho indisponível' : ' \u2022 tamanho calculando');
            options.push(`<option value="${mode}" ${selectedMode === mode ? 'selected' : ''}>${label}${size}</option>`);
        });
        if (!availableModes.length) {
            options.push(`<option value="original" disabled>Original${best?.size ? ` \u2022 ${formatBytes(best.size)}` : (item.videoVariantMetadataDone ? ' \u2022 tamanho indisponível' : ' \u2022 tamanho calculando')}</option>`);
        }
        return options.join('');
    }

    function renderVideoQualityControl(item, location = 'card') {
        if (!item || item.type !== 'video') return '';
        return `<div class="tg-video-quality-control ${location === 'preview' ? 'preview' : ''}" title="Escolher qualidade e tamanho do vídeo">
            <span>Qualidade</span>
            <select class="tg-video-quality-select" data-key="${escapeHtml(item.canonicalKey)}" aria-label="Qualidade e tamanho do vídeo">
                ${buildVideoQualityOptions(item)}
            </select>
        </div>`;
    }

    function bindVideoQualitySelect(select, item, onApplied) {
        if (!select || !item) return;
        ['click', 'pointerdown', 'touchstart'].forEach(eventName => {
            select.addEventListener(eventName, event => event.stopPropagation());
        });
        select.addEventListener('change', event => {
            event.stopPropagation();
            const selected = applyVideoQuality(item, event.target.value);
            if (!selected) return;
            updateVideoQualityControls(item);
            if (typeof onApplied === 'function') onApplied(selected);
            showToast(`Vídeo ajustado para ${getVideoQualityLabel(selected, 'Original', item.videoVariantMetadataDone)}.`);
        });
        queueVideoVariantMetadata(item);
    }

    function refreshDuplicateUrl(existing, info) {
        if (!existing || !info || existing.url === info.url) return;
        const existingHost = parseHttpUrl(existing.url)?.hostname;
        const incomingHost = parseHttpUrl(info.url)?.hostname;
        if (existingHost === 'preview.redd.it' && incomingHost === 'i.redd.it') return;
        const preferPreview = incomingHost === 'preview.redd.it' && existingHost === 'i.redd.it';
        const isTwitterOriginal = info.url.includes('pbs.twimg.com/media/') && info.url.includes('name=orig');
        const incomingQuality = getVideoQualityScore(info.url);
        const existingQuality = getVideoQualityScore(existing.url);
        const sameQualityWithFreshQuery = incomingQuality === existingQuality && info.url.includes('?');
        if (preferPreview || isTwitterOriginal || incomingQuality > existingQuality || sameQualityWithFreshQuery || (!incomingQuality && !existingQuality)) {
            existing.url = info.url;
            existing.originalUrl = info.originalUrl;
            existing.ext = info.ext;
            existing.type = info.type;
        }
    }

    // ==========================================
    // 3. DETEC\u00c7\u00c3O DE PESSOAS (IA NATIVA / CANVAS)
    // ==========================================
    async function detectPersonInImage(imgElement) {
        if (!imgElement) return false;
        try {
            // 1. API Nativa do Chrome/Edge Shape Detection
            if (typeof window.FaceDetector === 'function') {
                const detector = new window.FaceDetector({ fastMode: true, maxDetectedFaces: 2 });
                const faces = await detector.detect(imgElement);
                if (faces && faces.length > 0) return true;
            }
        } catch(e) {}

        // 2. An\u00e1lise R\u00e1pida de Tons de Pele (Canvas 48x48)
        try {
            const canvas = document.createElement('canvas');
            canvas.width = 48;
            canvas.height = 48;
            const ctx = canvas.getContext('2d', { willReadFrequently: true });
            if (!ctx) return false;
            ctx.drawImage(imgElement, 0, 0, 48, 48);
            const imgData = ctx.getImageData(0, 0, 48, 48).data;
            let skinPixels = 0;
            const totalPixels = 48 * 48;

            for (let i = 0; i < imgData.length; i += 4) {
                const r = imgData[i];
                const g = imgData[i + 1];
                const b = imgData[i + 2];
                if (r > 60 && g > 40 && b > 20 && r > g && r > b && (Math.max(r, g, b) - Math.min(r, g, b) > 15) && Math.abs(r - g) > 15) {
                    skinPixels++;
                }
            }

            const skinRatio = skinPixels / totalPixels;
            return skinRatio >= 0.12 && skinRatio <= 0.85;
        } catch(e) {
            return false;
        }
    }

    function loadImageForDetection(url) {
        return new Promise(resolve => {
            const image = document.createElement('img');
            let settled = false;
            let timer;
            const finish = value => {
                if (settled) return;
                settled = true;
                clearTimeout(timer);
                image.onload = null;
                image.onerror = null;
                resolve(value);
            };
            image.crossOrigin = 'anonymous';
            image.onload = () => finish(image);
            image.onerror = () => finish(null);
            timer = setTimeout(() => finish(null), 7000);
            image.src = url;
        });
    }

    async function runPersonDetection(item) {
        if (!item || !mediaMap.has(item.canonicalKey)) return;
        if (item.type !== 'photo' || item.hasPerson || item.personDetectionDone || item.personDetectionPending) return;
        item.personDetectionPending = true;
        try {
            const image = await loadImageForDetection(item.url);
            if (image && image.naturalWidth <= 161 && image.naturalHeight <= 81 && item.url.includes('redd.it')) {
                mediaMap.delete(item.canonicalKey);
                rememberDismissedKey(item.canonicalKey);
            } else if (image) {
                item.hasPerson = await detectPersonInImage(image);
            }
        } catch(e) {
            item.hasPerson = false;
        } finally {
            item.personDetectionPending = false;
            item.personDetectionDone = true;
            updateCardInDOM(item);
            schedulePanelRefresh();
        }
    }

    function processPersonDetectionQueue() {
        while (activePersonDetections < MAX_PERSON_DETECTION_CONCURRENCY && personDetectionQueue.length > 0) {
            const item = personDetectionQueue.shift();
            if (!item || !mediaMap.has(item.canonicalKey) || item.personDetectionDone || item.personDetectionPending) continue;
            activePersonDetections++;
            runPersonDetection(item).finally(() => {
                activePersonDetections--;
                processPersonDetectionQueue();
            });
        }
    }

    function ensurePersonDetection(item) {
        if (!item || item.type !== 'photo' || item.hasPerson || item.personDetectionDone || item.personDetectionPending || item.personDetectionQueued) return;
        item.personDetectionQueued = true;
        personDetectionQueue.push(item);
        processPersonDetectionQueue();
    }

    // ==========================================
    // 4. PERSIST\u00caNCIA PERMANENTE NA MEM\u00d3RIA
    // ==========================================
    function loadPersistedHistory() {
        try {
            if (typeof GM_getValue !== 'function') return;
            const saved = GM_getValue('tg_media_history_v16', []);
            if (Array.isArray(saved)) {
                saved.forEach(item => {
                    if (item && item.canonicalKey) {
                        const original = getCanonicalMediaInfo(item.originalUrl);
                        if (original?.canonicalKey === item.canonicalKey &&
                            parseHttpUrl(original.url)?.hostname === 'preview.redd.it') {
                            refreshDuplicateUrl(item, original);
                        }
                        const restored = {
                            ...item,
                            selected: false,
                            personDetectionDone: Boolean(item.hasPerson),
                            personDetectionPending: false
                        };
                        if (restored.type === 'video') {
                            restored.videoVariants = normalizeVideoVariants(restored.videoVariants, restored.url);
                            restored.selectedVideoQuality = normalizeVideoQualityMode(restored.selectedVideoQuality);
                            applyVideoQuality(restored, restored.selectedVideoQuality);
                        }
                        mediaMap.set(item.canonicalKey, restored);
                    }
                });
            }
        } catch(e) {
            console.warn('[Media Extractor] Erro ao carregar hist\u00f3rico:', e);
        }
    }

    function getPersistedArchiveItem(item) {
        return {
            canonicalKey: item.canonicalKey,
            url: item.url,
            originalUrl: item.originalUrl,
            type: item.type,
            ext: item.ext,
            source: item.source,
            fallbackUrls: Array.isArray(item.fallbackUrls) ? item.fallbackUrls.slice(0, 8) : [],
            size: item.size,
            duration: item.duration,
            videoVariants: item.type === 'video' ? getItemVideoVariants(item) : [],
            selectedVideoQuality: item.type === 'video' ? normalizeVideoQualityMode(item.selectedVideoQuality) : 'auto',
            caption: item.caption,
            originalText: item.originalText || '',
            postUrl: item.postUrl,
            author: item.author,
            subreddit: item.subreddit || '',
            textOnly: Boolean(item.textOnly),
            isNsfw: Boolean(item.isNsfw),
            hasPerson: Boolean(item.hasPerson),
            status: 'archived',
            statusMessage: '',
            timestamp: item.timestamp || Date.now(),
            archivedAt: item.archivedAt || Date.now()
        };
    }

    function loadArchivedDetections() {
        try {
            if (typeof GM_getValue !== 'function') return;
            const saved = GM_getValue('tg_media_archive_v1', []);
            if (!Array.isArray(saved)) return;
            saved.forEach(item => {
                if (!item?.canonicalKey) return;
                const restored = {
                    ...item,
                    status: 'archived',
                    selected: false,
                    personDetectionDone: Boolean(item.hasPerson),
                    personDetectionPending: false
                };
                if (restored.type === 'video') {
                    restored.videoVariants = normalizeVideoVariants(restored.videoVariants, restored.url);
                    restored.selectedVideoQuality = normalizeVideoQualityMode(restored.selectedVideoQuality);
                    applyVideoQuality(restored, restored.selectedVideoQuality);
                }
                mediaMap.set(restored.canonicalKey, restored);
            });
        } catch (e) {
            console.warn('[Media Extractor] Erro ao carregar arquivos:', e);
        }
    }

    function saveArchivedDetections() {
        try {
            if (typeof GM_setValue !== 'function') return;
            const archived = Array.from(mediaMap.values())
                .filter(item => item.status === 'archived')
                .sort((a, b) => Number(b.archivedAt || b.timestamp || 0) - Number(a.archivedAt || a.timestamp || 0))
                .map(getPersistedArchiveItem);
            GM_setValue('tg_media_archive_v1', archived);
        } catch (e) {
            console.warn('[Media Extractor] Erro ao salvar arquivos:', e);
        }
    }

    function archiveDetectedItems(items) {
        const archiveable = (items || []).filter(item => item?.canonicalKey && item.status === 'detected');
        if (archiveable.length === 0) return showToast('Selecione mídias detectadas para arquivar.');
        archiveable.forEach(item => {
            item.status = 'archived';
            item.statusMessage = '';
            item.selected = false;
            item.archivedAt = Date.now();
        });
        saveArchivedDetections();
        updateTabBadges();
        updateFooterBar();
        renderPanel(true);
        showToast(`${archiveable.length} mídia(s) arquivada(s).`);
    }

    function restoreArchivedItems(items) {
        const archived = (items || []).filter(item => item?.canonicalKey && item.status === 'archived');
        if (archived.length === 0) return showToast('Nenhuma mídia arquivada selecionada.');
        archived.forEach(item => {
            item.status = 'detected';
            item.statusMessage = '';
            item.selected = false;
            delete item.archivedAt;
        });
        saveArchivedDetections();
        updateTabBadges();
        updateFooterBar();
        renderPanel(true);
        showToast(`${archived.length} mídia(s) restaurada(s) para Detectadas.`);
    }

    function savePersistedHistory() {
        try {
            if (typeof GM_setValue !== 'function') return;
            const historyItems = Array.from(mediaMap.values())
                .filter(i => i.status === 'success' || i.status === 'failed')
                .sort((a, b) => (a.timestamp || 0) - (b.timestamp || 0))
                .slice(-MAX_COMPLETED_HISTORY);

            const cleanItems = historyItems.map(i => ({
                canonicalKey: i.canonicalKey,
                url: i.url,
                originalUrl: i.originalUrl,
                type: i.type,
                ext: i.ext,
                source: i.source,
                size: i.size,
                duration: i.duration,
                videoVariants: i.type === 'video' ? getItemVideoVariants(i) : [],
                selectedVideoQuality: i.type === 'video' ? normalizeVideoQualityMode(i.selectedVideoQuality) : 'auto',
                caption: i.caption,
                originalText: i.originalText || '',
                postUrl: i.postUrl,
                author: i.author,
                subreddit: i.subreddit || '',
                textOnly: Boolean(i.textOnly),
                isNsfw: i.isNsfw,
                hasPerson: i.hasPerson,
                status: i.status,
                statusMessage: i.statusMessage || '',
                timestamp: i.timestamp || Date.now()
            }));

            GM_setValue('tg_media_history_v16', cleanItems);

            saveArchivedDetections();

            const retained = new Set(historyItems.map(item => item.canonicalKey));
            Array.from(mediaMap.values()).forEach(item => {
                if ((item.status === 'success' || item.status === 'failed') && !retained.has(item.canonicalKey) && !activeSendKeys.has(item.canonicalKey)) {
                    mediaMap.delete(item.canonicalKey);
                }
            });
        } catch(e) {
            console.warn('[Media Extractor] Erro ao salvar hist\u00f3rico:', e);
        }
    }

    // ==========================================
    // 5. TRADU\u00c7\u00c3O E LEGENDA
    // ==========================================
    async function translateToPt(text) {
        if (!text || typeof text !== 'string' || text.trim().length === 0) {
            return { translatedText: text || '', srcLang: 'pt' };
        }
        const clean = text.trim();
        if (translationCache.has(clean)) return translationCache.get(clean);

        const translationPromise = (async () => {
            const url = `https://translate.googleapis.com/translate_a/single?client=gtx&sl=auto&tl=pt&dt=t&q=${encodeURIComponent(clean)}`;
            try {
                const res = await gmRequestWithRetry({ method: 'GET', url }, { timeout: 10000, retries: 1 });
                const data = JSON.parse(res.responseText);
                const translated = (data[0] || []).map(seg => seg?.[0] || '').join('');
                const srcLang = typeof data[2] === 'string' ? data[2] : 'auto';
                return { translatedText: translated || clean, srcLang };
            } catch(e) {
                return { translatedText: clean, srcLang: 'auto' };
            }
        })();

        translationCache.set(clean, translationPromise);
        while (translationCache.size > MAX_TRANSLATION_CACHE) {
            translationCache.delete(translationCache.keys().next().value);
        }
        return translationPromise;
    }

    function toTelegramTag(value, prefix) {
        let clean = String(value || '').trim()
            .replace(/^\s*(?:u|r)\//i, '')
            .replace(/^@/, '');
        if (!clean) return '';

        // Usu\u00e1rios do X chegam como "Nome (@usuario)"; a tag deve usar o @.
        const xHandle = clean.match(/@([\w_]+)/);
        if (xHandle) clean = xHandle[1];

        try {
            clean = clean.normalize('NFKD').replace(/[\u0300-\u036f]/g, '')
                .replace(/[^\p{L}\p{N}_]+/gu, '_');
        } catch (e) {
            clean = clean.replace(/[^a-z0-9_]+/gi, '_');
        }
        clean = clean.replace(/^_+|_+$/g, '').slice(0, 48);
        return clean ? `#${prefix}_${clean}` : '';
    }

    function buildTelegramTags(author = '', subreddit = '') {
        return [toTelegramTag(author, 'u'), toTelegramTag(subreddit, 'r')]
            .filter(Boolean)
            .filter((tag, index, tags) => tags.indexOf(tag) === index)
            .join(' ');
    }

    function parseInternationalNumber(value) {
        const raw = String(value || '').trim();
        if (!raw) return NaN;
        const normalized = raw.includes(',') && raw.includes('.')
            ? raw.replace(/,/g, '')
            : raw.replace(',', '.');
        return Number(normalized);
    }

    function formatBrazilianNumber(value, digits = 1) {
        if (!Number.isFinite(value)) return '';
        return new Intl.NumberFormat('pt-BR', {
            minimumFractionDigits: 0,
            maximumFractionDigits: digits
        }).format(value);
    }

    function appendBrazilianConversion(text, factor, unit, digits = 1) {
        return text.replace(/(\d+(?:[.,]\d+)?)\s*(lb(?:s)?|pounds?|libras?|oz|ounces?|on(?:c|\u00e7)as?|ft|feet|foot|p(?:e|\u00e9)s|in|inches?|polegadas?|mi|miles?|milhas?|mph|kmh|gal(?:lons?)?|gallons?|fahrenheit|\u00b0f)\b/gi, (match, value, rawUnit) => {
            const unitKey = rawUnit.toLowerCase();
            const number = parseInternationalNumber(value);
            if (!Number.isFinite(number)) return match;

            let multiplier = factor;
            let targetUnit = unit;
            let precision = digits;
            if (/^(lb|lbs|pounds?|libras?)$/i.test(unitKey)) {
                multiplier = 0.45359237; targetUnit = 'kg'; precision = 1;
            } else if (/^(oz|ounces?|on(?:c|\u00e7)as?)$/i.test(unitKey)) {
                multiplier = 28.349523125; targetUnit = 'g'; precision = 0;
            } else if (/^(ft|feet|foot|p(?:e|\u00e9)s)$/i.test(unitKey)) {
                multiplier = 0.3048; targetUnit = 'm'; precision = 2;
            } else if (/^(in|inches?|polegadas?)$/i.test(unitKey)) {
                multiplier = 2.54; targetUnit = 'cm'; precision = 1;
            } else if (/^(mi|miles?|milhas?)$/i.test(unitKey)) {
                multiplier = 1.609344; targetUnit = 'km'; precision = 1;
            } else if (/^(mph)$/i.test(unitKey)) {
                multiplier = 1.609344; targetUnit = 'km/h'; precision = 1;
            } else if (/^(gal|gallons?)$/i.test(unitKey)) {
                multiplier = 3.785411784; targetUnit = 'L'; precision = 1;
            } else {
                return match;
            }
            return `${match} (${formatBrazilianNumber(number * multiplier, precision)} ${targetUnit})`;
        });
    }

    function convertUnitsForBrazil(text) {
        if (!localizationConfig.convertUnits || !text || typeof text !== 'string') return text || '';
        let result = text;
        result = appendBrazilianConversion(result, 1, '', 1);
        result = result.replace(/(\d+(?:[.,]\d+)?)\s*(?:\u00b0\s*)?(?:f|fahrenheit)\b/gi, (match, value) => {
            const number = parseInternationalNumber(value);
            return Number.isFinite(number) ? `${match} (${formatBrazilianNumber((number - 32) * 5 / 9, 1)} \u00b0C)` : match;
        });
        return result;
    }

    function buildSmartCaption({ translated, original, postUrl, author, subreddit = '', isTranslated }) {
        const localizedTranslated = convertUnitsForBrazil(translated || '');
        const localizedOriginal = convertUnitsForBrazil(original || '');
        let footer = '';
        if (postUrl) footer += `\n\n\ud83d\udd17 ${postUrl}`;
        if (author) footer += `\n\u2014 ${author}`;
        const tags = buildTelegramTags(author, subreddit);
        if (tags) footer += `\n${tags}`;

        const maxBodySpace = 1024 - footer.length;
        if (maxBodySpace <= 20) {
            return (localizedTranslated || localizedOriginal || '').substring(0, 1020);
        }

        let body = '';
        if (isTranslated && localizedTranslated && localizedOriginal && localizedTranslated.trim() !== localizedOriginal.trim()) {
            body = `\ud83d\udcdd ${localizedTranslated}\n\n\ud83d\udd24 Original: ${localizedOriginal}`;
            if (body.length > maxBodySpace) {
                if (`\ud83d\udcdd ${localizedTranslated}`.length <= maxBodySpace) {
                    const availForOrig = maxBodySpace - `\ud83d\udcdd ${localizedTranslated}\n\n\ud83d\udd24 Original: `.length - 3;
                    if (availForOrig > 20) {
                        body = `\ud83d\udcdd ${localizedTranslated}\n\n\ud83d\udd24 Original: ${localizedOriginal.substring(0, availForOrig)}...`;
                    } else {
                        body = `\ud83d\udcdd ${localizedTranslated}`;
                    }
                } else {
                    body = `\ud83d\udcdd ${localizedTranslated.substring(0, maxBodySpace - 5)}...`;
                }
            }
        } else {
            const baseText = (localizedOriginal || localizedTranslated || '').trim();
            body = baseText.length > maxBodySpace ? baseText.substring(0, maxBodySpace - 3) + '...' : baseText;
        }

        return (body + footer).substring(0, 1024);
    }

    // ==========================================
    // 6. REGISTRO DE M\u00cdDIA CENTRALIZADO (SEM DUPLICATAS)
    // ==========================================
    function registerMediaWithContext(rawUrl, source, rawCaption = '', postUrl = '', author = '', isNsfw = false, subreddit = '') {
        const info = getCanonicalMediaInfo(rawUrl);
        if (!info) return;

        const { canonicalKey, url, originalUrl, type, ext } = info;

        if (isSocialNetwork) {
            if (!url.includes('twimg.com') && !url.includes('redd.it')) {
                return;
            }
        }

        if (isNsfw && nsfwConfig.autoDiscard) return;
        if (shouldHideHandledDetection(canonicalKey)) return;

        // DEDUPLICA\u00c7\u00c3O: se a chave can\u00f4nica j\u00e1 existe, n\u00e3o adiciona novamente
        if (mediaMap.has(canonicalKey)) {
            const existing = mediaMap.get(canonicalKey);
            refreshDuplicateUrl(existing, info);
            return;
        }

        const personKeywords = /(ela|ele|mulher|homem|garota|garoto|menina|menino|pessoa|selfie|foto|cosplay|model|autor|cara|irm\u00e3o|irm\u00e3|amigo|amiga)/i;
        const hasPersonHint = personKeywords.test(rawCaption);

        const item = {
            canonicalKey,
            url,
            originalUrl,
            type,
            ext,
            videoVariants: type === 'video' ? normalizeVideoVariants([], url) : [],
            selectedVideoQuality: type === 'video' ? videoQualityConfig.defaultQuality : 'auto',
            source,
            size: null,
            duration: null,
            caption: rawCaption || 'M\u00eddia detectada',
            postUrl: postUrl || window.location.href,
            author: author || '',
            subreddit: subreddit || '',
            isNsfw: Boolean(isNsfw),
            hasPerson: hasPersonHint,
            status: 'detected',
            statusMessage: '',
            timestamp: Date.now(),
            selected: false,
            personDetectionDone: hasPersonHint,
            personDetectionPending: false
        };

        if (item.type === 'video') applyVideoQuality(item, item.selectedVideoQuality);
        mediaMap.set(canonicalKey, item);
        pruneDetectedItems();
        queueMetadataFetch(canonicalKey);
        scheduleBadgeUpdate();
        schedulePanelRefresh();

        if (rawCaption && rawCaption.length > 2) {
            translateToPt(rawCaption).then(trans => {
                item.caption = buildSmartCaption({
                    translated: trans.translatedText,
                    original: rawCaption,
                    postUrl: item.postUrl,
                    author: item.author,
                    subreddit: item.subreddit,
                    isTranslated: trans.srcLang !== 'pt'
                });
                updateCardInDOM(item);
            }).catch(() => {});
        }
    }

    function mergeExtractedItem(rawItem, fallbackSource) {
        if (!rawItem?.canonicalKey) return null;
        const existing = mediaMap.get(rawItem.canonicalKey);
        if (existing) {
            refreshDuplicateUrl(existing, rawItem);
            if (Array.isArray(rawItem.fallbackUrls)) {
                existing.fallbackUrls = Array.from(new Set([
                    ...(existing.fallbackUrls || []),
                    ...rawItem.fallbackUrls
                ]));
            }
            if (rawItem.type === 'video' && Array.isArray(rawItem.videoVariants)) {
                existing.videoVariants = normalizeVideoVariants([
                    ...(existing.videoVariants || []),
                    ...rawItem.videoVariants
                ], existing.url);
                existing.selectedVideoQuality = normalizeVideoQualityMode(existing.selectedVideoQuality || rawItem.selectedVideoQuality);
                applyVideoQuality(existing, existing.selectedVideoQuality);
            }
            if (rawItem.caption) existing.caption = rawItem.caption;
            if (rawItem.postUrl) existing.postUrl = rawItem.postUrl;
            if (rawItem.author) existing.author = rawItem.author;
            if (rawItem.subreddit) existing.subreddit = rawItem.subreddit;
            if (rawItem.source || fallbackSource) existing.source = rawItem.source || fallbackSource;
            existing.isNsfw = Boolean(existing.isNsfw || rawItem.isNsfw);
            return existing;
        }

        const item = {
            ...rawItem,
            source: rawItem.source || fallbackSource,
            size: rawItem.size || null,
            duration: rawItem.duration || null,
            videoVariants: rawItem.type === 'video' ? normalizeVideoVariants(rawItem.videoVariants, rawItem.url) : [],
            selectedVideoQuality: rawItem.type === 'video' ? normalizeVideoQualityMode(rawItem.selectedVideoQuality || videoQualityConfig.defaultQuality) : 'auto',
            hasPerson: Boolean(rawItem.hasPerson),
            selected: false,
            status: rawItem.status || 'detected',
            statusMessage: rawItem.statusMessage || '',
            timestamp: rawItem.timestamp || Date.now(),
            personDetectionDone: Boolean(rawItem.hasPerson),
            personDetectionPending: false
        };
        if (item.type === 'video') applyVideoQuality(item, item.selectedVideoQuality);
        mediaMap.set(item.canonicalKey, item);
        pruneDetectedItems();
        return item;
    }

    function schedulePanelRefresh() {
        if (!document.getElementById('tg-universal-panel')?.classList.contains('open')) return;
        clearTimeout(refreshPanelDebounceTimer);
        refreshPanelDebounceTimer = setTimeout(() => {
            renderPanel(true);
        }, 250);
    }

    function scheduleBadgeUpdate() {
        if (badgeUpdateTimer) return;
        badgeUpdateTimer = setTimeout(() => {
            badgeUpdateTimer = null;
            updateTabBadges();
        }, 50);
    }

    // ==========================================
    // 7. AUTO-SCANNER CONT\u00cdNUO
    // ==========================================
    function collectContextElements(root, selector) {
        const matches = new Set();
        if (!root || root.nodeType !== 1) return matches;
        if (root.matches?.(selector)) matches.add(root);
        const closest = root.closest?.(selector);
        if (closest) matches.add(closest);
        root.querySelectorAll?.(selector).forEach(element => matches.add(element));
        return matches;
    }

    function isUserscriptUiNode(node) {
        return Boolean(node?.closest?.('#tg-universal-panel, #tg-preview-modal, #tg-modal-overlay, #tg-universal-trigger, #tg-toast-universal'));
    }

    function getTwitterPostContext(article) {
        const timeLink = article.querySelector('time')?.closest('a[href*="/status/"]');
        const linkEl = timeLink || article.querySelector('a[href*="/status/"]');
        const textEl = article.querySelector('[data-testid="tweetText"]');
        const userEl = article.querySelector('[data-testid="User-Name"]');
        return {
            postUrl: linkEl ? linkEl.href.split('?')[0] : window.location.href,
            rawCaption: textEl ? textEl.innerText : '',
            author: userEl ? userEl.innerText.replace(/\n+/g, ' ') : '',
            isNsfw: Boolean(
                article.querySelector('[data-testid="sensitiveMediaWarning"]') ||
                (article.innerText && /conte\u00fado sens\u00edvel|sensitive content/i.test(article.innerText))
            )
        };
    }

    function getRedditPostContext(post, fallbackPermalink = '') {
        const permalink = fallbackPermalink || post?.getAttribute('permalink') ||
            post?.querySelector('a[data-click-id="body"], a[href*="/comments/"]')?.getAttribute('href') || '';
        const title = post?.getAttribute('post-title') ||
            post?.querySelector('[slot="title"], h1, h2, h3')?.textContent?.trim() || '';
        const body = post?.querySelector('[slot="text-body"], [data-testid="post-content"], [data-click-id="text"]')?.innerText?.trim() || '';
        const authorName = post?.getAttribute('author') ||
            post?.querySelector('a[href*="/user/"]')?.textContent?.trim()?.replace(/^u\//, '') || '';
        const subredditName = post?.getAttribute('subreddit-prefixed-name') ||
            post?.getAttribute('subreddit-name') ||
            post?.querySelector('a[href^="/r/"]')?.textContent?.trim() || '';
        const parsedPostUrl = parseHttpUrl(permalink, 'https://www.reddit.com');
        return {
            postUrl: parsedPostUrl?.href || window.location.href,
            rawCaption: [title, body].filter(Boolean).join('\n\n'),
            author: authorName ? `u/${authorName}` : '',
            subreddit: subredditName ? (subredditName.startsWith('r/') ? subredditName : `r/${subredditName}`) : '',
            isNsfw: Boolean(post?.hasAttribute('nsfw') || post?.getAttribute('rating') === 'nsfw' || post?.querySelector('[data-testid="nsfw-badge"], [slot="nsfw"]'))
        };
    }

    function getInstagramPostContext(article) {
        const postLink = article?.querySelector('a[href*="/p/"], a[href*="/reel/"], a[href*="/tv/"]');
        const authorLink = article?.querySelector('header a[href^="/"]:not([href*="/p/"]):not([href*="/reel/"])');
        const caption = article?.querySelector('h1, [data-testid="post-comment-root"], span[dir="auto"]')?.innerText || article?.innerText || '';
        const postUrl = parseHttpUrl(postLink?.href || window.location.href)?.href || window.location.href;
        return {
            postUrl,
            rawCaption: String(caption).trim().slice(0, 3000),
            author: authorLink?.textContent?.trim() || '',
            isNsfw: false
        };
    }

    function scanInstagramArticle(article) {
        const context = getInstagramPostContext(article);
        const candidates = new Set();
        article.querySelectorAll('img, video, source').forEach(media => {
            const direct = media.currentSrc || media.src || media.getAttribute('src');
            if (direct) candidates.add(direct);
            const srcset = media.getAttribute('srcset');
            if (srcset) {
                const last = srcset.split(',').map(part => part.trim().split(/\s+/)[0]).filter(Boolean).at(-1);
                if (last) candidates.add(last);
            }
        });
        candidates.forEach(url => registerMediaWithContext(url, 'Instagram', context.rawCaption, context.postUrl, context.author));
    }

    function scanTwitterArticle(article) {
        const context = getTwitterPostContext(article);
        let hasDirectVideo = false;
        article.querySelectorAll('img[src*="pbs.twimg.com/media"], video, source[src*="video.twimg.com"]').forEach(media => {
            const src = media.currentSrc || media.src || media.getAttribute('src');
            const info = src ? getCanonicalMediaInfo(src) : null;
            if (info) {
                if (info.type === 'video') hasDirectVideo = true;
                registerMediaWithContext(src, 'Twitter Feed', context.rawCaption, context.postUrl, context.author, context.isNsfw);
            }
        });

        if (article.querySelector('video, [data-testid="videoPlayer"], [data-testid="sensitiveMediaWarning"]') && !hasDirectVideo) {
            const tweetId = context.postUrl.match(/\/status\/(\d+)/)?.[1];
            if (tweetId) scheduleTwitterPostResolution(tweetId);
        }
    }

    function processTwitterResolveQueue() {
        while (activeTwitterResolutions < MAX_TWITTER_RESOLVE_CONCURRENCY && twitterResolveQueue.length > 0) {
            const tweetId = twitterResolveQueue.shift();
            activeTwitterResolutions++;
            getTwitterPostData(tweetId).then(items => {
                items.forEach(rawItem => {
                    const isNew = !mediaMap.has(rawItem.canonicalKey);
                    const item = mergeExtractedItem(rawItem, 'Twitter API');
                    if (isNew && item) queueMetadataFetch(item.canonicalKey);
                });
                scheduleBadgeUpdate();
                schedulePanelRefresh();
            }).catch(() => {
                setTimeout(() => resolvedTwitterPostIds.delete(tweetId), 30000);
            }).finally(() => {
                activeTwitterResolutions--;
                processTwitterResolveQueue();
            });
        }
    }

    function scheduleTwitterPostResolution(tweetId) {
        if (!tweetId || resolvedTwitterPostIds.has(tweetId)) return;
        resolvedTwitterPostIds.add(tweetId);
        while (resolvedTwitterPostIds.size > MAX_RESOLVED_TWITTER_IDS) {
            resolvedTwitterPostIds.delete(resolvedTwitterPostIds.values().next().value);
        }
        twitterResolveQueue.push(tweetId);
        processTwitterResolveQueue();
    }

    function removeLegacyRedditFeedItems(postUrl) {
        if (!postUrl) return;
        const postKey = getPostGroupKey({ postUrl });
        let changed = false;
        Array.from(mediaMap.values()).forEach(item => {
            if (item.source === 'Reddit Feed' && getPostGroupKey(item) === postKey) {
                mediaMap.delete(item.canonicalKey);
                changed = true;
            }
        });
        if (changed) {
            scheduleBadgeUpdate();
            schedulePanelRefresh();
        }
    }

    function scanRedditPost(post) {
        const permalink = post.getAttribute('permalink') ||
                          post.querySelector('a[data-click-id="body"], a[href*="/comments/"]')?.getAttribute('href');
        const parsedPostUrl = permalink ? parseHttpUrl(permalink, 'https://www.reddit.com') : null;

        const context = getRedditPostContext(post);
        getVisiblePostMedia(post, context).forEach(item => {
            const merged = mergeExtractedItem(item, 'Reddit DOM');
            if (merged) queueMetadataFetch(merged.canonicalKey);
        });
        if (permalink) scheduleRedditPostResolution(permalink);
    }

    function processRedditResolveQueue() {
        while (activeRedditResolutions < MAX_REDDIT_RESOLVE_CONCURRENCY && redditResolveQueue.length > 0) {
            const permalink = redditResolveQueue.shift();
            activeRedditResolutions++;
            getRedditPostData(permalink).then(items => {
                items.forEach(rawItem => {
                    const isNew = !mediaMap.has(rawItem.canonicalKey);
                    const item = mergeExtractedItem(rawItem, 'Reddit API');
                    if (isNew && item) queueMetadataFetch(item.canonicalKey);
                });
                scheduleBadgeUpdate();
                schedulePanelRefresh();
            }).catch(() => {
                setTimeout(() => resolvedRedditPermalinks.delete(buildRedditJsonUrl(permalink)), 30000);
            }).finally(() => {
                activeRedditResolutions--;
                processRedditResolveQueue();
            });
        }
    }

    function scheduleRedditPostResolution(permalink) {
        const apiUrl = buildRedditJsonUrl(permalink);
        if (!apiUrl || resolvedRedditPermalinks.has(apiUrl)) return;
        resolvedRedditPermalinks.add(apiUrl);
        while (resolvedRedditPermalinks.size > MAX_RESOLVED_REDDIT_POSTS) {
            resolvedRedditPermalinks.delete(resolvedRedditPermalinks.values().next().value);
        }
        redditResolveQueue.push(permalink);
        processRedditResolveQueue();
    }

    function extractMediaUrlsFromText(text) {
        if (!text) return [];
        const candidates = text.match(/https?:\\?\/\\?\/[^\s"'<>]+/gi) || [];
        return candidates
            .map(candidate => candidate.replace(/[),.;]+$/, ''))
            .filter(candidate => getCanonicalMediaInfo(candidate));
    }

    function scanScriptNode(script, isAdultSite) {
        if (!script || scannedScriptNodes.has(script)) return;
        scannedScriptNodes.add(script);
        extractMediaUrlsFromText(script.textContent || '').forEach(url => {
            registerMediaWithContext(url, 'Deep Scan', document.title, window.location.href, '', isAdultSite);
        });
    }

    function scanSingleElement(el) {
        if (!el || el.nodeType !== 1 || isUserscriptUiNode(el)) return;

        // Twitter / X
        if (window.location.hostname.includes('twitter.com') || window.location.hostname.includes('x.com')) {
            collectContextElements(el, 'article[data-testid="tweet"]').forEach(scanTwitterArticle);
        }
        // Reddit
        else if (window.location.hostname.includes('reddit.com')) {
            collectContextElements(el, 'shreddit-post, div[data-testid="post-container"]').forEach(scanRedditPost);
        }
        // Instagram: posts, reels and profile grids use lazy img/video elements.
        else if (window.location.hostname.includes('instagram.com')) {
            collectContextElements(el, 'article').forEach(scanInstagramArticle);
        }
        // Outros Sites
        else if (window.location.hostname.includes('redgifs.com') ||
                 window.location.hostname.includes('playfetish.com') ||
                 window.location.hostname.includes('theblowers.com') ||
                 window.location.hostname.includes('pholder.com')) {
            const isPholder = window.location.hostname.includes('pholder.com');
            const isAdultSite = !isPholder;
            const source = isPholder ? 'Pholder' : 'P\u00e1gina Din\u00e2mica';
            const attrsToScan = ['src', 'data-src', 'data-url', 'data-video', 'href', 'poster'];
            collectContextElements(el, 'img, video, source, a').forEach(child => {
                const signature = attrsToScan.map(attr => child.getAttribute(attr) || '').join('\u0001');
                if (scannedMediaSignatures.get(child) === signature) return;
                scannedMediaSignatures.set(child, signature);
                attrsToScan.forEach(attr => {
                    const val = child.getAttribute(attr);
                    if (val) registerMediaWithContext(val, source, document.title, window.location.href, '', isAdultSite);
                });
            });
            collectContextElements(el, 'script').forEach(script => scanScriptNode(script, isAdultSite));
        }
    }

    function scheduleIncrementalScan(node) {
        if (!node || node.nodeType !== 1 || isUserscriptUiNode(node)) return;
        pendingScanRoots.add(node);
        if (incrementalScanTimer) return;
        incrementalScanTimer = setTimeout(() => {
            incrementalScanTimer = null;
            const roots = Array.from(pendingScanRoots);
            pendingScanRoots.clear();
            roots.forEach(root => {
                if (!root.isConnected) return;
                scanSingleElement(root);
                injectButtonsInNode(root);
            });
        }, 80);
    }

    function setupLiveAutoScanner() {
        const root = document.body || document.documentElement;
        if (root && typeof MutationObserver === 'function' && !liveMutationObserver) {
            liveMutationObserver = new MutationObserver(mutations => {
                for (const mutation of mutations) {
                    if (mutation.type === 'attributes') {
                        scheduleIncrementalScan(mutation.target);
                        continue;
                    }
                    for (const node of mutation.addedNodes) {
                        if (node.nodeType === 1) scheduleIncrementalScan(node);
                    }
                }
            });

            liveMutationObserver.observe(root, {
                childList: true,
                subtree: true,
                attributes: true,
                attributeFilter: ['src', 'data-src', 'data-url', 'data-video', 'href', 'poster']
            });
        }

        window.addEventListener('scroll', () => {
            clearTimeout(scrollDebounceTimer);
            scrollDebounceTimer = setTimeout(() => scanPageDeeply(), 400);
        }, { passive: true });

        const handleUrlChange = () => {
            clearTimeout(navigationDebounceTimer);
            navigationDebounceTimer = setTimeout(() => {
                lastKnownUrl = window.location.href;
                scanPageDeeply();
                injectInPageButtons();
            }, 600);
        };

        window.addEventListener('popstate', handleUrlChange);

        if (history && history.pushState) {
            const origPush = history.pushState;
            history.pushState = function(...args) {
                const res = origPush.apply(this, args);
                handleUrlChange();
                return res;
            };
        }

        if (history && history.replaceState) {
            const origReplace = history.replaceState;
            history.replaceState = function(...args) {
                const res = origReplace.apply(this, args);
                handleUrlChange();
                return res;
            };
        }
    }

    function scanPageDeeply() {
        const root = document.body || document.documentElement;
        if (!root) return;
        scanSingleElement(root);
    }

    // ==========================================
    // 8. METADADOS E VALIDA\u00c7\u00c3O DE IMAGEM
    // ==========================================
    function updateVideoQualityControls(item) {
        if (!item?.canonicalKey) return;
        document.querySelectorAll('.tg-video-quality-select').forEach(select => {
            if (select.dataset.key !== item.canonicalKey) return;
            const current = normalizeVideoQualityMode(item.selectedVideoQuality);
            select.innerHTML = buildVideoQualityOptions(item);
            select.value = current;
        });
        updateCardInDOM(item);
    }

    async function fetchVideoVariantSizes(item) {
        const variants = getItemVideoVariants(item);
        for (const variant of variants) {
            if (variant.size || !parseHttpUrl(variant.url)) continue;
            try {
                const res = await gmRequestWithRetry(
                    { method: 'HEAD', url: variant.url },
                    { timeout: 8000, retries: 1, acceptedStatuses: status => status >= 200 && status < 400 }
                );
                const match = res.responseHeaders?.match(/content-length:\s*(\d+)/i);
                if (match) variant.size = parseInt(match[1], 10);
            } catch(e) {}
        }
        const selected = chooseVideoFormat(variants, item.selectedVideoQuality);
        if (selected?.size) item.size = selected.size;
        item.videoVariantMetadataDone = true;
        updateVideoQualityControls(item);
    }

    function processVideoVariantMetadataQueue() {
        while (activeVideoVariantMetadata < 2 && videoVariantMetaQueue.length > 0) {
            const item = videoVariantMetaQueue.shift();
            if (!item?.canonicalKey || !mediaMap.has(item.canonicalKey)) continue;
            activeVideoVariantMetadata++;
            fetchVideoVariantSizes(item).finally(() => {
                videoVariantMetaQueuedKeys.delete(item.canonicalKey);
                activeVideoVariantMetadata--;
                processVideoVariantMetadataQueue();
            });
        }
    }

    function queueVideoVariantMetadata(item) {
        if (!item || item.type !== 'video' || item.videoVariantMetadataDone || videoVariantMetaQueuedKeys.has(item.canonicalKey)) return;
        videoVariantMetaQueuedKeys.add(item.canonicalKey);
        videoVariantMetaQueue.push(item);
        processVideoVariantMetadataQueue();
    }

    function queueMetadataFetch(canonicalKey) {
        if (!canonicalKey || metaQueuedKeys.has(canonicalKey)) return;
        metaQueuedKeys.add(canonicalKey);
        metaQueue.push(canonicalKey);
        processMetadataQueue();
    }

    async function processMetadataQueue() {
        if (isProcessingQueue || metaQueue.length === 0) return;
        isProcessingQueue = true;

        try {
            while (metaQueue.length > 0) {
                const key = metaQueue.shift();
                metaQueuedKeys.delete(key);
                const item = mediaMap.get(key);
                if (item && !item.size) {
                    try {
                        const retained = await fetchSizeHead(item);
                        if (retained && mediaMap.has(key) && item.type === 'video' && !item.duration) {
                            await fetchVideoDuration(item);
                        }
                        if (mediaMap.has(key)) updateCardInDOM(item);
                    } catch(e) {
                        item.metadataError = e?.message || 'Falha ao obter metadados';
                    }
                    await sleep(25);
                }
            }
        } finally {
            isProcessingQueue = false;
            updateTabBadges();
            if (metaQueue.length > 0) processMetadataQueue();
        }
    }

    async function fetchSizeHead(item) {
        try {
            const res = await gmRequestWithRetry(
                { method: 'HEAD', url: item.url },
                { timeout: 8000, retries: 1, acceptedStatuses: status => status >= 200 && status < 400 }
            );
            const match = res.responseHeaders?.match(/content-length:\s*(\d+)/i);
            if (match) {
                item.size = parseInt(match[1], 10);
                if (item.type === 'video') {
                    const currentUrl = parseHttpUrl(item.url)?.href;
                    getItemVideoVariants(item).forEach(variant => {
                        if (parseHttpUrl(variant.url)?.href === currentUrl) variant.size = item.size;
                    });
                }
                // Mant\u00e9m o filtro j\u00e1 existente para placeholders/corrompidos.
                if ((item.type === 'video' && item.size < 20480) || (item.type === 'photo' && item.size < 3072)) {
                    mediaMap.delete(item.canonicalKey);
                    rememberDismissedKey(item.canonicalKey);
                    return false;
                }
            }
        } catch(e) {
            item.metadataError = e?.message || 'Falha no HEAD';
        }
        return mediaMap.has(item.canonicalKey);
    }

    function fetchVideoDuration(item) {
        return new Promise(resolve => {
            const vid = document.createElement('video');
            vid.preload = 'metadata';
            let settled = false;
            let timeoutId;
            const cleanup = () => {
                if (settled) return;
                settled = true;
                clearTimeout(timeoutId);
                vid.onloadedmetadata = null;
                vid.onerror = null;
                vid.removeAttribute('src');
                try { vid.load(); } catch(e) {}
                resolve();
            };
            vid.onloadedmetadata = () => {
                if (Number.isFinite(vid.duration)) item.duration = vid.duration;
                cleanup();
            };
            vid.onerror = cleanup;
            timeoutId = setTimeout(cleanup, 4000);
            try {
                vid.src = item.url;
            } catch(e) {
                cleanup();
            }
        });
    }

    function updateCardInDOM(item) {
        const card = document.querySelector(`.tg-card[data-key="${encodeURIComponent(item.canonicalKey)}"]`);
        if (card) {
            const subtext = card.querySelector('.tg-card-subtext');
            if (subtext) {
                const sizeText = item.size ? formatBytes(item.size) : 'Tamanho ?';
                const durationText = item.duration ? ` \u2022 ${formatDuration(item.duration)}` : '';
                subtext.textContent = `${sizeText}${durationText}`;
            }
            const title = card.querySelector('.tg-card-title');
            if (title && item.caption) {
                title.title = item.caption;
            }
        }
    }

    function formatBytes(bytes) {
        if (!bytes || bytes === 0) return 'Tamanho ?';
        const k = 1024;
        const sizes = ['B', 'KB', 'MB', 'GB'];
        const i = Math.floor(Math.log(bytes) / Math.log(k));
        return parseFloat((bytes / Math.pow(k, i)).toFixed(1)) + ' ' + sizes[i];
    }

    function formatDuration(seconds) {
        if (!seconds) return '';
        const m = Math.floor(seconds / 60);
        const s = Math.floor(seconds % 60);
        return `${m}:${s.toString().padStart(2, '0')}`;
    }

    function showToast(msg, duration = 3000) {
        let toast = document.getElementById('tg-toast-universal');
        if (!toast) {
            toast = document.createElement('div');
            toast.id = 'tg-toast-universal';
            (document.body || document.documentElement).appendChild(toast);
        }
        toast.textContent = msg;
        toast.className = 'show';
        clearTimeout(toastTimer);
        toastTimer = setTimeout(() => { if (toast) toast.className = ''; }, duration);
    }

    // ==========================================
    // 9. ENVIO AO TELEGRAM E DOWNLOAD
    // ==========================================
    async function downloadBlob(url, fallbackUrls = [], requestOptions = {}) {
        const candidates = Array.from(new Set([url, ...fallbackUrls].filter(Boolean)));
        let lastError = null;
        const timeout = Number(requestOptions.timeout) > 0 ? Number(requestOptions.timeout) : 60000;
        const retries = Number.isInteger(requestOptions.retries) ? requestOptions.retries : 1;

        for (const candidate of candidates) {
            try {
                const parsed = parseHttpUrl(candidate);
                const isRedditMedia = Boolean(parsed && parsed.hostname.toLowerCase().endsWith('.redd.it'));
                const res = await gmRequestWithRetry(
                    {
                        method: 'GET',
                        url: candidate,
                        responseType: 'blob',
                        ...(isRedditMedia ? { headers: { Referer: 'https://www.reddit.com/' } } : {})
                    },
                    { timeout, retries, acceptedStatuses: status => status >= 200 && status < 300 }
                );
                if (!res.response || typeof res.response.size !== 'number' || res.response.size === 0) {
                    throw new Error('Download retornou um arquivo vazio');
                }
                return res.response;
            } catch (error) {
                lastError = error;
            }
        }

        throw lastError || new Error('Nenhuma URL da midia pode ser baixada');
    }

    function describeMediaFailure(error) {
        const status = Number(error?.status || error?.response?.status || 0);
        const message = String(error?.message || error?.description || '').trim();
        if (status === 401 || status === 403) return 'Acesso bloqueado pela origem (HTTP ' + status + ')';
        if (status === 404) return 'M\u00eddia n\u00e3o encontrada na origem (HTTP 404)';
        if (status === 413) return 'Arquivo maior que o limite aceito pelo Telegram';
        if (status === 429) return 'Limite tempor\u00e1rio de requisi\u00e7\u00f5es atingido';
        if (/timeout/i.test(message)) return 'Tempo limite excedido ao acessar a m\u00eddia';
        if (/arquivo vazio|empty/i.test(message)) return 'A origem retornou um arquivo vazio';
        if (/telegram/i.test(message)) return 'Telegram recusou o envio: ' + message;
        if (/rede|network/i.test(message)) return 'Falha de rede ao acessar a m\u00eddia';
        return message || 'Falha desconhecida ao processar a m\u00eddia';
    }

    function getTelegramFileName(item, index = 0) {
        const ext = item.ext || (item.type === 'video' ? 'mp4' : 'jpg');
        return `media_${Date.now()}_${index}.${ext}`;
    }

    async function postTelegramForm(endpoint, formData) {
        const res = await gmRequest({
            method: 'POST',
            url: `https://api.telegram.org/bot${tgConfig.token}/${endpoint}`,
            data: formData
        }, 60000);

        let data;
        try {
            data = JSON.parse(res.responseText);
        } catch(e) {
            throw new Error(`Resposta inv\u00e1lida do Telegram (HTTP ${res.status})`);
        }
        if (data.ok) return data;
        if (res.status === 429) {
            throw { isRateLimit: true, retryAfter: data.parameters?.retry_after || 5 };
        }
        throw new Error(data.description || `Erro HTTP ${res.status}`);
    }

    function getTelegramMediaCaption(item) {
        const caption = String(item?.caption || '');
        const host = parseHttpUrl(item?.postUrl)?.hostname || '';
        if (item?.source !== 'Pholder' && !/(^|\.)pholder\.com$/i.test(host)) return caption;
        const directUrl = parseHttpUrl(item?.sourceUrl || item?.url)?.href;
        if (!directUrl) return caption;
        // Also repair captions saved by 17.1.0 without changing their post identity.
        const body = (item.postUrl ? caption.split(item.postUrl).join('') : caption)
            .split(directUrl).join('').replace(/\s*\u{1f517}\s*$/u, '').trim();
        const footer = `\n\n${directUrl}`;
        return body.slice(0, Math.max(0, 1024 - footer.length)) + footer;
    }

    async function sendPreparedMediaToTelegram(item, blob, index = 0) {
        const formData = new FormData();
        formData.append('chat_id', tgConfig.chatId);

        const endpoint = item.type === 'video' ? 'sendVideo' : 'sendPhoto';
        const fileField = item.type === 'video' ? 'video' : 'photo';
        formData.append(fileField, blob, getTelegramFileName(item, index));
        const caption = getTelegramMediaCaption(item);
        if (caption) formData.append('caption', caption);
        return postTelegramForm(endpoint, formData);
    }

    async function sendMediaToTelegram(item) {
        if (!tgConfig.token || !tgConfig.chatId) throw new Error('Telegram n\u00e3o configurado.');
        return sendPreparedMediaToTelegram(item, await downloadBlob(item.url, item.fallbackUrls));
    }

    function getTextPostKey(postUrl, rawText = '') {
        const parsed = parseHttpUrl(postUrl);
        if (parsed) {
            parsed.search = '';
            parsed.hash = '';
            return `textpost:${parsed.href.replace(/\/$/, '')}`;
        }
        return `textpost:${String(rawText || window.location.href).trim().slice(0, 180)}`;
    }

    function createTextPostItem(postContext = {}, overrides = {}) {
        const postUrl = parseHttpUrl(postContext.postUrl)?.href || window.location.href;
        const rawText = String(postContext.rawCaption || postContext.text || '').trim();
        const existing = mediaMap.get(getTextPostKey(postUrl, rawText));
        const site = getItemSite({ postUrl });
        return {
            ...(existing || {}),
            canonicalKey: getTextPostKey(postUrl, rawText),
            url: postUrl,
            originalUrl: postUrl,
            type: 'text',
            ext: 'txt',
            source: postContext.source || (site === 'x' ? 'X/Twitter' : site === 'reddit' ? 'Reddit' : 'Post sem mídia'),
            size: null,
            duration: null,
            caption: overrides.caption || postContext.sentCaption || rawText || 'Post sem mídia',
            originalText: rawText,
            postUrl,
            author: postContext.author || '',
            subreddit: postContext.subreddit || '',
            isNsfw: Boolean(postContext.isNsfw),
            hasPerson: false,
            textOnly: true,
            status: overrides.status || 'sending',
            statusMessage: overrides.statusMessage || '',
            timestamp: Date.now(),
            selected: false,
            personDetectionDone: true,
            personDetectionPending: false
        };
    }

    function saveTextPostState(item) {
        if (!item?.canonicalKey) return;
        mediaMap.set(item.canonicalKey, item);
        savePersistedHistory();
        updateTabBadges();
        updateFooterBar();
        renderPanel(true);
    }

    async function sendTextPostToTelegram(postContext = {}) {
        if (!tgConfig.token || !tgConfig.chatId) throw new Error('Telegram n\u00e3o configurado.');

        if (postContext.isNsfw && nsfwConfig.confirmBeforeSend) {
            const confirmed = confirm('Este post foi marcado como conteudo explicito (NSFW).\n\nDeseja enviar o texto para o Telegram?');
            if (!confirmed) return { cancelled: true };
        }

        const originalText = String(postContext.rawCaption || postContext.text || '').trim();
        const translated = await translateToPt(originalText);
        let message = buildSmartCaption({
            translated: translated.translatedText,
            original: originalText,
            postUrl: postContext.postUrl || window.location.href,
            author: postContext.author || '',
            subreddit: postContext.subreddit || '',
            isTranslated: translated.srcLang !== 'pt'
        }).trim();

        if (!message) {
            const tags = buildTelegramTags(postContext.author, postContext.subreddit);
            message = [postContext.postUrl || window.location.href, tags].filter(Boolean).join('\n');
        }
        postContext.sentCaption = message;

        const formData = new FormData();
        formData.append('chat_id', tgConfig.chatId);
        formData.append('text', message.substring(0, 4096));
        formData.append('disable_web_page_preview', 'false');

        let attempts = 2;
        while (attempts > 0) {
            try {
                return await postTelegramForm('sendMessage', formData);
            } catch (error) {
                attempts--;
                if (!error?.isRateLimit || attempts === 0) throw error;
                await sleep((error.retryAfter || 5) * 1000);
            }
        }
    }

    function finishExpressTextSend(button, succeeded) {
        if (!button) return;
        button.disabled = false;
        button.style.pointerEvents = 'auto';
        setExpressButtonState(button, succeeded ? 'success' : 'error');
        setTimeout(() => {
            if (button?.isConnected) resetUnqueuedButton(button);
        }, succeeded ? 3000 : 2000);
    }

    async function sendTextPostFromExpressButton(button, postContext) {
        const item = createTextPostItem(postContext, { status: 'sending' });
        if (activeSendKeys.has(item.canonicalKey)) {
            resetUnqueuedButton(button);
            showToast('Este post já está sendo enviado.');
            return;
        }
        activeSendKeys.add(item.canonicalKey);
        saveTextPostState(item);
        try {
            const result = await sendTextPostToTelegram(postContext);
            if (result?.cancelled) {
                item.status = 'cancelled';
                mediaMap.delete(item.canonicalKey);
                resetUnqueuedButton(button);
                updateTabBadges();
                updateFooterBar();
                renderPanel(true);
                return;
            }
            item.status = 'success';
            item.caption = postContext.sentCaption || item.caption;
            item.statusMessage = 'Post enviado sem mídia';
            finishExpressTextSend(button, true);
            showToast('Post sem midia enviado ao Telegram.');
        } catch (error) {
            item.status = 'failed';
            item.statusMessage = describeMediaFailure(error);
            finishExpressTextSend(button, false);
            throw error;
        } finally {
            activeSendKeys.delete(item.canonicalKey);
            if (item.status !== 'cancelled') saveTextPostState(item);
        }
    }

    async function retryTextPostItem(item) {
        if (!item?.textOnly || activeSendKeys.has(item.canonicalKey)) return;
        activeSendKeys.add(item.canonicalKey);
        item.status = 'sending';
        item.statusMessage = '';
        saveTextPostState(item);
        try {
            const context = {
                rawCaption: item.originalText || item.caption,
                postUrl: item.postUrl,
                author: item.author,
                subreddit: item.subreddit,
                isNsfw: item.isNsfw,
                source: item.source
            };
            const result = await sendTextPostToTelegram(context);
            if (result?.cancelled) {
                item.status = 'failed';
                item.statusMessage = 'Envio cancelado pelo usuário';
                return;
            }
            item.status = 'success';
            item.caption = context.sentCaption || item.caption;
            item.statusMessage = 'Post enviado sem mídia';
            showToast('Post sem midia reenviado ao Telegram.');
        } catch (error) {
            item.status = 'failed';
            item.statusMessage = describeMediaFailure(error);
            showToast(item.statusMessage);
        } finally {
            item.timestamp = Date.now();
            activeSendKeys.delete(item.canonicalKey);
            saveTextPostState(item);
        }
    }

    async function sendPanelItems(items) {
        const textItems = items.filter(item => item?.textOnly);
        const mediaItems = items.filter(item => !item?.textOnly);
        for (const item of textItems) await retryTextPostItem(item);
        if (mediaItems.length) await addToSendQueue(mediaItems);
    }

    async function sendAlbumToTelegram(items) {
        if (!tgConfig.token || !tgConfig.chatId) throw new Error('Telegram n\u00e3o configurado.');

        const prepared = [];
        const failures = [];
        for (const item of items) {
            try {
                prepared.push({ item, blob: await downloadBlob(item.url, item.fallbackUrls) });
            } catch (error) {
                failures.push({ item, message: describeMediaFailure(error) });
            }
        }

        if (prepared.length === 0) return { successful: [], failures, usedAlbum: false };
        if (prepared.length === 1) {
            await sendPreparedMediaToTelegram(prepared[0].item, prepared[0].blob);
            return { successful: [prepared[0].item], failures, usedAlbum: false };
        }

        const formData = new FormData();
        formData.append('chat_id', tgConfig.chatId);
        const media = prepared.map(({ item }, index) => {
            const attachmentName = `file${index}`;
            return {
                type: item.type === 'video' ? 'video' : 'photo',
                media: `attach://${attachmentName}`,
                ...(index === 0 && getTelegramMediaCaption(item) ? { caption: getTelegramMediaCaption(item) } : {})
            };
        });
        formData.append('media', JSON.stringify(media));
        prepared.forEach(({ item, blob }, index) => {
            formData.append(`file${index}`, blob, getTelegramFileName(item, index));
        });
        await postTelegramForm('sendMediaGroup', formData);
        return { successful: prepared.map(({ item }) => item), failures, usedAlbum: true };
    }

    function getPostGroupKey(item) {
        const parsed = parseHttpUrl(item?.postUrl);
        // Pholder 17.1.0 stored the listing URL, not a verified post permalink.
        // Apply this guard to old history too; never turn a listing into an album.
        if (/(^|\.)pholder\.com$/i.test(parsed?.hostname || '') || item?.source === 'Pholder') {
            return `media:${item?.canonicalKey || item?.url}`;
        }
        if (parsed) {
            parsed.search = '';
            parsed.hash = '';
            return `post:${parsed.href.replace(/\/$/, '')}`;
        }
        return `media:${item?.canonicalKey || Math.random()}`;
    }

    function buildSendJobs(items) {
        const grouped = new Map();
        items.forEach(item => {
            const key = getPostGroupKey(item);
            const group = grouped.get(key) || [];
            group.push(item);
            grouped.set(key, group);
        });

        const jobs = [];
        grouped.forEach(group => {
            for (let start = 0; start < group.length; start += 10) {
                const chunk = group.slice(start, start + 10);
                jobs.push({ items: chunk, requestedAlbum: chunk.length > 1 });
            }
        });
        return jobs;
    }

    function getSendProgressText() {
        const waiting = sendQueue.reduce((total, job) => total + (job?.items?.length || 0), 0);
        const active = activeSendJob?.items?.length || 0;
        return `${sendProgressSettled}/${sendProgressTotal} processadas \u2022 ${active + waiting} pendente(s)`;
    }

    async function waitForQueueResume() {
        while (isSendQueuePaused) {
            await sleep(250);
        }
    }

    function cancelPendingSendQueue() {
        const pendingJobs = sendQueue.splice(0);
        const pendingItems = pendingJobs.flatMap(job => job?.items || []);
        if (pendingItems.length === 0) {
            showToast('N\u00e3o h\u00e1 itens pendentes para cancelar.');
            return;
        }
        pendingItems.forEach(item => {
            item.status = 'failed';
            item.statusMessage = 'Cancelado pelo usu\u00e1rio antes do envio';
            item.timestamp = Date.now();
            activeSendKeys.delete(item.canonicalKey);
            releaseSendButtonsForKey(item.canonicalKey, false);
        });
        sendProgressSettled += pendingItems.length;
        savePersistedHistory();
        updateTabBadges();
        updateFooterBar();
        renderPanel(true);
        showToast(`${pendingItems.length} m\u00eddia(s) pendente(s) cancelada(s).`);
    }

    function setExpressButtonState(button, state = 'ready') {
        if (!button) return;
        const states = {
            ready: { label: `${icon('send')} TG`, title: 'Enviar post ou midia para o Telegram' },
            working: { label: icon('clock'), title: 'Processando postagem...' },
            success: { label: `${icon('check')} Enviado`, title: 'Postagem enviada ao Telegram' },
            alreadySent: { label: `${icon('check')} Já enviado`, title: 'Esta postagem já foi enviada ao Telegram' },
            error: { label: `${icon('warning')} Erro`, title: 'Nao foi possivel processar a postagem' }
        };
        const current = states[state] || states.ready;
        button.innerHTML = current.label;
        button.classList.toggle('already-sent', state === 'alreadySent' || state === 'success');
        button.title = current.title;
        button.setAttribute('aria-label', current.title);
    }

    function trackSendButton(button, keys) {
        if (!button || keys.length === 0) return;
        button.disabled = true;
        button.style.pointerEvents = 'none';
        setExpressButtonState(button, 'working');
        const pending = sendButtonPendingKeys.get(button) || new Set();
        keys.forEach(key => pending.add(key));
        sendButtonPendingKeys.set(button, pending);
    }

    function releaseSendButtonsForKey(canonicalKey, succeeded) {
        sendButtonPendingKeys.forEach((keys, button) => {
            if (!succeeded) sendButtonsWithFailure.add(button);
            keys.delete(canonicalKey);
            if (keys.size > 0) return;
            sendButtonPendingKeys.delete(button);
            const allSucceeded = succeeded && !sendButtonsWithFailure.has(button);
            sendButtonsWithFailure.delete(button);
            button.disabled = false;
            button.style.pointerEvents = 'auto';
            setExpressButtonState(button, allSucceeded ? 'success' : 'error');
            setTimeout(() => {
                if (button?.isConnected) setExpressButtonState(button, isPreviouslySentPost(button.dataset.postUrl) ? 'alreadySent' : 'ready');
            }, 3000);
        });
    }

    function resetUnqueuedButton(button) {
        if (!button) return;
        button.disabled = false;
        button.style.pointerEvents = 'auto';
        setExpressButtonState(button, isPreviouslySentPost(button.dataset.postUrl) ? 'alreadySent' : 'ready');
    }

    async function refreshLegacyRedditItemsBeforeSend(items) {
        const resolvedByPost = new Map();
        const refreshed = [];

        for (const item of items) {
            const postUrl = parseHttpUrl(item?.postUrl);
            const isRedditPost = Boolean(postUrl && /(^|\.)reddit\.com$/i.test(postUrl.hostname) && postUrl.pathname.includes('/comments/'));
            if (!isRedditPost || item.source === 'Reddit API') {
                refreshed.push(item);
                continue;
            }

            const postKey = getPostGroupKey(item);
            if (!resolvedByPost.has(postKey)) {
                resolvedByPost.set(postKey, await getRedditPostData(postUrl.href).catch(() => []));
            }
            const resolvedItems = resolvedByPost.get(postKey) || [];
            const replacement = resolvedItems.find(candidate => candidate.canonicalKey === item.canonicalKey) ||
                                (resolvedItems.length === 1 ? resolvedItems[0] : null);
            refreshed.push(replacement ? mergeExtractedItem(replacement, 'Reddit API') : item);
        }

        return refreshed.filter(Boolean);
    }

    async function addToSendQueue(itemsArray, customBtn = null) {
        if (itemsArray.length === 0) return;
        if (!tgConfig.token || !tgConfig.chatId) {
            resetUnqueuedButton(customBtn);
            showToast('Configure o Token e o Chat ID nas configura\u00e7\u00f5es.');
            return;
        }

        itemsArray = await refreshLegacyRedditItemsBeforeSend(itemsArray);

        const uniqueItems = Array.from(new Map(itemsArray.filter(item => item?.canonicalKey).map(item => [item.canonicalKey, item])).values());
        const newItems = uniqueItems.filter(item => !activeSendKeys.has(item.canonicalKey));
        const alreadyActiveKeys = uniqueItems.filter(item => activeSendKeys.has(item.canonicalKey)).map(item => item.canonicalKey);

        if (newItems.length === 0) {
            if (customBtn && alreadyActiveKeys.length > 0) trackSendButton(customBtn, alreadyActiveKeys);
            showToast('Esta m\u00eddia j\u00e1 est\u00e1 na fila de envio.');
            if (!alreadyActiveKeys.length) resetUnqueuedButton(customBtn);
            return;
        }

        const nsfwItems = newItems.filter(i => i.isNsfw);
        if (nsfwItems.length > 0 && nsfwConfig.confirmBeforeSend) {
            const ok = confirm(`${nsfwItems.length} m\u00eddia(s) selecionada(s) s\u00e3o conte\u00fado expl\u00edcito (NSFW).\n\nDeseja confirmar o envio para o Telegram?`);
            if (!ok) {
                resetUnqueuedButton(customBtn);
                return;
            }
        }

        if (customBtn && alreadyActiveKeys.length > 0) trackSendButton(customBtn, alreadyActiveKeys);

        if (!isSendQueueRunning && sendQueue.length === 0 && !activeSendJob) {
            sendProgressTotal = 0;
            sendProgressSettled = 0;
            isSendQueuePaused = false;
        }

        newItems.forEach(item => {
            activeSendKeys.add(item.canonicalKey);
            item.status = 'sending';
            item.selected = false;
        });
        sendQueue.push(...buildSendJobs(newItems));
        sendProgressTotal += newItems.length;
        trackSendButton(customBtn, newItems.map(item => item.canonicalKey));

        updateTabBadges();
        updateFooterBar();
        renderPanel(true);
        showToast(`${newItems.length} m\u00eddia(s) adicionada(s) \u00e0 fila de envio.`);

        if (!isSendQueueRunning) {
            processSendQueue();
        }
    }

    async function processSendQueue() {
        if (isSendQueueRunning) return;
        isSendQueueRunning = true;

        let successCount = 0;
        let failureCount = 0;

        try {
            while (sendQueue.length > 0) {
                await waitForQueueResume();
                const job = sendQueue.shift();
                const jobItems = job?.items || [];
                if (jobItems.length === 0) continue;
                activeSendJob = job;
                let result = null;
                let errorMsg = '';

                try {
                    jobItems.forEach(item => { item.status = 'sending'; });
                    updateTabBadges();
                    renderPanel(true);

                    let retries = 2;
                    while (retries > 0 && !result) {
                        try {
                            if (job.requestedAlbum) {
                                result = await sendAlbumToTelegram(jobItems);
                            } else {
                                await sendMediaToTelegram(jobItems[0]);
                                result = { successful: [jobItems[0]], failures: [], usedAlbum: false };
                            }
                        } catch (err) {
                            if (err?.isRateLimit) {
                                retries--;
                                if (retries > 0) await sleep((err.retryAfter || 5) * 1000);
                            } else {
                                errorMsg = err?.message || 'Falha no envio';
                                break;
                            }
                        }
                    }

                    const successfulKeys = new Set(result?.successful?.map(item => item.canonicalKey) || []);
                    const failuresByKey = new Map((result?.failures || []).map(failure => [failure.item.canonicalKey, failure.message]));
                    jobItems.forEach(item => {
                        const sent = successfulKeys.has(item.canonicalKey);
                        item.status = sent ? 'success' : 'failed';
                        item.statusMessage = sent ? (result?.usedAlbum ? 'Enviado em \u00e1lbum' : 'Enviado com sucesso') :
                            (failuresByKey.get(item.canonicalKey) || describeMediaFailure({ message: errorMsg }) || 'Erro desconhecido');
                        item.timestamp = Date.now();
                        if (sent) successCount++;
                        else failureCount++;
                    });
                } catch(e) {
                    jobItems.forEach(item => {
                        item.status = 'failed';
                        item.statusMessage = describeMediaFailure(e);
                        item.timestamp = Date.now();
                        failureCount++;
                    });
                } finally {
                    jobItems.forEach(item => {
                        activeSendKeys.delete(item.canonicalKey);
                        releaseSendButtonsForKey(item.canonicalKey, item.status === 'success');
                    });
                    savePersistedHistory();
                    sendProgressSettled += jobItems.length;
                    activeSendJob = null;
                    updateTabBadges();
                    updateFooterBar();
                    renderPanel(true);
                }
                await sleep(900);
            }
        } finally {
            isSendQueueRunning = false;
            if (sendQueue.length > 0) processSendQueue();
        }

        if (sendButtonPendingKeys.size === 0) {
            const summary = failureCount > 0 ? `Envio finalizado: ${successCount} enviada(s), ${failureCount} com falha.` :
                `Envio conclu\u00eddo: ${successCount} enviada(s).`;
            showToast(summary);
        }

        updateTabBadges();
        renderPanel(true);
    }

    async function downloadItemDirectly(item) {
        const ext = item.ext || (item.type === 'video' ? 'mp4' : 'jpg');
        const filename = `media_${Date.now()}.${ext}`;

        showToast(`Preparando ${filename}...`);
        try {
            const blob = item.localBlob || await downloadBlob(item.url, item.fallbackUrls || []);
            const objectUrl = URL.createObjectURL(blob);
            const revoke = () => setTimeout(() => URL.revokeObjectURL(objectUrl), 30000);
            if (typeof GM_download === 'function') {
                GM_download({ url: objectUrl, name: filename, saveAs: false, onload: revoke, onerror: revoke });
            } else {
                const a = document.createElement('a');
                a.href = objectUrl;
                a.download = filename;
                (document.body || document.documentElement).appendChild(a);
                a.click();
                a.remove();
                revoke();
            }
            showToast(`Baixando ${filename}...`);
        } catch (error) {
            showToast(describeMediaFailure(error));
            if (item.url) window.open(item.url, '_blank');
        }
    }

    function openLocalMediaDatabase() {
        return new Promise((resolve, reject) => {
            if (!('indexedDB' in window)) {
                reject(new Error('Armazenamento local indisponível neste navegador'));
                return;
            }
            const request = indexedDB.open(LOCAL_MEDIA_DB_NAME, 1);
            request.onupgradeneeded = () => {
                const db = request.result;
                if (!db.objectStoreNames.contains(LOCAL_MEDIA_STORE_NAME)) {
                    db.createObjectStore(LOCAL_MEDIA_STORE_NAME, { keyPath: 'canonicalKey' });
                }
            };
            request.onsuccess = () => resolve(request.result);
            request.onerror = () => reject(request.error || new Error('Não foi possível abrir o armazenamento local'));
            request.onblocked = () => reject(new Error('O armazenamento local está bloqueado por outra aba'));
        });
    }

    async function getLocalMediaRecord(canonicalKey) {
        const db = await openLocalMediaDatabase();
        return new Promise((resolve, reject) => {
            const request = db.transaction(LOCAL_MEDIA_STORE_NAME, 'readonly').objectStore(LOCAL_MEDIA_STORE_NAME).get(canonicalKey);
            request.onsuccess = () => { db.close(); resolve(request.result || null); };
            request.onerror = () => { db.close(); reject(request.error || new Error('Falha ao consultar mídia local')); };
        });
    }

    async function putLocalMediaRecord(record) {
        const db = await openLocalMediaDatabase();
        return new Promise((resolve, reject) => {
            const request = db.transaction(LOCAL_MEDIA_STORE_NAME, 'readwrite').objectStore(LOCAL_MEDIA_STORE_NAME).put(record);
            request.onsuccess = () => { db.close(); resolve(); };
            request.onerror = () => { db.close(); reject(request.error || new Error('Falha ao salvar mídia local')); };
        });
    }

    async function deleteLocalMediaRecord(canonicalKey) {
        const db = await openLocalMediaDatabase();
        return new Promise((resolve, reject) => {
            const request = db.transaction(LOCAL_MEDIA_STORE_NAME, 'readwrite').objectStore(LOCAL_MEDIA_STORE_NAME).delete(canonicalKey);
            request.onsuccess = () => { localMediaKeys.delete(canonicalKey); db.close(); resolve(); };
            request.onerror = () => { db.close(); reject(request.error || new Error('Falha ao remover mídia local')); };
        });
    }

    async function getAllLocalMediaRecords() {
        const db = await openLocalMediaDatabase();
        return new Promise((resolve, reject) => {
            const request = db.transaction(LOCAL_MEDIA_STORE_NAME, 'readonly').objectStore(LOCAL_MEDIA_STORE_NAME).getAll();
            request.onsuccess = () => { db.close(); resolve(Array.isArray(request.result) ? request.result : []); };
            request.onerror = () => { db.close(); reject(request.error || new Error('Falha ao listar mídias salvas')); };
        });
    }

    async function refreshLocalMediaCount() {
        try {
            const records = await getAllLocalMediaRecords();
            localMediaKeys.clear();
            records.forEach(record => { if (record?.canonicalKey) localMediaKeys.add(record.canonicalKey); });
            localMediaCount = records.length;
            hideHandledDetectedItems();
            const badge = document.getElementById('tg-badge-saved');
            if (badge) badge.textContent = localMediaCount;
        } catch (_) {
            localMediaCount = 0;
        }
    }

    function updateLocalMediaControls(item) {
        if (!item?.canonicalKey) return;
        document.querySelectorAll('.btn-local-media').forEach(button => {
            if (button.dataset.key !== item.canonicalKey) return;
            const saved = Boolean(item.localSaved);
            button.classList.toggle('saved', saved);
            button.title = saved ? 'Remover do armazenamento local' : 'Salvar somente no navegador';
            button.innerHTML = saved ? `${icon('trash')} Remover salva` : `${icon('download')} Salvar`;
        });
    }

    async function ensureLocalMediaState(item) {
        if (!item?.canonicalKey || item.textOnly || localMediaChecks.has(item.canonicalKey)) return;
        localMediaChecks.add(item.canonicalKey);
        try {
            item.localSaved = Boolean(await getLocalMediaRecord(item.canonicalKey));
            updateLocalMediaControls(item);
        } catch (_) {
            // A ação continua disponível; o erro detalhado só é mostrado quando o usuário clicar nela.
        }
    }

    function localMediaErrorMessage(error) {
        if (error?.name === 'QuotaExceededError') return 'Sem espaço no navegador. Remova mídias locais ou libere espaço.';
        return error?.message || 'Não foi possível salvar localmente.';
    }

    async function toggleLocalMediaSave(item) {
        if (!item || item.textOnly) return;
        try {
            if (item.localSaved) {
                await deleteLocalMediaRecord(item.canonicalKey);
                item.localSaved = false;
                updateLocalMediaControls(item);
                refreshLocalMediaCount();
                showToast('Mídia removida do armazenamento local.');
                return;
            }
            showToast('Salvando mídia no navegador...');
            const blob = await downloadBlob(item.url, item.fallbackUrls || []);
            await putLocalMediaRecord({
                canonicalKey: item.canonicalKey,
                blob,
                type: item.type,
                ext: item.ext || (item.type === 'video' ? 'mp4' : 'jpg'),
                caption: item.caption || '',
                postUrl: item.postUrl || '',
                sourceUrl: item.url || '',
                source: item.source || '',
                savedAt: Date.now(),
                size: blob.size
            });
            item.localSaved = true;
            localMediaKeys.add(item.canonicalKey);
            localMediaChecks.add(item.canonicalKey);
            refreshLocalMediaCount();
            updateLocalMediaControls(item);
            showToast('Mídia salva no navegador. Ela não aparecerá na galeria.');
        } catch (error) {
            showToast(localMediaErrorMessage(error));
        }
    }

    function getShareMimeType(item, blob) {
        const ext = String(item?.ext || '').toLowerCase();
        if (item?.type === 'video') return ext === 'webm' ? 'video/webm' : 'video/mp4';
        if (ext === 'png') return 'image/png';
        if (ext === 'gif') return 'image/gif';
        if (ext === 'webp') return 'image/webp';
        return /^image\//i.test(blob?.type || '') ? blob.type : 'image/jpeg';
    }

    function getShareFileName(item, mimeType) {
        const extensionByMime = {
            'video/mp4': 'mp4',
            'video/webm': 'webm',
            'image/jpeg': 'jpg',
            'image/png': 'png',
            'image/gif': 'gif',
            'image/webp': 'webp'
        };
        const ext = extensionByMime[mimeType] || item.ext || (item.type === 'video' ? 'mp4' : 'jpg');
        return `media_${Date.now()}.${ext}`;
    }

    function copyShareCaption(caption) {
        if (!caption) return;
        try {
            if (typeof GM_setClipboard === 'function') GM_setClipboard(caption);
            else navigator.clipboard?.writeText(caption).catch(() => {});
        } catch (_) {}
    }

    function showPreparedShareDialog(item, blob) {
        const caption = getTelegramMediaCaption(item);
        const mimeType = getShareMimeType(item, blob);
        const file = new File([blob], getShareFileName(item, mimeType), { type: mimeType });
        const isLargeVideo = item.type === 'video' && blob.size >= 100 * 1024 * 1024;
        let overlay = document.getElementById('tg-share-overlay');
        if (!overlay) {
            overlay = document.createElement('div');
            overlay.id = 'tg-share-overlay';
            (document.body || document.documentElement).appendChild(overlay);
        }
        overlay.innerHTML = `<div class="tg-share-box" role="dialog" aria-modal="true">
            <h3>${item.type === 'video' ? 'Vídeo' : 'Mídia'} pronto para compartilhar</h3>
            <p id="tg-share-status"></p>
            <div class="tg-share-box-actions">
                <button class="tg-share-cancel" type="button">Cancelar</button>
                <button class="tg-share-confirm" type="button">Compartilhar ${item.type === 'video' ? 'vídeo' : 'mídia'}</button>
            </div>
        </div>`;
        const status = overlay.querySelector('#tg-share-status');
        if (status) status.textContent = isLargeVideo
            ? `${formatBytes(blob.size)} preparado. Para aumentar a compatibilidade, o vídeo será compartilhado sozinho e a legenda será copiada para você colar no aplicativo.`
            : `${formatBytes(blob.size)} preparado. Toque em “Compartilhar” para escolher o aplicativo.`;
        overlay.classList.add('open');
        const close = () => overlay.classList.remove('open');
        overlay.querySelector('.tg-share-cancel').onclick = close;
        overlay.onclick = event => { if (event.target === overlay) close(); };
        overlay.querySelector('.tg-share-confirm').onclick = () => {
            // Esta chamada ocorre diretamente no segundo toque do usuário; o Android aceita a gesture.
            close();
            const text = caption || item.url || '';
            if (typeof navigator.share !== 'function') {
                navigator.clipboard?.writeText(text).then(() => showToast('Legenda copiada: compartilhamento nativo indisponível.')).catch(() => showToast('Compartilhamento indisponível neste navegador.'));
                return;
            }
            if (typeof navigator.canShare === 'function' && !navigator.canShare({ files: [file] })) {
                showShareLinkFallback(item);
                return;
            }
            if (isLargeVideo) copyShareCaption(text);
            const payload = isLargeVideo
                ? { files: [file] }
                : { title: item.source || 'Mídia', text, files: [file] };
            let sharePromise;
            try {
                sharePromise = navigator.share(payload);
            } catch (error) {
                if (error?.name === 'NotAllowedError' || /permission|gesture|denied/i.test(String(error?.message || ''))) showShareLinkFallback(item);
                else if (error?.name !== 'AbortError') showToast(describeMediaFailure(error));
                return;
            }
            Promise.resolve(sharePromise).catch(error => {
                if (error?.name === 'NotAllowedError' || /permission|gesture|denied/i.test(String(error?.message || ''))) {
                    showShareLinkFallback(item);
                } else if (error?.name !== 'AbortError') {
                    showToast(describeMediaFailure(error));
                }
            });
        };
    }

    function showShareLinkFallback(item) {
        const caption = getTelegramMediaCaption(item);
        const directUrl = item.sourceUrl || item.url || '';
        let overlay = document.getElementById('tg-share-overlay');
        if (!overlay) return;
        overlay.innerHTML = `<div class="tg-share-box" role="dialog" aria-modal="true">
            <h3>Compartilhamento de arquivo recusado</h3>
            <p>O Android ou o navegador não aceitou este arquivo. Isso é comum em vídeos muito grandes. Você ainda pode compartilhar a legenda e o link direto da mídia.</p>
            <div class="tg-share-box-actions">
                <button class="tg-share-cancel" type="button">Cancelar</button>
                <button class="tg-share-confirm" type="button">Compartilhar link</button>
            </div>
        </div>`;
        overlay.classList.add('open');
        const close = () => overlay.classList.remove('open');
        overlay.querySelector('.tg-share-cancel').onclick = close;
        overlay.onclick = event => { if (event.target === overlay) close(); };
        overlay.querySelector('.tg-share-confirm').onclick = () => {
            close();
            try {
                const result = navigator.share({
                    title: item.source || 'Mídia',
                    text: caption || directUrl,
                    url: directUrl
                });
                Promise.resolve(result).catch(error => {
                    if (error?.name !== 'AbortError') showToast('O compartilhamento foi recusado pelo Android.');
                });
            } catch (_) {
                showToast('O compartilhamento foi recusado pelo Android.');
            }
        };
    }

    async function shareMediaWithCaption(item) {
        if (!item || item.textOnly) return;
        if (typeof navigator.share !== 'function') {
            try {
                await navigator.clipboard.writeText(getTelegramMediaCaption(item) || item.url || '');
                showToast('Compartilhamento nativo indisponível. Legenda copiada.');
            } catch (_) {
                showToast('Compartilhamento nativo indisponível neste navegador.');
            }
            return;
        }
        try {
            if (item.localBlob) {
                showPreparedShareDialog(item, item.localBlob);
                return;
            }
            showToast('Preparando compartilhamento...');
            const blob = await downloadBlob(item.url, item.fallbackUrls || [], {
                timeout: item.type === 'video' ? 300000 : 60000,
                retries: 0
            });
            showPreparedShareDialog(item, blob);
        } catch (error) {
            showToast(describeMediaFailure(error));
        }
    }

    // ==========================================
    // 10. BOT\u00d5ES NO FEED (TWITTER / REDDIT)
    // ==========================================
    function createExpressButton(onClickHandler, isReddit = false, alreadySent = false, postUrl = '') {
        const btn = document.createElement('button');
        btn.className = `tg-express-btn ${isReddit ? 'reddit-btn' : ''}`;
        btn.dataset.postUrl = postUrl;
        setExpressButtonState(btn, alreadySent ? 'alreadySent' : 'ready');

        const stop = (e) => {
            e.stopPropagation();
            e.stopImmediatePropagation();
        };

        btn.addEventListener('mousedown', stop, true);
        btn.addEventListener('pointerdown', stop, true);
        btn.addEventListener('touchstart', stop, { passive: true, capture: true });

        btn.addEventListener('click', async (e) => {
            e.preventDefault();
            stop(e);
            if (btn.disabled) return;
            btn.disabled = true;
            btn.style.pointerEvents = 'none';
            setExpressButtonState(btn, 'working');
            try {
                await onClickHandler(btn);
            } catch(err) {
                console.warn('[Media Extractor] Falha no bot\u00e3o expresso:', err);
                showToast(err?.message || 'Falha ao extrair a postagem');
                resetUnqueuedButton(btn);
            }
        }, true);

        return btn;
    }

    function getVisiblePostMedia(root, context) {
        const items = new Map();
        const roots = [root];
        // Reddit custom elements may keep players inside open shadow roots.
        for (let i = 0; i < roots.length; i++) {
            roots[i].querySelectorAll('*').forEach(el => {
                if (el.shadowRoot) roots.push(el.shadowRoot);
            });
            roots[i].querySelectorAll('img, video, source').forEach(el => {
                const src = el.currentSrc || el.src || el.getAttribute('src');
                const url = parseHttpUrl(src);
                if (!url || !/^(pbs\.twimg\.com|video\.twimg\.com|i\.redd\.it|preview\.redd\.it|v\.redd\.it)$/.test(url.hostname)) return;
                if (url.hostname === 'pbs.twimg.com' && !url.pathname.startsWith('/media/')) return;
                const info = getCanonicalMediaInfo(src);
                if (info) items.set(info.canonicalKey, { ...info, ...context,
                    caption: context.rawCaption, status: 'detected' });
            });
        }
        return Array.from(items.values());
    }

    function postHasMediaEvidence(root) {
        if (root.querySelector('video, source, shreddit-player, [data-testid="tweetPhoto"], [data-testid="videoPlayer"], [data-testid="sensitiveMediaWarning"], [slot="post-media-container"]')) return true;
        if (/^(image|video|gallery|gif|crosspost)$/.test(root.getAttribute('post-type') || '')) return true;
        return getVisiblePostMedia(root, {}).length > 0;
    }

    async function sendResolvedPost(button, root, context, resolve, source) {
        const visible = getVisiblePostMedia(root, context);
        let items;
        try {
            items = await resolve();
        } catch (error) {
            // A visible video may be a blob and require API resolution; do not send
            // only the photos from a mixed post when its video cannot be resolved.
            if (!visible.length || root.querySelector('video, shreddit-player, [data-testid="videoPlayer"]')) throw error;
            items = visible;
        }
        if (!items.length && visible.length) items = visible;
        if (items.length) {
            const merged = items.map(item => mergeExtractedItem(item, source)).filter(Boolean);
            await addToSendQueue(merged, button);
        } else if (postHasMediaEvidence(root)) {
            throw new Error('O post tem midia, mas ela ainda nao foi resolvida. Aguarde carregar e tente novamente.');
        } else {
            await sendTextPostFromExpressButton(button, context);
        }
    }

    function injectButtonsInNode(root) {
        if (!root || root.nodeType !== 1) return;

        if (window.location.hostname.includes('twitter.com') || window.location.hostname.includes('x.com')) {
            const articles = collectContextElements(root, 'article[data-testid="tweet"]');
            articles.forEach(article => {
                const actionBar = article.querySelector('[data-testid="reply"]')?.closest('[role="group"]') ||
                                  article.querySelector('[role="group"]');
                if (actionBar) {
                    const existingButtons = Array.from(article.querySelectorAll('.tg-express-btn'));
                    existingButtons.slice(1).forEach(button => button.remove());
                    if (existingButtons[0]) {
                        const postUrl = getTwitterPostContext(article).postUrl;
                        existingButtons[0].dataset.postUrl = postUrl;
                        setExpressButtonState(existingButtons[0], isPreviouslySentPost(postUrl) ? 'alreadySent' : 'ready');
                        article.classList.add('tg-injected');
                        return;
                    }
                    const postContext = getTwitterPostContext(article);
                    const btn = createExpressButton(async (button) => {
                        const context = getTwitterPostContext(article);
                        await sendResolvedPost(button, article, context, () =>
                            getTwitterPostData(context.postUrl.match(/\/status\/(\d+)/)?.[1]), 'Twitter API');
                    }, false, isPreviouslySentPost(postContext.postUrl), postContext.postUrl);
                    actionBar.appendChild(btn);
                    article.classList.add('tg-injected');
                }
            });
        } else if (window.location.hostname.includes('reddit.com')) {
            const posts = collectContextElements(root, 'shreddit-post, div[data-testid="post-container"]');
            posts.forEach(post => {
                const existingButtons = Array.from(post.querySelectorAll('.tg-express-btn'));
                existingButtons.slice(1).forEach(button => button.remove());
                if (existingButtons[0]) {
                    const postUrl = getRedditPostContext(post).postUrl;
                    existingButtons[0].dataset.postUrl = postUrl;
                    setExpressButtonState(existingButtons[0], isPreviouslySentPost(postUrl) ? 'alreadySent' : 'ready');
                    post.classList.add('tg-injected');
                    return;
                }
                const postContext = getRedditPostContext(post);
                const btn = createExpressButton(async (button) => {
                    const context = getRedditPostContext(post);
                    await sendResolvedPost(button, post, context, () =>
                        getRedditPostData(context.postUrl), 'Reddit API');
                }, true, isPreviouslySentPost(postContext.postUrl), postContext.postUrl);

                const actionRow = post.querySelector('div[slot="action-row"], shreddit-post-action-row, [role="toolbar"], div[class*="action-row"]') ||
                                  post.querySelector('div[class*="flex"][class*="items-center"]:last-child');

                if (actionRow) {
                    actionRow.appendChild(btn);
                } else {
                    btn.style.margin = '8px';
                    post.appendChild(btn);
                }
                post.classList.add('tg-injected');
            });
        }
    }

    function buildRedditJsonUrl(permalink) {
        const parsed = parseHttpUrl(permalink, 'https://www.reddit.com');
        if (!parsed || !/(^|\.)reddit\.com$/i.test(parsed.hostname)) return null;
        let pathname = parsed.pathname.replace(/\/+$/, '');
        if (!pathname.endsWith('.json')) pathname += '.json';
        const url = new URL(`https://www.reddit.com${pathname}`);
        url.searchParams.set('raw_json', '1');
        return url.href;
    }

    function getRedditPostMediaInfo(rawUrl, preserveJsonPreview = false) {
        const parsed = parseHttpUrl(rawUrl);
        if (!parsed) return null;

        const info = getCanonicalMediaInfo(parsed.href);
        if (!info) return null;

        // Quando a URL veio do JSON do post, preview.redd.it pode ser exatamente o
        // recurso ainda visivel no Reddit. Preserve-a e mantenha i.redd.it como fallback.
        if (parsed.hostname.toLowerCase() === 'preview.redd.it' && preserveJsonPreview) {
            return {
                ...info,
                url: parsed.href,
                originalUrl: parsed.href,
                fallbackUrls: info.url !== parsed.href ? [info.url] : []
            };
        }
        return info;
    }

    async function getRedditPostData(permalink) {
        const apiUrl = buildRedditJsonUrl(permalink);
        if (!apiUrl) throw new Error('Link do post Reddit indisponivel. Tente novamente.');
        try {
            const res = await gmRequestWithRetry({ method: 'GET', url: apiUrl }, { timeout: 12000, retries: 1 });
            const data = JSON.parse(res.responseText);
            const post = data[0]?.data?.children?.[0]?.data;
            if (!post) throw new Error('Resposta do Reddit sem dados do post.');

            const rawText = post.selftext ? `${post.title}\n\n${post.selftext.substring(0, 350)}` : post.title;
            const postUrl = parseHttpUrl(post.permalink, 'https://www.reddit.com')?.href || 'https://www.reddit.com';
            const author = `u/${post.author || 'reddit'}`;
            const subreddit = post.subreddit_name_prefixed || (post.subreddit ? `r/${post.subreddit}` : '');
            const isNsfw = Boolean(post.over_18 || post.thumbnail === 'nsfw');

            const trans = await translateToPt(rawText);
            const caption = buildSmartCaption({
                translated: trans.translatedText,
                original: rawText,
                postUrl,
                author,
                subreddit,
                isTranslated: trans.srcLang !== 'pt'
            });

            const items = [];
            const redditVideo = post.secure_media?.reddit_video || post.media?.reddit_video || post.preview?.reddit_video_preview;
            if (redditVideo?.fallback_url) {
                const info = getRedditPostMediaInfo(redditVideo.fallback_url);
                if (info) items.push({ ...info, source: 'Reddit API', caption, postUrl, author, subreddit, isNsfw, status: 'detected' });
            } else if (post.is_gallery && post.media_metadata && post.gallery_data?.items) {
                post.gallery_data.items.forEach(galleryItem => {
                    const meta = post.media_metadata[galleryItem.media_id];
                    const mediaUrl = meta?.s && (meta.s.u || meta.s.gif || meta.s.mp4);
                    const info = mediaUrl ? getRedditPostMediaInfo(mediaUrl, true) : null;
                    if (info) items.push({ ...info, source: 'Reddit API', caption, postUrl, author, subreddit, isNsfw, status: 'detected' });
                });
            } else {
                const originalUrl = post.url_overridden_by_dest || post.url;
                const originalInfo = getRedditPostMediaInfo(originalUrl);
                const previewUrl = post.preview?.images?.[0]?.source?.url || '';
                const previewInfo = previewUrl ? getRedditPostMediaInfo(previewUrl, true) : null;
                const info = previewInfo || originalInfo;
                if (info) {
                    const fallbackUrls = Array.from(new Set([
                        ...(info.fallbackUrls || []),
                        ...(originalInfo?.url && originalInfo.url !== info.url ? [originalInfo.url] : [])
                    ]));
                    items.push({ ...info, fallbackUrls, source: 'Reddit API', caption, postUrl, author, subreddit, isNsfw, status: 'detected' });
                }
            }
            if (!items.length && (post.is_video || post.is_gallery || post.media || post.secure_media ||
                post.crosspost_parent || (post.url && !post.is_self))) {
                throw new Error('Post com midia ou link externo ainda nao resolvido.');
            }
            return items;
        } catch(e) {
            console.warn('[Media Extractor] Falha ao consultar Reddit:', e);
            throw new Error('Nao foi possivel confirmar as midias do Reddit. Tente novamente.');
        }
    }

    function normalizeTwitterApiPayload(data, tweetId) {
        if (data?.status && Number(data.code) === 200) {
            const status = data.status;
            const media = status.media || {};
            let entries = Array.isArray(media.all) && media.all.length
                ? media.all
                : [...(Array.isArray(media.photos) ? media.photos : []),
                   ...(Array.isArray(media.videos) ? media.videos : [])];
            const mediaEntries = entries.map(entry => {
                if (typeof entry === 'string') return { url: entry, videoVariants: [] };
                if (entry?.type === 'video' || entry?.type === 'gif') {
                    const fallbackUrl = entry.url || entry.transcode_url || '';
                    const videoVariants = normalizeVideoVariants(entry.formats || entry.variants, fallbackUrl);
                    const selected = chooseVideoFormat(videoVariants, 'auto');
                    return selected?.url ? { url: selected.url, videoVariants } : null;
                }
                const url = entry?.url || entry?.transcode_url;
                return url ? { url, videoVariants: [] } : null;
            }).filter(Boolean);
            return {
                mediaEntries,
                text: status.text || '',
                screenName: status.author?.screen_name || 'twitter',
                userName: status.author?.name || status.author?.screen_name || 'Twitter',
                postUrl: status.url || `https://x.com/i/status/${tweetId}`,
                isNsfw: Boolean(status.possibly_sensitive)
            };
        }
        if (Array.isArray(data?.mediaURLs)) {
            const screenName = data.user_screen_name || 'twitter';
            return {
                mediaEntries: data.mediaURLs.map(media => {
                    if (typeof media === 'string') return { url: media, videoVariants: [] };
                    const url = media?.url;
                    const videoVariants = normalizeVideoVariants(media?.formats || media?.variants, url);
                    return url ? { url, videoVariants } : null;
                }).filter(Boolean),
                text: data.text || '',
                screenName,
                userName: data.user_name || screenName,
                postUrl: data.tweetURL || `https://x.com/${encodeURIComponent(screenName)}/status/${tweetId}`,
                isNsfw: Boolean(data.possibly_sensitive)
            };
        }
        throw new Error(data?.message || 'Resposta do X sem informacoes de midia.');
    }

    async function getTwitterPostData(tweetId) {
        if (!/^\d+$/.test(String(tweetId || ''))) throw new Error('ID do post X invalido.');
        try {
            let normalized;
            try {
                const response = await gmRequestWithRetry(
                    { method: 'GET', url: `https://api.fxtwitter.com/2/status/${tweetId}` },
                    { timeout: 15000, retries: 1 }
                );
                normalized = normalizeTwitterApiPayload(JSON.parse(response.responseText), tweetId);
            } catch (primaryError) {
                const response = await gmRequestWithRetry(
                    { method: 'GET', url: `https://api.vxtwitter.com/status/${tweetId}` },
                    { timeout: 15000, retries: 1 }
                );
                normalized = normalizeTwitterApiPayload(JSON.parse(response.responseText), tweetId);
            }
            if (normalized.mediaEntries.length === 0) return [];

            const trans = await translateToPt(normalized.text);
            const author = `${normalized.userName} (@${normalized.screenName})`;
            const caption = buildSmartCaption({
                translated: trans.translatedText,
                original: normalized.text,
                postUrl: normalized.postUrl,
                author,
                isTranslated: trans.srcLang !== 'pt'
            });

            const items = normalized.mediaEntries.map(mediaEntry => {
                const info = getCanonicalMediaInfo(mediaEntry.url);
                return info ? { ...info, videoVariants: info.type === 'video' ? mediaEntry.videoVariants : [],
                    selectedVideoQuality: videoQualityConfig.defaultQuality, caption, postUrl: normalized.postUrl, author,
                    isNsfw: normalized.isNsfw, status: 'detected' } : null;
            }).filter(Boolean);
            if (items.length !== normalized.mediaEntries.length) throw new Error('Midia do X nao reconhecida.');
            return items;
        } catch(e) {
            console.warn('[Media Extractor] Falha ao consultar X/Twitter:', e);
            throw new Error('Nao foi possivel confirmar as midias do X/Twitter. Tente novamente.');
        }
    }

    function injectInPageButtons() {
        injectButtonsInNode(document.body || document.documentElement);
    }

    // ==========================================
    // 11. ESTILOS CSS REFINADOS
    // ==========================================
    const CSS = `
        #tg-universal-panel, #tg-universal-panel *,
        #tg-preview-modal, #tg-preview-modal *,
        #tg-modal-overlay, #tg-modal-overlay * {
            box-sizing: border-box !important;
        }

        /* BOT\u00c3O FIXO NA LATERAL DIREITA CENTRAL */
        #tg-universal-trigger {
            position: fixed !important;
            right: 0 !important;
            top: 50% !important;
            transform: translateY(-50%) !important;
            background: linear-gradient(135deg, #0088cc, #005580) !important;
            color: #ffffff !important;
            border: 2px solid rgba(255, 255, 255, 0.35) !important;
            border-right: none !important;
            border-radius: 22px 0 0 22px !important;
            padding: 12px 10px 12px 14px !important;
            font-size: 15px !important;
            font-weight: bold !important;
            cursor: pointer !important;
            z-index: 2147483647 !important;
            box-shadow: -3px 4px 18px rgba(0, 0, 0, 0.5) !important;
            display: flex !important;
            align-items: center !important;
            gap: 6px !important;
            user-select: none !important;
            font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif !important;
            opacity: 1 !important;
            visibility: visible !important;
            pointer-events: auto !important;
            margin: 0 !important;
            outline: none !important;
        }
        #tg-universal-trigger:active { transform: translateY(-50%) scale(0.95) !important; }
        #tg-universal-count {
            font-size: 12px !important; font-weight: bold !important; background: #ffffff !important;
            color: #0088cc !important; padding: 2px 7px !important; border-radius: 12px !important;
            line-height: 1 !important;
        }

        #tg-universal-panel {
            position: fixed !important; top: 0 !important; right: -600px !important; width: 560px !important; height: 100vh !important;
            background: #121214 !important; border-left: 1px solid rgba(255,255,255,0.08) !important;
            z-index: 2147483647 !important; display: flex !important; flex-direction: column !important; color: #e1e1e6 !important;
            transition: right 0.3s cubic-bezier(0.25, 0.8, 0.25, 1) !important; box-shadow: -12px 0 40px rgba(0,0,0,0.7) !important;
            font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif !important;
        }
        #tg-universal-panel.open { right: 0 !important; }
        @media (min-width: 769px) {
            #tg-universal-panel.expanded { width: min(940px, 92vw) !important; right: -1000px !important; }
            #tg-universal-panel.expanded.open { right: 0 !important; }
            #tg-btn-expand { display: inline-flex; }
        }
        @media (max-width: 768px) { #tg-btn-expand { display: none !important; } }

        .tg-panel-header {
            display: flex; justify-content: space-between; align-items: center; padding: 12px 18px;
            background: #18181c; border-bottom: 1px solid rgba(255,255,255,0.06); flex-shrink: 0;
        }
        .tg-panel-header h2 { margin: 0; font-size: 15px; font-weight: 600; display: flex; align-items: center; gap: 8px; }
        .tg-header-badge { font-size: 11px; background: rgba(0, 136, 204, 0.2); color: #0088cc; padding: 2px 6px; border-radius: 4px; }
        .tg-version-label { font-size: 10px; font-weight: 500; color: #777; letter-spacing: 0.02em; }
        .tg-btn-icon { background: transparent; border: none; color: #888; font-size: 16px; cursor: pointer; padding: 6px; border-radius: 6px; transition: all 0.15s; }
        .tg-btn-icon:hover { color: #fff; background: rgba(255,255,255,0.08); }
        .tg-icon { width: 16px; height: 16px; display: inline-block; vertical-align: middle; flex: 0 0 auto; }
        .tg-btn-icon .tg-icon { width: 19px; height: 19px; }

        .tg-main-tabs {
            display: flex; background: #151518; border-bottom: 1px solid rgba(255,255,255,0.08); flex-shrink: 0;
            width: 100%; max-width: 100%; min-width: 0; overflow-x: auto; overflow-y: hidden;
            -webkit-overflow-scrolling: touch; scrollbar-width: none;
        }
        .tg-main-tabs::-webkit-scrollbar { display: none; }
        .tg-main-tab {
            flex: 1 0 max-content; min-width: max-content; padding: 11px 10px; background: transparent; border: none; border-bottom: 2px solid transparent;
            color: #888; font-size: 12px; font-weight: 600; cursor: pointer; display: flex; align-items: center;
            justify-content: center; gap: 6px; transition: all 0.2s;
        }
        .tg-main-tab:hover { color: #ccc; background: rgba(255,255,255,0.02); }
        .tg-main-tab.active { color: #fff; border-bottom-color: #0088cc; background: #1a1a20; }
        .tg-tab-badge { font-size: 10px; padding: 1px 6px; border-radius: 10px; font-weight: 700; }
        .badge-detected { background: #0088cc; color: #fff; }
        .badge-sending { background: #f39c12; color: #fff; }
        .badge-completed { background: #28a745; color: #fff; }
        .badge-failed { background: #dc3545; color: #fff; }
        .badge-saved { background: #6f42c1; color: #fff; }
        .badge-archived { background: #536878; color: #fff; }

        .tg-search-bar { padding: 10px 16px 6px; display: flex; gap: 8px; background: #121214; flex-shrink: 0; }
        .tg-search-bar input {
            flex: 1; padding: 8px 12px; border-radius: 8px; border: 1px solid rgba(255,255,255,0.1);
            background: #1a1a1e; color: #fff; font-size: 13px; outline: none; transition: border-color 0.2s;
        }
        .tg-search-bar input:focus { border-color: #0088cc; }
        .tg-pholder-profile-btn {
            flex: 0 0 auto; min-height: 36px; padding: 0 10px; border: 1px solid rgba(0,136,204,.46); border-radius: 8px;
            background: rgba(0,136,204,.15); color: #8bd3ff; display: inline-flex; align-items: center; justify-content: center;
            gap: 5px; font-size: 11px; font-weight: 700; white-space: nowrap; cursor: pointer;
        }
        .tg-pholder-profile-btn:hover { background: rgba(0,136,204,.28); color: #fff; }

        .tg-toolbar {
            display: flex; justify-content: space-between; align-items: center; padding: 6px 14px;
            background: #121214; border-bottom: 1px solid rgba(255,255,255,0.05); flex-shrink: 0; gap: 8px;
            overflow-x: auto; -webkit-overflow-scrolling: touch;
        }
        .tg-filter-group { display: flex; gap: 6px; overflow-x: auto; flex-shrink: 0; }
        .tg-filter-chip {
            background: #1a1a1e; border: 1px solid rgba(255,255,255,0.08); color: #aaa;
            padding: 6px 11px; border-radius: 8px; font-size: 12px; cursor: pointer;
            white-space: nowrap !important; flex-shrink: 0 !important; min-width: max-content;
            display: inline-flex; align-items: center; gap: 4px; transition: all 0.15s;
        }
        .tg-filter-chip:hover { color: #fff; }
        .tg-filter-chip.active { background: #0088cc; border-color: #0088cc; color: white; font-weight: 600; }
        .tg-filter-chip.nsfw-chip { border-color: rgba(220, 53, 69, 0.4); color: #e57373; }
        .tg-filter-chip.nsfw-chip.active { background: #dc3545; border-color: #dc3545; color: #fff; }
        .tg-filter-toggle { width: 34px; height: 32px; display: inline-flex; align-items: center; justify-content: center; background: #202026; border: 1px solid rgba(255,255,255,0.1); color: #ddd; border-radius: 8px; cursor: pointer; flex: 0 0 auto; }
        .tg-filter-toggle.active { color: #fff; border-color: #0088cc; background: rgba(0,136,204,0.2); }
        .tg-advanced-filters { display: none; grid-template-columns: repeat(3, minmax(0, 1fr)); gap: 8px; padding: 0 14px 10px; background: #121214; border-bottom: 1px solid rgba(255,255,255,0.05); }
        .tg-advanced-filters.open { display: grid; }
        .tg-advanced-filters select, .tg-advanced-filters input { width: 100%; min-width: 0; height: 33px; border: 1px solid rgba(255,255,255,0.12); border-radius: 7px; background: #1a1a1e; color: #ddd; padding: 0 8px; font-size: 11px; }

        .tg-view-toggles { display: flex; gap: 4px; flex-shrink: 0; }
        .tg-view-toggle { background: transparent; border: 1px solid transparent; color: #777; padding: 4px 6px; border-radius: 6px; cursor: pointer; font-size: 12px; }
        .tg-view-toggle.active { background: #202026; border-color: rgba(255,255,255,0.1); color: #fff; }

        /* CONTAINER GRID E LISTA */
        #tg-universal-panel #tg-media-container {
            flex: 1 1 0 !important; min-height: 0 !important; overflow-y: auto !important;
            overflow-x: hidden !important; padding: 12px 14px; display: grid !important;
            grid-template-rows: none !important; grid-auto-rows: max-content !important;
            gap: 12px; align-content: start !important; align-items: start !important;
            width: 100%; box-sizing: border-box !important;
        }
        #tg-universal-panel #tg-media-container > .tg-card,
        #tg-universal-panel #tg-media-container > .tg-feed-card {
            flex: none !important; max-height: none !important; min-height: max-content !important;
            box-sizing: border-box !important;
        }
        #tg-universal-panel #tg-media-container .tg-card { flex-direction: column !important; }
        #tg-universal-panel #tg-media-container .tg-card-media {
            max-height: none; flex-shrink: 0 !important;
        }
        #tg-media-container.view-grid { grid-template-columns: repeat(3, minmax(0, 1fr)) !important; }
        #tg-media-container.view-grid2 { grid-template-columns: repeat(2, minmax(0, 1fr)) !important; gap: 12px; }
        #tg-media-container.view-list { grid-template-columns: minmax(0, 1fr) !important; gap: 10px; }
        #tg-media-container.view-feed { grid-template-columns: minmax(0, 1fr) !important; gap: 20px; }

        /* CART\u00c3O DE M\u00cdDIA */
        .tg-card {
            background: #18181c; border: 1px solid rgba(255,255,255,0.08); border-radius: 10px;
            overflow: hidden; display: flex; flex-direction: column; position: relative;
            width: 100%; min-width: 0; transition: all 0.18s ease;
        }
        .tg-card:hover { border-color: rgba(0, 136, 204, 0.5); transform: translateY(-2px); box-shadow: 0 6px 16px rgba(0,0,0,0.5); }
        .tg-card.selected { border-color: #0088cc; background: #1a1e24; }

        .tg-card-checkbox { position: absolute; top: 6px; left: 6px; z-index: 10; width: 20px; height: 20px; accent-color: #0088cc; cursor: pointer; }

        #tg-universal-panel .tg-card-media {
            width: 100%; aspect-ratio: auto; height: auto; min-height: 0; background: #08080a; position: relative; cursor: pointer;
            display: flex; align-items: center; justify-content: center; overflow: hidden; min-width: 0; flex: 0 0 auto;
        }
        #tg-universal-panel .view-grid2 .tg-card-media { height: auto; min-height: 0; flex-basis: auto; }
        .view-list .tg-card { flex-direction: row; align-items: center; height: 95px; min-height: 95px; }
        .view-list .tg-card-media { width: 96px; height: 72px; min-width: 96px; min-height: 72px; flex: 0 0 96px; }
        .view-list .tg-card-media img, .view-list .tg-card-media video { width: 100%; height: 100%; object-fit: cover; }
        .view-feed .tg-card-media { height: auto; min-height: 0; max-height: none; }

        .tg-card-media img, .tg-card-media video {
            width: 100%; height: auto; max-height: none; object-fit: contain; display: block;
        }
        .tg-text-preview { width: 100%; height: 100%; min-height: 84px; display: flex; flex-direction: column; align-items: center; justify-content: center; gap: 8px; color: #8bd3ff; font-size: 13px; background: linear-gradient(135deg, #151a22, #0b0d11); }
        .tg-text-preview .tg-icon { width: 28px; height: 28px; }
        .view-feed .tg-card-media img, .view-feed .tg-card-media video { object-fit: contain; }

        .tg-play-icon {
            position: absolute; pointer-events: none; width: 32px; height: 32px;
            background: rgba(0,0,0,0.65); border-radius: 50%; display: flex; align-items: center;
            justify-content: center; font-size: 13px; color: #fff; backdrop-filter: blur(4px);
        }
        .tg-play-icon .tg-icon { width: 16px; height: 16px; margin-left: 2px; }

        .tg-video-quality-control {
            position: absolute; left: 7px; right: 7px; bottom: 7px; z-index: 12;
            display: grid; grid-template-columns: auto minmax(0, 1fr); align-items: center; gap: 6px;
            padding: 5px 6px; border: 1px solid rgba(255,255,255,0.18); border-radius: 8px;
            background: rgba(12,12,16,0.88); color: #fff; backdrop-filter: blur(8px);
            box-shadow: 0 3px 12px rgba(0,0,0,0.45);
        }
        .tg-video-quality-control > span { font-size: 10px; font-weight: 700; color: #b9ddf2; }
        .tg-video-quality-select {
            width: 100%; min-width: 0; height: 28px; padding: 0 24px 0 7px;
            border: 1px solid rgba(255,255,255,0.14); border-radius: 6px;
            background: #202027; color: #fff; font-size: 11px; font-weight: 600;
        }
        .view-list .tg-video-quality-control { left: 3px; right: 3px; bottom: 3px; display: block; padding: 2px; }
        .view-list .tg-video-quality-control > span { display: none; }
        .view-list .tg-video-quality-select { height: 23px; padding-left: 4px; font-size: 9px; }
        .tg-video-quality-control.preview {
            left: 50%; right: auto; bottom: 62px; transform: translateX(-50%);
            width: min(460px, calc(100% - 24px)); grid-template-columns: auto minmax(180px, 1fr);
        }

        /* Player próprio da prévia: evita os controles nativos desalinhados do navegador. */
        #tg-preview-render .tg-custom-player {
            position: relative; display: flex; width: 100%; height: 100%; max-width: 100%; max-height: 100%;
            align-items: center; justify-content: center; overflow: hidden; background: #08080a;
        }
        #tg-preview-render .tg-custom-player video {
            width: auto; height: auto; max-width: 100%; max-height: 100%; object-fit: contain; outline: none;
        }
        .tg-player-center-btn {
            position: absolute; z-index: 3; width: 58px; height: 58px; padding: 0; border: 1px solid rgba(255,255,255,.26);
            border-radius: 50%; background: rgba(10,12,16,.76); color: #fff; display: grid; place-items: center;
            backdrop-filter: blur(8px); transition: opacity .16s ease, transform .16s ease; cursor: pointer;
        }
        .tg-player-center-btn .tg-icon { width: 25px; height: 25px; }
        .tg-player-center-btn.hidden { opacity: 0; pointer-events: none; transform: scale(.9); }
        .tg-player-controls {
            position: absolute; z-index: 4; left: 12px; right: 12px; bottom: 12px; min-height: 40px;
            display: grid; grid-template-columns: 36px auto minmax(56px, 1fr) auto 36px 36px; align-items: center; gap: 7px;
            padding: 4px 6px; border: 1px solid rgba(255,255,255,.16); border-radius: 10px;
            background: rgba(12,14,19,.82); color: #fff; backdrop-filter: blur(10px);
            transition: opacity .2s ease, transform .2s ease;
        }
        .tg-custom-player.controls-hidden .tg-player-controls { opacity: 0; pointer-events: none; transform: translateY(8px); }
        #tg-preview-render .tg-custom-player.controls-hidden + .tg-video-quality-control.preview { opacity: 0; pointer-events: none; transform: translate(-50%, 8px); }
        .tg-player-btn { width: 34px; height: 32px; padding: 0; border: 0; border-radius: 7px; background: transparent; color: #fff; display: grid; place-items: center; cursor: pointer; }
        .tg-player-btn:hover { background: rgba(255,255,255,.12); }
        .tg-player-btn .tg-icon { width: 18px; height: 18px; }
        .tg-player-time { white-space: nowrap; font-size: 11px; font-variant-numeric: tabular-nums; color: #e7edf2; }
        .tg-player-progress { width: 100%; min-width: 0; accent-color: #08a8ec; cursor: pointer; }
        .tg-player-speed { width: 64px; min-height: 32px; padding: 0 3px; border: 1px solid rgba(255,255,255,.2); border-radius: 7px; background: #171b23; color: #fff; font-size: 12px; cursor: pointer; }

        .tg-card-info { padding: 8px 10px; display: flex; flex-direction: column; gap: 3px; min-width: 0; width: 100%; overflow: hidden; }
        .tg-card-title {
            font-size: 12px; font-weight: 500; white-space: nowrap; overflow: hidden; text-overflow: ellipsis;
            color: #eee; display: block; width: 100%;
        }
        .tg-card-subtext { font-size: 10px; color: #888; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }
        .tg-card-diagnostic { margin-top: 4px; color: #ff9c9c; font-size: 10px; line-height: 1.3; white-space: normal; display: flex; align-items: flex-start; gap: 4px; }
        .tg-card-diagnostic .tg-icon { width: 12px; height: 12px; margin-top: 1px; }

        /* BARRA DE A\u00c7\u00d5ES DO CART\u00c3O (BOT\u00d5ES GRANDES E T\u00c1TEIS) */
        .tg-card-actions {
            display: flex; border-top: 1px solid rgba(255,255,255,0.06); background: #141416;
            width: 100%; min-width: 0; padding: 4px 6px; gap: 6px;
        }
        .view-list .tg-card-actions {
            width: auto; border: none; margin-right: 10px; gap: 6px; padding: 0;
        }

        .tg-card-btn {
            flex: 1; min-width: 0; height: 34px; border: none; border-radius: 6px;
            font-size: 13px; font-weight: 600; cursor: pointer; display: flex;
            align-items: center; justify-content: center; gap: 5px; background: #25252b; color: #ccc;
            transition: all 0.15s;
        }
        .tg-card-btn .tg-icon { width: 16px; height: 16px; }
        .view-list .tg-card-btn { width: 36px; height: 36px; min-width: 36px; flex: none; font-size: 14px; }

        /* Lista: acoes sempre cabem dentro do cartao, mesmo quando o site hospedeiro altera botoes. */
        #tg-universal-panel #tg-media-container.view-list .tg-card {
            display: grid !important;
            grid-template-columns: 104px minmax(0, 1fr) 124px !important;
            grid-template-rows: minmax(0, 1fr) !important;
            align-items: center !important;
            height: 96px !important;
            min-height: 96px !important;
            overflow: hidden !important;
        }
        #tg-universal-panel #tg-media-container.view-list .tg-card-media {
            grid-column: 1 !important;
            grid-row: 1 !important;
            width: 96px !important;
            height: 72px !important;
            min-width: 96px !important;
            min-height: 72px !important;
            margin-left: 8px !important;
        }
        #tg-universal-panel #tg-media-container.view-list .tg-card-info {
            grid-column: 2 !important;
            grid-row: 1 !important;
            width: auto !important;
            min-width: 0 !important;
            padding: 8px 10px !important;
        }
        #tg-universal-panel #tg-media-container.view-list .tg-card-actions {
            grid-column: 3 !important;
            grid-row: 1 !important;
            display: grid !important;
            grid-template-columns: repeat(3, 38px) !important;
            grid-template-rows: repeat(2, 38px) !important;
            width: 124px !important;
            min-width: 124px !important;
            max-width: 124px !important;
            margin: 0 8px 0 0 !important;
            padding: 0 !important;
            gap: 5px !important;
            border: none !important;
            background: transparent !important;
            overflow: visible !important;
        }
        #tg-universal-panel #tg-media-container.view-list .tg-card-actions .tg-card-btn {
            flex: 0 0 38px !important;
            width: 38px !important;
            min-width: 38px !important;
            max-width: 38px !important;
            height: 38px !important;
            min-height: 38px !important;
            padding: 0 !important;
            font-size: 0 !important;
        }
        #tg-universal-panel #tg-media-container.view-list .tg-card-actions .tg-card-btn .tg-icon {
            width: 18px !important;
            height: 18px !important;
        }

        .tg-card-btn:hover { color: #fff; }
        .tg-card-btn.btn-send { background: #28a745; color: #fff; }
        .tg-card-btn.btn-send:hover { background: #218838; }
        .tg-card-btn.btn-retry { background: #f39c12; color: #fff; }
        .tg-card-btn.btn-dl { background: #0088cc; color: #fff; }
        .tg-card-btn.btn-dl:hover { background: #0077b3; }
        .tg-card-btn.btn-del { background: #442222; color: #ff8888; }
        .tg-card-btn.btn-del:hover { background: #dc3545; color: #fff; }
        .tg-card-btn.btn-copy { background: #32323a; color: #fff; }

        .tg-badge-group { position: absolute; top: 6px; right: 6px; display: flex; gap: 4px; z-index: 5; }
        .tg-badge { background: rgba(0,0,0,0.8); color: #ccc; font-size: 9px; padding: 2px 5px; border-radius: 4px; font-weight: 600; pointer-events: none; display: inline-flex; align-items: center; gap: 3px; }
        .tg-badge .tg-icon { width: 10px; height: 10px; }
        .tg-badge.nsfw { background: rgba(220, 53, 69, 0.9); color: #fff; }
        .tg-badge.person { background: rgba(52, 152, 219, 0.9); color: #fff; }
        .tg-badge.success { background: rgba(40, 167, 69, 0.9); color: #fff; }
        .tg-badge.failed { background: rgba(220, 53, 69, 0.9); color: #fff; }
        .tg-badge.sending { background: rgba(243, 156, 18, 0.9); color: #fff; }

        #tg-universal-panel .tg-feed-card { display: block !important; width: 100% !important; height: auto !important; min-height: 0 !important; background: #18181c !important; border: 1px solid rgba(255,255,255,0.08) !important; border-radius: 12px !important; overflow: hidden !important; position: relative !important; min-width: 0 !important; }
        #tg-universal-panel .tg-feed-card.selected { border-color: #0088cc !important; box-shadow: 0 0 0 1px rgba(0,136,204,0.25) !important; }
        #tg-universal-panel .tg-feed-media { display: block !important; position: relative !important; width: 100% !important; height: auto !important; min-height: 0 !important; aspect-ratio: auto !important; overflow: hidden !important; background: #08080a !important; cursor: pointer !important; }
        #tg-universal-panel .tg-feed-media img, #tg-universal-panel .tg-feed-media video { width: 100% !important; height: auto !important; max-height: none !important; object-fit: contain !important; display: block !important; }
        #tg-universal-panel .tg-feed-count { position: absolute !important; right: 9px !important; top: 9px !important; display: inline-flex !important; align-items: center !important; gap: 4px !important; padding: 4px 7px !important; border-radius: 999px !important; background: rgba(0,0,0,0.75) !important; color: #fff !important; font-size: 11px !important; font-weight: 700 !important; }
        #tg-universal-panel .tg-feed-checkbox { position: absolute !important; left: 9px !important; top: 9px !important; z-index: 3 !important; width: 23px !important; height: 23px !important; accent-color: #0088cc !important; }
        #tg-universal-panel .tg-feed-info { display: block !important; min-height: 66px !important; padding: 10px 12px !important; }
        #tg-universal-panel .tg-feed-meta { display: flex !important; align-items: center !important; gap: 6px !important; color: #8ecdf2 !important; font-size: 11px !important; overflow: hidden !important; }
        #tg-universal-panel .tg-feed-title { margin: 5px 0 0 !important; font-size: 13px !important; line-height: 1.35 !important; color: #eee !important; display: -webkit-box !important; -webkit-line-clamp: 2 !important; -webkit-box-orient: vertical !important; overflow: hidden !important; }
        #tg-universal-panel .tg-feed-subtitle { display: block !important; margin-top: 5px !important; color: #888 !important; font-size: 11px !important; white-space: nowrap !important; overflow: hidden !important; text-overflow: ellipsis !important; }
        #tg-universal-panel .tg-feed-thumbs { display: flex !important; min-height: 45px !important; gap: 4px !important; padding: 0 12px 10px !important; overflow: hidden !important; }
        #tg-universal-panel .tg-feed-thumb { display: block !important; width: 46px !important; height: 35px !important; min-width: 46px !important; border: 1px solid rgba(255,255,255,0.1) !important; border-radius: 5px !important; object-fit: cover !important; background: #0b0b0d !important; }
        #tg-universal-panel .tg-feed-actions { display: flex !important; min-height: 52px !important; gap: 7px !important; padding: 8px 12px !important; border-top: 1px solid rgba(255,255,255,0.06) !important; background: #141416 !important; }
        #tg-universal-panel .tg-feed-action { min-height: 36px !important; flex: 1 1 0 !important; display: inline-flex !important; align-items: center !important; justify-content: center !important; gap: 6px !important; border: none !important; border-radius: 7px !important; background: #28282e !important; color: #ddd !important; font-size: 11px !important; font-weight: 600 !important; cursor: pointer !important; }
        #tg-universal-panel .tg-feed-action.send { background: #218838 !important; color: #fff !important; }
        #tg-universal-panel .tg-feed-action.delete { background: #442222 !important; color: #ff9a9a !important; }
        #tg-universal-panel .tg-feed-action.delete:hover { background: #b42323 !important; color: #fff !important; }
        #tg-universal-panel .tg-feed-action.saved { background: #17425a !important; color: #aee6ff !important; }
        #tg-universal-panel .tg-local-card { display: flex !important; flex-direction: column !important; min-width: 0 !important; overflow: hidden !important; background: #18181c !important; border: 1px solid rgba(255,255,255,.1) !important; border-radius: 12px !important; }
        #tg-universal-panel .tg-local-media { display: block !important; width: 100% !important; height: auto !important; max-height: 360px !important; object-fit: contain !important; background: #08080a !important; cursor: pointer !important; }
        #tg-universal-panel .tg-local-info { padding: 9px 11px !important; color: #bbb !important; font-size: 11px !important; line-height: 1.35 !important; }
        #tg-universal-panel .tg-local-actions { display: grid !important; grid-template-columns: repeat(4, minmax(0, 1fr)) !important; gap: 6px !important; padding: 8px !important; border-top: 1px solid rgba(255,255,255,.06) !important; }
        #tg-universal-panel .tg-local-actions button { min-height: 38px !important; border: 0 !important; border-radius: 7px !important; background: #292930 !important; color: #eee !important; font-size: 11px !important; font-weight: 700 !important; cursor: pointer !important; }
        #tg-universal-panel .tg-local-actions button.danger { background: #742323 !important; color: #fff !important; }
        #tg-universal-panel .tg-local-empty { grid-column: 1 / -1 !important; padding: 44px 14px !important; text-align: center !important; color: #888 !important; }

        .tg-footer-bar { padding: 10px 14px; background: #18181c; border-top: 1px solid rgba(255,255,255,0.06); display: grid; grid-template-columns: repeat(3, minmax(0, 1fr)); gap: 8px; flex-shrink: 0; }
        .tg-action-btn { min-width: 0; height: 38px; border: none; border-radius: 8px; font-weight: 600; font-size: 12px; cursor: pointer; transition: opacity 0.2s; white-space: nowrap; display: flex; align-items: center; justify-content: center; gap: 5px; }
        .tg-action-btn .tg-icon { width: 15px; height: 15px; }
        .tg-action-btn:hover { opacity: 0.9; }
        .btn-select { background: #26262b; color: #ddd; }
        .btn-delete { background: #992222; color: #fff; }
        .btn-send-batch { background: #28a745; color: #fff; }
        .btn-rescan { background: #0088cc; color: #fff; }
        .btn-queue { background: #493d15; color: #ffe08a; }
        .btn-export { background: #30303a; color: #d5d5dc; }
        .tg-selection-summary { grid-column: 1 / -1; color: #9fdafa; font-size: 11px; font-weight: 600; text-align: center; }

        .tg-express-btn {
            background: rgba(0, 136, 204, 0.2); color: #0088cc; border: 1px solid rgba(0, 136, 204, 0.4);
            border-radius: 16px; padding: 5px 12px; font-size: 12px; font-weight: 600; cursor: pointer;
            margin-left: auto; transition: all 0.2s; z-index: 999; pointer-events: auto; position: relative;
            display: inline-flex; align-items: center; justify-content: center; gap: 5px;
        }
        .tg-express-btn .tg-icon { width: 14px; height: 14px; }
        .tg-express-btn:hover { background: #0088cc; color: #fff; transform: scale(1.05); }
        .tg-express-btn.already-sent { background: #218838; color: #fff; border-color: rgba(120,255,155,.65); }
        .tg-express-btn.already-sent:hover { background: #1b7330; }
        .tg-express-btn.reddit-btn {
            margin: 4px 8px; background: #0088cc; color: #fff; border: none; padding: 6px 12px;
            box-shadow: 0 2px 8px rgba(0,0,0,0.3);
        }

        #tg-toast-universal {
            position: fixed; bottom: 30px; left: 50%; transform: translateX(-50%) translateY(20px);
            background: #202026; color: #fff; padding: 10px 22px; border-radius: 8px; border: 1px solid rgba(255,255,255,0.1);
            font-size: 13px; z-index: 2147483647; opacity: 0; visibility: hidden; transition: all 0.2s; box-shadow: 0 6px 20px rgba(0,0,0,0.6);
        }
        #tg-toast-universal.show { opacity: 1; visibility: visible; transform: translateX(-50%) translateY(0); }

        /* LIGHTBOX PRO COM NAVEGA\u00c7\u00c3O DE UMA M\u00c3O NO RODAP\u00c9 */
        #tg-preview-modal {
            position: fixed; inset: 0; background: rgba(8, 8, 10, 0.96); z-index: 2147483647;
            display: none; justify-content: center; align-items: center; backdrop-filter: blur(12px);
        }
        #tg-preview-modal.open { display: flex; }

        .tg-preview-window {
            display: flex; flex-direction: column; width: 92vw; max-width: 1200px; height: 92vh;
            background: #141418; border: 1px solid rgba(255,255,255,0.1); border-radius: 12px; overflow: hidden;
            box-shadow: 0 16px 50px rgba(0,0,0,0.85); position: relative;
        }

        .tg-preview-header {
            display: flex; justify-content: space-between; align-items: center; padding: 10px 16px;
            background: #1a1a20; border-bottom: 1px solid rgba(255,255,255,0.06); flex-shrink: 0;
        }
        .tg-preview-counter { font-size: 13px; color: #aaa; font-weight: 500; }
        .tg-preview-close-btn { background: none; border: none; color: #ccc; font-size: 22px; cursor: pointer; padding: 4px 8px; border-radius: 6px; }
        .tg-preview-close-btn:hover { color: #fff; background: rgba(255,255,255,0.1); }

        .tg-preview-body {
            flex: 1; display: flex; align-items: center; justify-content: center; background: #0a0a0c;
            position: relative; overflow: hidden;
        }
        .tg-preview-body img, .tg-preview-body video { max-width: 100%; max-height: 100%; object-fit: contain; }

        /* BARRA DE NAVEGA\u00c7\u00c3O DE 1 M\u00c3O NO RODAP\u00c9 */
        .tg-preview-bottom-nav {
            display: flex; justify-content: space-between; align-items: center; padding: 8px 16px;
            background: #19191e; border-top: 1px solid rgba(255,255,255,0.06); flex-shrink: 0;
        }
        .tg-preview-nav-btn {
            background: #25252b; border: 1px solid rgba(255,255,255,0.1); color: #fff;
            padding: 8px 16px; border-radius: 8px; font-size: 13px; font-weight: 600; cursor: pointer;
            display: flex; align-items: center; gap: 6px;
        }
        .tg-preview-nav-btn:hover { background: #0088cc; border-color: #0088cc; }
        .tg-preview-pos { font-size: 12px; color: #aaa; font-weight: 600; }

        .tg-preview-footer {
            padding: 10px 16px; background: #141416; border-top: 1px solid rgba(255,255,255,0.06);
            display: flex; gap: 12px; align-items: center; justify-content: space-between; flex-shrink: 0;
        }
        .tg-preview-caption-box { flex: 1; max-height: 65px; overflow-y: auto; font-size: 12px; color: #ccc; line-height: 1.4; }
        .tg-preview-caption-box a { color: #0088cc; text-decoration: none; }
        .tg-preview-caption-box a:hover { text-decoration: underline; }
        .tg-preview-actions { display: flex; gap: 8px; flex-shrink: 0; }
        .tg-preview-act-btn {
            background: #24242c; border: 1px solid rgba(255,255,255,0.08); color: #fff;
            padding: 8px 14px; border-radius: 8px; font-size: 12px; font-weight: 600; cursor: pointer;
            display: flex; align-items: center; gap: 6px; transition: all 0.15s;
        }
        .tg-preview-act-btn:hover { background: #0088cc; border-color: #0088cc; }
        .tg-preview-act-btn.send { background: #218838; border-color: #218838; }
        .tg-preview-act-btn.delete { background: #a52424; border-color: #a52424; }
        .tg-preview-act-btn.delete:hover { background: #c53030; border-color: #c53030; }

        #tg-share-overlay { position: fixed; inset: 0; z-index: 2147483647; display: none; align-items: center; justify-content: center; padding: 16px; background: rgba(0,0,0,.78); }
        #tg-share-overlay.open { display: flex; }
        .tg-share-box { width: min(92vw, 420px); background: #18181c; color: #fff; border: 1px solid rgba(255,255,255,.14); border-radius: 14px; padding: 20px; box-shadow: 0 18px 60px rgba(0,0,0,.7); }
        .tg-share-box h3 { margin: 0 0 8px; font-size: 17px; }
        .tg-share-box p { margin: 0 0 16px; color: #bbb; font-size: 13px; line-height: 1.45; }
        .tg-share-box-actions { display: grid; grid-template-columns: 1fr 1fr; gap: 8px; }
        .tg-share-box-actions button { min-height: 44px; border: 0; border-radius: 8px; padding: 8px 10px; color: #fff; font-weight: 700; cursor: pointer; }
        .tg-share-confirm { background: #218838; }
        .tg-share-cancel { background: #303038; }

        /* Modal Config */
        #tg-modal-overlay {
            position: fixed; inset: 0; background: rgba(0,0,0,0.75); z-index: 2147483647;
            display: none; justify-content: center; align-items: center; padding: 14px;
        }
        #tg-modal-overlay.open { display: flex; }
        .tg-modal-box {
            background: #18181c; border: 1px solid rgba(255,255,255,0.1); border-radius: 10px;
            padding: 20px; width: 100%; max-width: 440px; display: flex; flex-direction: column; gap: 12px;
            max-height: 90vh; overflow-y: auto;
        }
        .tg-modal-box h3 { margin: 0; font-size: 16px; color: #fff; }
        .tg-modal-box input[type="text"], .tg-modal-box input[type="password"], .tg-modal-box textarea, .tg-modal-box select { padding: 9px 12px; border-radius: 6px; border: 1px solid rgba(255,255,255,0.15); background: #101012; color: #fff; font-size: 13px; width: 100%; }
        .tg-modal-box textarea { min-height: 96px; resize: vertical; font-family: ui-monospace, SFMono-Regular, Consolas, monospace; line-height: 1.4; }
        .tg-json-import-row { display: grid; grid-template-columns: 1fr auto; gap: 8px; align-items: stretch; }
        .tg-json-import-row button { border: 0; border-radius: 7px; padding: 0 14px; background: #0088cc; color: #fff; font-weight: 700; cursor: pointer; }
        @media (max-width: 480px) { .tg-json-import-row { grid-template-columns: 1fr; } .tg-json-import-row button { min-height: 42px; } }

        .tg-nsfw-group {
            background: #131316; border: 1px solid rgba(255,255,255,0.06); border-radius: 8px; padding: 12px;
            display: flex; flex-direction: column; gap: 8px;
        }
        .tg-nsfw-group h4 { margin: 0 0 4px 0; font-size: 13px; color: #e57373; display: flex; align-items: center; gap: 6px; }
        .tg-checkbox-label { font-size: 12px; color: #ccc; display: flex; align-items: center; gap: 8px; cursor: pointer; }
        .tg-checkbox-label input { width: 16px; height: 16px; accent-color: #0088cc; }

        .tg-modal-buttons { display: flex; gap: 8px; justify-content: flex-end; margin-top: 6px; }
        .tg-modal-buttons button { padding: 8px 14px; border-radius: 6px; border: none; font-size: 12px; font-weight: 600; cursor: pointer; }

        /* ADAPTA\u00c7\u00d5ES PARA CELULAR */
        @media (max-width: 768px) {
            #tg-universal-panel {
                width: 100% !important; max-width: 100% !important; right: -100% !important;
                height: 100dvh !important; max-height: 100dvh !important;
                padding-bottom: env(safe-area-inset-bottom) !important;
            }
            #tg-universal-panel .tg-panel-header { padding: 10px 14px !important; }
            #tg-universal-panel .tg-main-tabs { scroll-snap-type: x proximity; }
            #tg-universal-panel .tg-main-tab { flex: 0 0 auto !important; min-height: 46px !important; min-width: max-content !important; padding: 11px 12px !important; font-size: 11px !important; gap: 4px !important; scroll-snap-align: start; }
            #tg-universal-panel .tg-search-bar { padding: 8px 12px 4px !important; }
            #tg-universal-panel .tg-pholder-profile-btn { width: 38px; min-width: 38px; padding: 0 !important; font-size: 0; }
            #tg-universal-panel .tg-pholder-profile-btn .tg-icon { width: 18px; height: 18px; }
            #tg-universal-panel .tg-toolbar { padding: 6px 12px 8px !important; }
            #tg-universal-panel #tg-media-container { padding: 10px 12px 14px !important; gap: 10px !important; }
            #tg-universal-panel #tg-media-container.view-grid {
                grid-template-columns: repeat(2, minmax(0, 1fr)) !important;
            }
            #tg-universal-panel #tg-media-container.view-grid2,
            #tg-universal-panel #tg-media-container.view-feed {
                grid-template-columns: minmax(0, 1fr) !important;
            }
            #tg-universal-panel #tg-media-container.view-grid .tg-card,
            #tg-universal-panel #tg-media-container.view-grid2 .tg-card {
                display: flex !important; height: auto !important; min-height: 0 !important;
            }
            #tg-universal-panel #tg-media-container.view-grid .tg-card-media {
                height: auto !important; min-height: 0 !important; max-height: none !important;
                aspect-ratio: auto !important; flex: 0 0 auto !important;
            }
            #tg-universal-panel #tg-media-container.view-grid2 .tg-card-media {
                height: auto !important; min-height: 0 !important; max-height: none !important;
                aspect-ratio: auto !important; flex: 0 0 auto !important;
            }
            #tg-universal-panel #tg-media-container.view-grid .tg-card-media img,
            #tg-universal-panel #tg-media-container.view-grid .tg-card-media video,
            #tg-universal-panel #tg-media-container.view-grid2 .tg-card-media img,
            #tg-universal-panel #tg-media-container.view-grid2 .tg-card-media video {
                width: 100% !important; height: auto !important; max-height: none !important; object-fit: contain !important;
            }
            #tg-universal-panel #tg-media-container.view-grid .tg-card-info,
            #tg-universal-panel #tg-media-container.view-grid2 .tg-card-info {
                display: flex !important; min-height: 45px !important; flex: 0 0 auto !important;
            }
            #tg-universal-panel #tg-media-container.view-grid .tg-card-actions,
            #tg-universal-panel #tg-media-container.view-grid2 .tg-card-actions {
                display: flex !important; min-height: 54px !important; flex: 0 0 auto !important;
            }
            #tg-universal-panel .view-list .tg-card-media {
                width: 96px !important; height: 72px !important; min-width: 96px !important; min-height: 72px !important; flex-basis: 96px !important;
            }
            #tg-universal-panel #tg-media-container.view-feed .tg-feed-media {
                height: auto !important; min-height: 0 !important; max-height: none !important;
                aspect-ratio: auto !important;
            }
            #tg-universal-panel #tg-media-container.view-feed .tg-feed-info,
            #tg-universal-panel #tg-media-container.view-feed .tg-feed-actions {
                display: block !important;
            }
            #tg-universal-panel #tg-media-container.view-feed .tg-feed-actions {
                display: grid !important;
                grid-template-columns: repeat(2, minmax(0, 1fr)) !important;
            }
            #tg-universal-panel #tg-media-container.view-feed .tg-feed-action {
                min-width: 0 !important;
            }
            #tg-universal-panel #tg-media-container.view-feed .tg-feed-action.send {
                grid-column: 1 / -1 !important;
            }
            #tg-universal-panel .tg-card-checkbox { width: 26px !important; height: 26px !important; }
            #tg-universal-panel .tg-card-actions { padding: 6px 8px !important; }
            #tg-universal-panel .tg-card-btn { min-height: 42px !important; height: 42px !important; font-size: 14px !important; }
            #tg-universal-panel .tg-footer-bar {
                display: grid !important; grid-template-columns: repeat(2, minmax(0, 1fr)) !important;
                gap: 8px !important; padding: 10px 12px max(10px, env(safe-area-inset-bottom)) !important;
                position: relative !important; z-index: 20 !important;
            }
            #tg-universal-panel .tg-action-btn { min-height: 44px !important; height: 44px !important; font-size: 12px !important; }
            #tg-universal-panel .tg-advanced-filters { grid-template-columns: repeat(2, minmax(0, 1fr)) !important; padding: 0 12px 10px !important; }
            #tg-universal-panel .tg-feed-action { min-height: 42px !important; }
            .tg-player-controls { left: 8px; right: 8px; bottom: 8px; grid-template-columns: 34px minmax(0, 1fr) auto 34px 34px; gap: 4px; }
            .tg-player-progress { grid-column: 1 / -1; grid-row: 2; }
            .tg-player-time { font-size: 10px; }
            .tg-video-quality-control.preview { bottom: 56px; }
            .tg-preview-window {
                width: 100vw !important; height: 100dvh !important; max-height: 100dvh !important;
                border-radius: 0 !important; border: none !important;
            }
            .tg-preview-header { padding: 8px 12px !important; }
            .tg-preview-body { min-height: 0 !important; }
            .tg-preview-bottom-nav { padding: 10px 12px !important; }
            .tg-preview-footer { flex-direction: column !important; gap: 8px !important; }
            .tg-preview-footer { padding: 8px 12px max(10px, env(safe-area-inset-bottom)) !important; }
            .tg-preview-caption-box { width: 100% !important; max-height: 48px !important; }
            .tg-preview-actions { width: 100% !important; display: grid !important; grid-template-columns: repeat(2, minmax(0, 1fr)) !important; gap: 8px !important; }
            .tg-preview-act-btn { flex: 1 !important; min-height: 44px !important; justify-content: center !important; }
        }
    `;

    // ==========================================
    // 12. CONSTRU\u00c7\u00c3O DA INTERFACE
    // ==========================================
    function ensureTriggerInDOM() {
        let trigger = document.getElementById('tg-universal-trigger');
        if (!trigger) {
            trigger = document.createElement('button');
            trigger.id = 'tg-universal-trigger';
            trigger.innerHTML = `${icon('inbox')}<span id="tg-universal-count">0</span>`;
            trigger.onclick = (e) => {
                e.preventDefault();
                e.stopPropagation();
                togglePanel();
            };
            (document.body || document.documentElement).appendChild(trigger);
        }
        updateTabBadges();
    }

    function togglePanel() {
        const panel = document.getElementById('tg-universal-panel');
        if (panel) {
            const isOpen = panel.classList.toggle('open');
            if (isOpen) {
                scanPageDeeply();
                renderPanel();
            }
        }
    }

    function updateTabBadges() {
        const all = Array.from(mediaMap.values());
        const detectedCount = all.filter(i => !i.status || i.status === 'detected').length;
        const archivedCount = all.filter(i => i.status === 'archived').length;
        const sendingCount = all.filter(i => i.status === 'sending').length;
        const completedCount = all.filter(i => i.status === 'success').length;
        const failedCount = all.filter(i => i.status === 'failed').length;

        const bDetected = document.getElementById('tg-badge-detected');
        const bSending = document.getElementById('tg-badge-sending');
        const bCompleted = document.getElementById('tg-badge-completed');
        const bFailed = document.getElementById('tg-badge-failed');
        const bArchived = document.getElementById('tg-badge-archived');
        const bSaved = document.getElementById('tg-badge-saved');
        const triggerCount = document.getElementById('tg-universal-count');

        if (bDetected) bDetected.textContent = detectedCount;
        if (bSending) bSending.textContent = sendingCount;
        if (bCompleted) bCompleted.textContent = completedCount;
        if (bFailed) bFailed.textContent = failedCount;
        if (bArchived) bArchived.textContent = archivedCount;
        if (bSaved) bSaved.textContent = localMediaCount;
        if (triggerCount) triggerCount.textContent = detectedCount;
    }

    function getItemSite(item) {
        const host = parseHttpUrl(item?.postUrl || item?.url)?.hostname.toLowerCase() || '';
        if (host.includes('reddit.com') || String(item?.source || '').toLowerCase().includes('reddit')) return 'reddit';
        if (host.includes('x.com') || host.includes('twitter.com') || String(item?.source || '').toLowerCase().includes('twitter')) return 'x';
        if (host.includes('instagram.com') || String(item?.source || '').toLowerCase().includes('instagram')) return 'instagram';
        if (host.includes('redgifs.com') || String(item?.source || '').toLowerCase().includes('redgifs')) return 'redgifs';
        if (host.includes('pholder.com') || String(item?.source || '').toLowerCase().includes('pholder')) return 'pholder';
        return 'other';
    }

    function isInDateRange(timestamp, range) {
        if (!range || range === 'all') return true;
        const age = Date.now() - Number(timestamp || 0);
        const days = range === 'today' ? 1 : (range === 'week' ? 7 : 30);
        return age >= 0 && age <= days * 24 * 60 * 60 * 1000;
    }

    function getPostGroupCounts(items) {
        const counts = new Map();
        items.forEach(item => {
            const key = getPostGroupKey(item);
            counts.set(key, (counts.get(key) || 0) + 1);
        });
        return counts;
    }

    function getDisplayList() {
        let items = Array.from(mediaMap.values());

        // 1. Filtro da Aba Principal
        if (currentStatusTab === 'detected') {
            items = items.filter(i => !i.status || i.status === 'detected');
        } else if (currentStatusTab === 'archived') {
            items = items.filter(i => i.status === 'archived');
        } else if (currentStatusTab === 'sending') {
            items = items.filter(i => i.status === 'sending');
        } else if (currentStatusTab === 'completed') {
            items = items.filter(i => i.status === 'success');
        } else if (currentStatusTab === 'failed') {
            items = items.filter(i => i.status === 'failed');
        }

        // 2. Filtro NSFW Autom\u00e1tico
        if (nsfwConfig.autoDiscard && currentStatusTab === 'detected') {
            items = items.filter(i => !i.isNsfw);
        }

        // 3. Sub-Filtros das Abas
        if (activeFilter === 'sfw') items = items.filter(i => !i.isNsfw);
        if (activeFilter === 'nsfw') items = items.filter(i => i.isNsfw);
        if (activeFilter === 'person') items = items.filter(i => i.hasPerson);
        if (activeFilter === 'video') items = items.filter(i => i.type === 'video');
        if (activeFilter === 'photo') items = items.filter(i => i.type === 'photo');
        if (activeFilter === 'selected') items = items.filter(i => i.selected);
        if (activeFilter === 'failed') items = items.filter(i => i.status === 'failed');
        if (activeFilter === 'textOnly') items = items.filter(i => i.textOnly);

        const groupCounts = getPostGroupCounts(items);
        if (advancedFilters.site !== 'all') items = items.filter(i => getItemSite(i) === advancedFilters.site);
        if (advancedFilters.mediaType !== 'all') items = items.filter(i => i.type === advancedFilters.mediaType);
        if (advancedFilters.status !== 'all') items = items.filter(i => i.status === advancedFilters.status);
        if (advancedFilters.author) items = items.filter(i => String(i.author || '').toLowerCase().includes(advancedFilters.author));
        if (advancedFilters.subreddit) items = items.filter(i => String(i.subreddit || '').toLowerCase().includes(advancedFilters.subreddit));
        if (advancedFilters.dateRange !== 'all') items = items.filter(i => isInDateRange(i.timestamp, advancedFilters.dateRange));
        if (advancedFilters.groupSize === 'single') items = items.filter(i => groupCounts.get(getPostGroupKey(i)) === 1);
        if (advancedFilters.groupSize === 'album') items = items.filter(i => groupCounts.get(getPostGroupKey(i)) > 1);

        // 4. Busca
        if (searchQuery) {
            items = items.filter(i => (i.caption && i.caption.toLowerCase().includes(searchQuery)) ||
                                      (i.url && i.url.toLowerCase().includes(searchQuery)) ||
                                      (i.source && i.source.toLowerCase().includes(searchQuery)) ||
                                      (i.originalText && i.originalText.toLowerCase().includes(searchQuery)) ||
                                      (i.author && i.author.toLowerCase().includes(searchQuery)) ||
                                      (i.subreddit && i.subreddit.toLowerCase().includes(searchQuery)) ||
                                      (i.statusMessage && i.statusMessage.toLowerCase().includes(searchQuery)) ||
                                      getItemSite(i).includes(searchQuery));
        }
        items.sort((a, b) => {
            if (mediaSort === 'sizeAsc') return Number(a.size || 0) - Number(b.size || 0);
            if (mediaSort === 'sizeDesc') return Number(b.size || 0) - Number(a.size || 0);
            if (mediaSort === 'oldest') return Number(a.timestamp || 0) - Number(b.timestamp || 0);
            return Number(b.timestamp || 0) - Number(a.timestamp || 0);
        });
        return items;
    }

    function parseTelegramConfigJson(rawJson) {
        let parsed;
        try {
            parsed = JSON.parse(String(rawJson || '').trim());
        } catch (_) {
            throw new Error('JSON invalido. Confira aspas, virgulas e chaves.');
        }
        if (!parsed || Array.isArray(parsed) || typeof parsed !== 'object') {
            throw new Error('O JSON precisa conter token e chatId.');
        }
        const token = typeof parsed.token === 'string' ? parsed.token.trim() : '';
        const chatIdValue = parsed.chatId ?? parsed.chat_id;
        const chatId = typeof chatIdValue === 'string' || typeof chatIdValue === 'number'
            ? String(chatIdValue).trim() : '';
        if (!token || !chatId) throw new Error('O JSON precisa conter token e chatId.');
        if (/\s/.test(token)) throw new Error('O token nao pode conter espacos.');
        if (!/^-?\d+$/.test(chatId) && !/^@[A-Za-z][A-Za-z0-9_]{3,}$/.test(chatId)) {
            throw new Error('Chat ID invalido. Use um numero ou @canal.');
        }
        return { token, chatId };
    }

    function getPholderProfileUser(value) {
        let user = String(value || '').trim();
        if (!user) throw new Error('Digite um usuário do Pholder.');
        user = user.replace(/^https?:\/\/(?:www\.)?pholder\.com\//i, '');
        user = user.replace(/^\/?u\//i, '').replace(/^@/, '').split(/[/?#]/)[0].trim();
        if (!/^[a-z0-9_-]{1,80}$/i.test(user)) {
            throw new Error('Usuário inválido. Use apenas o nome do perfil.');
        }
        return user;
    }

    function getOpenRedditProfileUser() {
        if (!/(^|\.)reddit\.com$/i.test(window.location.hostname || '')) return '';
        const match = window.location.pathname.match(/^\/(?:user|u)\/([^/?#]+)/i);
        if (!match?.[1]) return '';
        try {
            return getPholderProfileUser(decodeURIComponent(match[1]));
        } catch (_) {
            return '';
        }
    }

    function openPholderProfileSearch() {
        try {
            // Em um perfil Reddit, usa automaticamente o mesmo nome no Pholder.
            const redditUser = getOpenRedditProfileUser();
            if (redditUser) {
                window.location.assign(`https://pholder.com/u/${encodeURIComponent(redditUser)}`);
                return;
            }
            const value = window.prompt('Usuário do Pholder\nExemplo: nome_do_usuario ou pholder.com/u/nome_do_usuario', '');
            if (value === null) return;
            const user = getPholderProfileUser(value);
            window.location.assign(`https://pholder.com/u/${encodeURIComponent(user)}`);
        } catch (error) {
            showToast(error?.message || 'Não foi possível abrir o perfil do Pholder.');
        }
    }

    function bindUIEvents(panel, modal, previewModal) {
        panel.querySelector('#tg-btn-close')?.addEventListener('click', () => panel.classList.remove('open'));
        panel.querySelector('#tg-btn-expand')?.addEventListener('click', () => {
            isPanelExpanded = !isPanelExpanded;
            panel.classList.toggle('expanded', isPanelExpanded);
            GM_setValue('tg_panel_expanded', isPanelExpanded);
        });

        panel.querySelectorAll('.tg-main-tab').forEach(tabBtn => {
            tabBtn.onclick = (e) => {
                panel.querySelectorAll('.tg-main-tab').forEach(t => t.classList.remove('active'));
                const btn = e.currentTarget;
                btn.classList.add('active');
                currentStatusTab = btn.dataset.tab;
                btn.scrollIntoView({ behavior: 'smooth', block: 'nearest', inline: 'center' });
                updateFooterBar();
                renderPanel();
            };
        });

        const searchInput = panel.querySelector('#tg-search-input');
        if (searchInput) {
            searchInput.oninput = (e) => {
                searchQuery = e.target.value.toLowerCase().trim();
                renderPanel();
            };
        }
        panel.querySelector('#tg-btn-pholder-profile')?.addEventListener('click', openPholderProfileSearch);

        panel.querySelectorAll('#tg-filter-tabs .tg-filter-chip').forEach(chip => {
            chip.onclick = (e) => {
                panel.querySelectorAll('#tg-filter-tabs .tg-filter-chip').forEach(c => c.classList.remove('active'));
                e.currentTarget.classList.add('active');
                activeFilter = e.currentTarget.dataset.filter;
                renderPanel();
            };
        });

        panel.querySelectorAll('.tg-view-toggle').forEach(btn => {
            btn.onclick = (e) => {
                panel.querySelectorAll('.tg-view-toggle').forEach(b => b.classList.remove('active'));
                e.currentTarget.classList.add('active');
                viewMode = e.currentTarget.dataset.view;
                GM_setValue('tg_view_mode', viewMode);
                renderPanel(true);
            };
        });

        const advancedToggle = panel.querySelector('#tg-btn-advanced-filters');
        const advancedPanel = panel.querySelector('#tg-advanced-filters');
        if (advancedToggle && advancedPanel) {
            advancedToggle.onclick = () => {
                advancedFiltersOpen = !advancedFiltersOpen;
                advancedPanel.classList.toggle('open', advancedFiltersOpen);
                advancedToggle.classList.toggle('active', advancedFiltersOpen);
            };
        }
        const bindAdvancedFilter = (id, key, eventName = 'change') => {
            const element = panel.querySelector(id);
            if (!element) return;
            element.addEventListener(eventName, event => {
                advancedFilters[key] = String(event.target.value || '').toLowerCase().trim();
                renderPanel();
            });
        };
        bindAdvancedFilter('#tg-filter-site', 'site');
        bindAdvancedFilter('#tg-filter-media-type', 'mediaType');
        bindAdvancedFilter('#tg-filter-status', 'status');
        bindAdvancedFilter('#tg-filter-date', 'dateRange');
        bindAdvancedFilter('#tg-filter-group-size', 'groupSize');
        const sortSelect = panel.querySelector('#tg-media-sort');
        if (sortSelect) {
            sortSelect.value = mediaSort;
            sortSelect.onchange = event => {
                mediaSort = event.target.value || 'newest';
                renderPanel(true);
            };
        }
        bindAdvancedFilter('#tg-filter-author', 'author', 'input');
        bindAdvancedFilter('#tg-filter-subreddit', 'subreddit', 'input');
        panel.querySelector('#tg-btn-clear-advanced-filters')?.addEventListener('click', () => {
            advancedFilters = { site: 'all', mediaType: 'all', status: 'all', author: '', subreddit: '', dateRange: 'all', groupSize: 'all' };
            mediaSort = 'newest';
            panel.querySelectorAll('#tg-advanced-filters select, #tg-advanced-filters input').forEach(element => { element.value = 'all'; });
            const authorInput = panel.querySelector('#tg-filter-author');
            const subredditInput = panel.querySelector('#tg-filter-subreddit');
            if (authorInput) authorInput.value = '';
            if (subredditInput) subredditInput.value = '';
            if (sortSelect) sortSelect.value = 'newest';
            renderPanel();
        });

        panel.querySelector('#tg-btn-config')?.addEventListener('click', () => modal.classList.add('open'));
        modal.querySelector('#tg-btn-cancel-config')?.addEventListener('click', () => modal.classList.remove('open'));
        modal.querySelector('#tg-btn-import-json')?.addEventListener('click', () => {
            const jsonInput = modal.querySelector('#tg-input-config-json');
            try {
                const imported = parseTelegramConfigJson(jsonInput?.value || '');
                modal.querySelector('#tg-input-token').value = imported.token;
                modal.querySelector('#tg-input-chatid').value = imported.chatId;
                if (jsonInput) jsonInput.value = '';
                showToast('Token e Chat ID preenchidos. Toque em Salvar.');
            } catch (error) {
                showToast(error?.message || 'JSON invalido.');
            }
        });
        modal.querySelector('#tg-btn-save-config')?.addEventListener('click', () => {
            const token = modal.querySelector('#tg-input-token')?.value.trim() || '';
            const chatId = modal.querySelector('#tg-input-chatid')?.value.trim() || '';
            tgConfig = { token, chatId };
            GM_setValue('tg_config', tgConfig);

            nsfwConfig = {
                enableBadge: modal.querySelector('#tg-nsfw-badge')?.checked || false,
                autoDiscard: modal.querySelector('#tg-nsfw-autodiscard')?.checked || false,
                confirmBeforeSend: modal.querySelector('#tg-nsfw-confirm')?.checked || false
            };
            GM_setValue('tg_nsfw_config', nsfwConfig);
            localizationConfig = { convertUnits: modal.querySelector('#tg-units-convert')?.checked !== false };
            GM_setValue('tg_localization_config', localizationConfig);
            detectionVisibilityConfig = { hideHandled: Boolean(modal.querySelector('#tg-hide-handled')?.checked) };
            GM_setValue('tg_detection_visibility_config', detectionVisibilityConfig);
            videoQualityConfig = { defaultQuality: normalizeVideoQualityMode(modal.querySelector('#tg-default-video-quality')?.value) };
            GM_setValue('tg_video_quality_config', videoQualityConfig);
            mediaMap.forEach(item => {
                if (item.type !== 'video' || !['detected', 'archived'].includes(item.status)) return;
                applyVideoQuality(item, videoQualityConfig.defaultQuality);
                updateVideoQualityControls(item);
            });
            hideHandledDetectedItems();

            modal.classList.remove('open');
            showToast('Configura\u00e7\u00f5es salvas!');
            renderPanel();
        });

        modal.querySelector('#tg-btn-test-config')?.addEventListener('click', async () => {
            const token = modal.querySelector('#tg-input-token')?.value.trim();
            const chatId = modal.querySelector('#tg-input-chatid')?.value.trim();
            if (!token || !chatId) return showToast('Preencha Token e Chat ID');

            showToast('Enviando teste...');
            try {
                const res = await gmRequest({
                    method: 'POST',
                    url: `https://api.telegram.org/bot${token}/sendMessage`,
                    headers: { 'Content-Type': 'application/json' },
                    data: JSON.stringify({ chat_id: chatId, text: 'Teste: Universal Pro v17.7.6 conectado com sucesso!' })
                }, 15000);
                const data = JSON.parse(res.responseText);
                if (data.ok) showToast('Bot conectado com sucesso.');
                else showToast(`Erro: ${data.description || `HTTP ${res.status}`}`);
            } catch(e) {
                showToast(e?.message || 'Erro de rede.');
            }
        });

        previewModal.querySelector('#tg-preview-close')?.addEventListener('click', () => previewModal.classList.remove('open'));
        previewModal.onclick = (e) => {
            if (e.target.id === 'tg-preview-modal') previewModal.classList.remove('open');
        };
        previewModal.querySelector('#tg-preview-prev')?.addEventListener('click', () => navigatePreview(-1));
        previewModal.querySelector('#tg-preview-next')?.addEventListener('click', () => navigatePreview(1));
    }

    function getSelectedCount() {
        return Array.from(mediaMap.values()).filter(item => item.selected).length;
    }

    function clearSelection() {
        mediaMap.forEach(item => { item.selected = false; });
        updateFooterBar();
        renderPanel(true);
    }

    function exportHistory(format) {
        const rows = Array.from(mediaMap.values())
            .filter(item => item.status === 'success' || item.status === 'failed')
            .sort((a, b) => (b.timestamp || 0) - (a.timestamp || 0));
        if (rows.length === 0) return showToast('N\u00e3o h\u00e1 hist\u00f3rico para exportar.');

        let content = '';
        let mime = 'application/json;charset=utf-8';
        let extension = 'json';
        if (format === 'csv') {
            const columns = ['timestamp', 'status', 'statusMessage', 'type', 'textOnly', 'author', 'subreddit', 'source', 'postUrl', 'url', 'caption'];
            const quote = value => `"${String(value ?? '').replace(/"/g, '""')}"`;
            content = [columns.join(','), ...rows.map(item => columns.map(column => quote(item[column])).join(','))].join('\n');
            mime = 'text/csv;charset=utf-8';
            extension = 'csv';
        } else {
            content = JSON.stringify(rows.map(item => ({
                timestamp: new Date(item.timestamp || Date.now()).toISOString(),
                status: item.status,
                diagnostico: item.statusMessage || '',
                tipo: item.type,
                semMidia: Boolean(item.textOnly),
                autor: item.author || '',
                subreddit: item.subreddit || '',
                origem: item.source || '',
                postUrl: item.postUrl || '',
                mediaUrl: item.url || '',
                legenda: item.caption || ''
            })), null, 2);
        }
        const url = URL.createObjectURL(new Blob([content], { type: mime }));
        const link = document.createElement('a');
        link.href = url;
        link.download = `media-extractor-historico-${new Date().toISOString().slice(0, 10)}.${extension}`;
        link.click();
        setTimeout(() => URL.revokeObjectURL(url), 1000);
        showToast(`Hist\u00f3rico exportado em ${extension.toUpperCase()}.`);
    }

    function updateFooterBar() {
        const footer = document.getElementById('tg-footer-bar');
        if (!footer) return;
        const selectionSummary = `<div class="tg-selection-summary">${getSelectedCount()} m\u00eddia(s) selecionada(s)</div>`;

        if (currentStatusTab === 'detected') {
            footer.innerHTML = `
                ${selectionSummary}
                <button class="tg-action-btn btn-select" id="tg-btn-select-all">${icon('select')} Selecionar filtradas</button>
                <button class="tg-action-btn btn-export" id="tg-btn-clear-selection">${icon('close')} Limpar sele\u00e7\u00e3o</button>
                <button class="tg-action-btn btn-export" id="tg-btn-batch-archive">${icon('archive')} Arquivar</button>
                <button class="tg-action-btn btn-delete" id="tg-btn-batch-delete">${icon('trash')} Descartar</button>
                <button class="tg-action-btn btn-rescan" id="tg-btn-rescan">${icon('scan')} Varrer</button>
                <button class="tg-action-btn btn-send-batch" id="tg-btn-batch-send">${icon('send')} Enviar sele\u00e7\u00e3o</button>
            `;
            footer.querySelector('#tg-btn-rescan')?.addEventListener('click', () => { scanPageDeeply(); renderPanel(); });
            footer.querySelector('#tg-btn-select-all')?.addEventListener('click', () => {
                const visible = getDisplayList();
                const allSelected = visible.length > 0 && visible.every(item => item.selected);
                visible.forEach(item => { item.selected = !allSelected; });
                updateFooterBar();
                renderPanel(true);
            });
            footer.querySelector('#tg-btn-clear-selection')?.addEventListener('click', clearSelection);
            footer.querySelector('#tg-btn-batch-archive')?.addEventListener('click', () => {
                archiveDetectedItems(Array.from(mediaMap.values()).filter(item => item.selected && item.status === 'detected'));
            });
            footer.querySelector('#tg-btn-batch-delete')?.addEventListener('click', () => {
                const selected = Array.from(mediaMap.values()).filter(item => item.selected && item.status === 'detected');
                if (selected.length === 0) return showToast('Nenhuma m\u00eddia selecionada para descartar.');
                selected.forEach(item => {
                    mediaMap.delete(item.canonicalKey);
                    rememberDismissedKey(item.canonicalKey);
                });
                updateTabBadges();
                updateFooterBar();
                renderPanel();
            });
            footer.querySelector('#tg-btn-batch-send')?.addEventListener('click', async () => {
                const selected = Array.from(mediaMap.values()).filter(item => item.selected && item.status === 'detected');
                if (selected.length === 0) return showToast('Nenhuma m\u00eddia selecionada para envio.');
                await sendPanelItems(selected);
            });
        } else if (currentStatusTab === 'archived') {
            footer.innerHTML = `
                ${selectionSummary}
                <button class="tg-action-btn btn-select" id="tg-btn-select-all">${icon('select')} Selecionar filtradas</button>
                <button class="tg-action-btn btn-rescan" id="tg-btn-restore-archived">${icon('restore')} Restaurar</button>
                <button class="tg-action-btn btn-delete" id="tg-btn-remove-archived">${icon('trash')} Remover do arquivo</button>
                <button class="tg-action-btn btn-send-batch" id="tg-btn-send-archived">${icon('send')} Enviar seleção</button>
            `;
            footer.querySelector('#tg-btn-select-all')?.addEventListener('click', () => {
                const visible = getDisplayList();
                const allSelected = visible.length > 0 && visible.every(item => item.selected);
                visible.forEach(item => { item.selected = !allSelected; });
                updateFooterBar();
                renderPanel(true);
            });
            footer.querySelector('#tg-btn-restore-archived')?.addEventListener('click', () => {
                restoreArchivedItems(Array.from(mediaMap.values()).filter(item => item.selected && item.status === 'archived'));
            });
            footer.querySelector('#tg-btn-remove-archived')?.addEventListener('click', () => {
                const selected = Array.from(mediaMap.values()).filter(item => item.selected && item.status === 'archived');
                if (selected.length === 0) return showToast('Nenhuma mídia arquivada selecionada.');
                if (!confirm(`Remover ${selected.length} mídia(s) do arquivo permanentemente?`)) return;
                selected.forEach(item => {
                    mediaMap.delete(item.canonicalKey);
                    rememberDismissedKey(item.canonicalKey);
                });
                saveArchivedDetections();
                updateTabBadges();
                updateFooterBar();
                renderPanel(true);
                showToast('Mídias removidas do arquivo.');
            });
            footer.querySelector('#tg-btn-send-archived')?.addEventListener('click', async () => {
                const selected = Array.from(mediaMap.values()).filter(item => item.selected && item.status === 'archived');
                if (selected.length === 0) return showToast('Nenhuma mídia arquivada selecionada para envio.');
                await sendPanelItems(selected);
            });
        } else if (currentStatusTab === 'sending') {
            footer.innerHTML = `
                <div class="tg-selection-summary">${getSendProgressText()}${isSendQueuePaused ? ' \u2022 fila pausada' : ''}</div>
                <button class="tg-action-btn btn-queue" id="tg-btn-toggle-queue">${icon(isSendQueuePaused ? 'play' : 'pause')} ${isSendQueuePaused ? 'Retomar' : 'Pausar'}</button>
                <button class="tg-action-btn btn-delete" id="tg-btn-cancel-queue">${icon('stop')} Cancelar pendentes</button>
            `;
            footer.querySelector('#tg-btn-toggle-queue')?.addEventListener('click', () => {
                isSendQueuePaused = !isSendQueuePaused;
                updateFooterBar();
                showToast(isSendQueuePaused ? 'Fila pausada ap\u00f3s o item atual.' : 'Fila retomada.');
            });
            footer.querySelector('#tg-btn-cancel-queue')?.addEventListener('click', cancelPendingSendQueue);
        } else if (currentStatusTab === 'failed') {
            footer.innerHTML = `
                ${selectionSummary}
                <button class="tg-action-btn btn-select" id="tg-btn-select-all">${icon('select')} Selecionar filtradas</button>
                <button class="tg-action-btn btn-export" id="tg-btn-export-json">${icon('export')} Exportar JSON</button>
                <button class="tg-action-btn btn-rescan" id="tg-btn-retry-failed">${icon('retry')} Reenviar falhas</button>
                <button class="tg-action-btn btn-delete" id="tg-btn-clear-failed">${icon('trash')} Limpar falhas</button>
            `;
            footer.querySelector('#tg-btn-select-all')?.addEventListener('click', () => {
                const visible = getDisplayList();
                const allSelected = visible.length > 0 && visible.every(item => item.selected);
                visible.forEach(item => { item.selected = !allSelected; });
                updateFooterBar();
                renderPanel(true);
            });
            footer.querySelector('#tg-btn-export-json')?.addEventListener('click', () => exportHistory('json'));
            footer.querySelector('#tg-btn-retry-failed')?.addEventListener('click', async () => {
                const failed = Array.from(mediaMap.values()).filter(item => item.status === 'failed');
                if (failed.length === 0) return showToast('Nenhuma m\u00eddia com falha para reenviar.');
                await sendPanelItems(failed);
            });
            footer.querySelector('#tg-btn-clear-failed')?.addEventListener('click', () => {
                Array.from(mediaMap.values()).filter(item => item.status === 'failed').forEach(item => {
                    mediaMap.delete(item.canonicalKey);
                    rememberDismissedKey(item.canonicalKey);
                });
                savePersistedHistory();
                updateTabBadges();
                updateFooterBar();
                renderPanel();
                showToast('Falhas removidas.');
            });
        } else if (currentStatusTab === 'completed') {
            footer.innerHTML = `
                ${selectionSummary}
                <button class="tg-action-btn btn-select" id="tg-btn-select-all">${icon('select')} Selecionar filtradas</button>
                <button class="tg-action-btn btn-export" id="tg-btn-export-json">${icon('export')} Exportar JSON</button>
                <button class="tg-action-btn btn-export" id="tg-btn-export-csv">${icon('export')} Exportar CSV</button>
                <button class="tg-action-btn btn-delete" id="tg-btn-clear-history">${icon('trash')} Limpar hist\u00f3rico</button>
            `;
            footer.querySelector('#tg-btn-select-all')?.addEventListener('click', () => {
                const visible = getDisplayList();
                const allSelected = visible.length > 0 && visible.every(item => item.selected);
                visible.forEach(item => { item.selected = !allSelected; });
                updateFooterBar();
                renderPanel(true);
            });
            footer.querySelector('#tg-btn-export-json')?.addEventListener('click', () => exportHistory('json'));
            footer.querySelector('#tg-btn-export-csv')?.addEventListener('click', () => exportHistory('csv'));
            footer.querySelector('#tg-btn-clear-history')?.addEventListener('click', () => {
                if (!confirm('Deseja limpar todo o hist\u00f3rico de m\u00eddias conclu\u00eddas?')) return;
                Array.from(mediaMap.values()).forEach(item => {
                    if (item.status === 'success') {
                        mediaMap.delete(item.canonicalKey);
                        rememberDismissedKey(item.canonicalKey);
                    }
                });
                savePersistedHistory();
                updateTabBadges();
                updateFooterBar();
                renderPanel();
                showToast('Hist\u00f3rico limpo.');
            });
        } else if (currentStatusTab === 'saved') {
            footer.innerHTML = `
                <div class="tg-selection-summary">${localMediaCount} m\u00eddia(s) salva(s) somente neste navegador</div>
                <button class="tg-action-btn btn-delete" id="tg-btn-clear-local"><span class="tg-icon">${icon('trash')}</span> Limpar salvas</button>
            `;
            footer.querySelector('#tg-btn-clear-local')?.addEventListener('click', async () => {
                if (!localMediaCount || !confirm('Apagar todas as mídias salvas neste navegador?')) return;
                const records = await getAllLocalMediaRecords();
                await Promise.all(records.map(record => deleteLocalMediaRecord(record.canonicalKey)));
                refreshLocalMediaCount();
                renderPanel();
                showToast('Mídias locais removidas.');
            });
        }
    }

    function bindKeyboardShortcuts() {
        window.addEventListener('keydown', (e) => {
            const target = e.target;
            if (target?.tagName === 'INPUT' || target?.tagName === 'TEXTAREA' || target?.tagName === 'SELECT' || target?.isContentEditable) return;

            if (e.altKey && (e.key === 'm' || e.key === 'M')) {
                e.preventDefault();
                togglePanel();
            }

            if (e.key === 'Escape') {
                const preview = document.getElementById('tg-preview-modal');
                if (preview?.classList.contains('open')) {
                    preview.classList.remove('open');
                    return;
                }
                const panel = document.getElementById('tg-universal-panel');
                if (panel?.classList.contains('open')) {
                    panel.classList.remove('open');
                }
            }

            const preview = document.getElementById('tg-preview-modal');
            if (preview?.classList.contains('open')) {
                if (e.key === 'ArrowLeft' || e.key === 'ArrowRight') {
                    e.preventDefault();
                    e.stopPropagation();
                    navigatePreview(e.key === 'ArrowLeft' ? -1 : 1);
                }
            }
        });
    }

    function openPreviewByUrl(targetUrl) {
        const list = getDisplayList();
        const index = list.findIndex(item => item.url === targetUrl || item.canonicalKey === targetUrl);
        if (index === -1) return;

        currentPreviewIndex = index;
        renderPreviewModalContent(list[index], index, list.length);

        const modal = document.getElementById('tg-preview-modal');
        if (modal) modal.classList.add('open');
    }

    function openLocalMediaPreview(item) {
        currentPreviewIndex = -1;
        const modal = document.getElementById('tg-preview-modal');
        modal?.querySelector('#tg-preview-prev')?.style.setProperty('display', 'none');
        modal?.querySelector('#tg-preview-next')?.style.setProperty('display', 'none');
        renderPreviewModalContent(item, 0, 1);
        modal?.classList.add('open');
    }

    function navigatePreview(direction) {
        const list = getDisplayList();
        if (list.length === 0) return;
        currentPreviewIndex = (currentPreviewIndex + direction + list.length) % list.length;
        renderPreviewModalContent(list[currentPreviewIndex], currentPreviewIndex, list.length);
    }

    function discardPreviewItem(item) {
        if (!item?.canonicalKey || !mediaMap.has(item.canonicalKey)) return;

        mediaMap.delete(item.canonicalKey);
        rememberDismissedKey(item.canonicalKey);
        if (item.status === 'success' || item.status === 'failed') savePersistedHistory();
        if (item.status === 'archived') saveArchivedDetections();

        updateTabBadges();
        updateFooterBar();
        renderPanel();

        const remaining = getDisplayList();
        const modal = document.getElementById('tg-preview-modal');
        if (!modal?.classList.contains('open')) {
            currentPreviewIndex = -1;
            showToast('Mídia removida da lista.');
            return;
        }
        if (remaining.length === 0) {
            currentPreviewIndex = -1;
            modal?.classList.remove('open');
        } else {
            currentPreviewIndex = Math.min(currentPreviewIndex, remaining.length - 1);
            renderPreviewModalContent(remaining[currentPreviewIndex], currentPreviewIndex, remaining.length);
        }
        showToast('Mídia removida da lista.');
    }

    function formatPlayerTime(seconds) {
        if (!Number.isFinite(seconds) || seconds < 0) return '0:00';
        const total = Math.floor(seconds);
        const minutes = Math.floor(total / 60);
        const secs = String(total % 60).padStart(2, '0');
        return `${minutes}:${secs}`;
    }

    function createCustomVideoPlayer(src) {
        const player = document.createElement('div');
        player.className = 'tg-custom-player';

        const video = document.createElement('video');
        video.src = src;
        video.playsInline = true;
        video.preload = 'metadata';
        video.muted = false;
        video.autoplay = true;
        video.setAttribute('aria-label', 'Vídeo');

        const centerButton = document.createElement('button');
        centerButton.type = 'button';
        centerButton.className = 'tg-player-center-btn';
        centerButton.title = 'Pausar vídeo';

        const controls = document.createElement('div');
        controls.className = 'tg-player-controls';
        controls.innerHTML = `
            <button type="button" class="tg-player-btn tg-player-toggle" title="Pausar vídeo">${icon('pause')}</button>
            <span class="tg-player-time">0:00 / 0:00</span>
            <input class="tg-player-progress" type="range" min="0" max="1000" value="0" step="1" aria-label="Progresso do vídeo">
            <select class="tg-player-speed" title="Velocidade do vídeo" aria-label="Velocidade do vídeo">
                ${[0.25, 0.5, 0.75, 1, 1.25, 1.5, 1.75, 2, 2.5, 3, 4, 5, 6, 8, 10].map(rate => `<option value="${rate}"${rate === 1 ? ' selected' : ''}>${String(rate).replace('.', ',')}×</option>`).join('')}
            </select>
            <button type="button" class="tg-player-btn tg-player-mute" title="Silenciar">${icon('volume')}</button>
            <button type="button" class="tg-player-btn tg-player-fullscreen" title="Tela cheia">${icon('fullscreen')}</button>
        `;
        player.append(video, centerButton, controls);

        const toggle = controls.querySelector('.tg-player-toggle');
        const progress = controls.querySelector('.tg-player-progress');
        const time = controls.querySelector('.tg-player-time');
        const mute = controls.querySelector('.tg-player-mute');
        const fullscreen = controls.querySelector('.tg-player-fullscreen');
        const speed = controls.querySelector('.tg-player-speed');
        let hideControlsTimer = null;
        const clearHideControlsTimer = () => {
            if (hideControlsTimer) clearTimeout(hideControlsTimer);
            hideControlsTimer = null;
        };
        const hideControls = () => {
            if (!video.paused && !video.ended && !controls.contains(document.activeElement)) player.classList.add('controls-hidden');
        };
        const revealControls = () => {
            player.classList.remove('controls-hidden');
            clearHideControlsTimer();
            if (!video.paused && !video.ended) hideControlsTimer = setTimeout(hideControls, 2400);
        };
        const setPlayState = () => {
            const playing = !video.paused && !video.ended;
            const label = playing ? 'Pausar vídeo' : 'Reproduzir vídeo';
            toggle.innerHTML = icon(playing ? 'pause' : 'play');
            toggle.title = label;
            centerButton.innerHTML = icon(playing ? 'pause' : 'play');
            centerButton.title = label;
            centerButton.classList.toggle('hidden', playing);
        };
        const syncTime = () => {
            const duration = Number.isFinite(video.duration) ? video.duration : 0;
            if (duration > 0) progress.value = String(Math.round((video.currentTime / duration) * 1000));
            time.textContent = `${formatPlayerTime(video.currentTime)} / ${formatPlayerTime(duration)}`;
        };
        const togglePlay = () => {
            if (video.paused) video.play().catch(() => {});
            else video.pause();
        };

        video.addEventListener('loadedmetadata', syncTime);
        video.addEventListener('timeupdate', syncTime);
        video.addEventListener('play', () => { setPlayState(); revealControls(); });
        video.addEventListener('pause', () => { setPlayState(); revealControls(); });
        video.addEventListener('ended', setPlayState);
        video.addEventListener('error', () => { time.textContent = 'Não foi possível reproduzir'; });
        video.addEventListener('click', () => { revealControls(); togglePlay(); });
        centerButton.addEventListener('click', () => { revealControls(); togglePlay(); });
        toggle.addEventListener('click', () => { revealControls(); togglePlay(); });
        progress.addEventListener('input', () => {
            if (!Number.isFinite(video.duration) || video.duration <= 0) return;
            video.currentTime = (Number(progress.value) / 1000) * video.duration;
            syncTime();
        });
        mute.addEventListener('click', () => {
            revealControls();
            video.muted = !video.muted;
            mute.innerHTML = icon(video.muted ? 'volumeOff' : 'volume');
            mute.title = video.muted ? 'Ativar som' : 'Silenciar';
        });
        speed.addEventListener('change', () => {
            const rate = Number(speed.value);
            if (!Number.isFinite(rate) || rate < 0.25 || rate > 10) return;
            try {
                video.playbackRate = rate;
            } catch (_) {
                speed.value = String(video.playbackRate);
            }
            revealControls();
        });
        video.addEventListener('ratechange', () => { speed.value = String(video.playbackRate); });
        controls.addEventListener('focusin', () => { revealControls(); clearHideControlsTimer(); });
        controls.addEventListener('focusout', revealControls);
        fullscreen.addEventListener('click', () => {
            revealControls();
            const target = player.requestFullscreen ? player : video;
            target.requestFullscreen?.().catch(() => video.webkitEnterFullscreen?.());
        });
        player.addEventListener('pointermove', revealControls);
        player.addEventListener('touchstart', revealControls, { passive: true });
        video.play().catch(() => { setPlayState(); revealControls(); });
        setPlayState();
        return { player, video };
    }

    function renderPreviewModalContent(item, index, total) {
        const modal = document.getElementById('tg-preview-modal');
        if (!modal) return;
        const counter = modal.querySelector('#tg-preview-count');
        const posIndicator = modal.querySelector('#tg-preview-pos');
        const container = modal.querySelector('#tg-preview-render');
        const captionBox = modal.querySelector('#tg-preview-caption');

        const nsfwBadge = item.isNsfw ? ' \u2022 NSFW' : '';
        const personBadge = item.hasPerson ? ' \u2022 Pessoa' : '';
        const statusTxt = item.status === 'success' ? ' \u2022 Enviado' : (item.status === 'failed' ? ' \u2022 Falha' : '');

        if (counter) counter.textContent = `M\u00eddia ${index + 1} de ${total} \u2022 ${item.textOnly ? 'Post sem m\u00eddia' : item.type === 'video' ? 'V\u00eddeo' : 'Foto'}${nsfwBadge}${personBadge}${statusTxt}`;
        if (posIndicator) posIndicator.textContent = `${index + 1} / ${total}`;

        if (container) {
            container.replaceChildren();
            const safeMediaUrl = item.localBlob && String(item.url || '').startsWith('blob:')
                ? item.url
                : parseHttpUrl(item.url)?.href;
            if (!safeMediaUrl) return;
            if (item.textOnly) {
                const textPreview = document.createElement('div');
                textPreview.style.cssText = 'max-width: 90%; max-height: 90%; overflow: auto; padding: 24px; color: #eee; white-space: pre-wrap; line-height: 1.5; background: #17191f; border: 1px solid rgba(255,255,255,.12); border-radius: 10px;';
                textPreview.textContent = item.originalText || item.caption || 'Post sem mídia';
                container.appendChild(textPreview);
            } else if (item.type === 'video') {
                const customPlayer = createCustomVideoPlayer(safeMediaUrl);
                const video = customPlayer.video;
                container.appendChild(customPlayer.player);
                const qualityHolder = document.createElement('div');
                qualityHolder.innerHTML = renderVideoQualityControl(item, 'preview');
                const qualityControl = qualityHolder.firstElementChild;
                if (qualityControl) container.appendChild(qualityControl);
                bindVideoQualitySelect(container.querySelector('.tg-video-quality-select'), item, selected => {
                    video.pause();
                    video.src = selected.url;
                    video.load();
                    video.play().catch(() => {});
                    renderPreviewModalContent(item, index, total);
                });
            } else {
                const image = document.createElement('img');
                image.src = safeMediaUrl;
                image.alt = 'Pr\u00e9via da m\u00eddia';
                image.style.cssText = 'max-width: 100%; max-height: 100%; object-fit: contain;';
                container.appendChild(image);
            }
        }

        const sizeTxt = item.size ? ` \u2022 ${formatBytes(item.size)}` : '';
        const durTxt = item.duration ? ` \u2022 ${formatDuration(item.duration)}` : '';
        if (captionBox) {
            captionBox.replaceChildren();
            const content = document.createElement('div');
            const caption = document.createElement('div');
            caption.style.whiteSpace = 'pre-wrap';
            caption.textContent = item.caption || 'Sem legenda';
            content.appendChild(caption);

            const safePostUrl = parseHttpUrl(item.postUrl)?.href;
            if (safePostUrl) {
                const originLink = document.createElement('a');
                originLink.href = safePostUrl;
                originLink.target = '_blank';
                originLink.rel = 'noopener noreferrer';
                originLink.textContent = 'Ver postagem de origem';
                content.appendChild(document.createElement('br'));
                content.appendChild(originLink);
            }

            const meta = document.createElement('span');
            meta.style.color = '#777';
            meta.textContent = `${item.source || ''}${sizeTxt}${durTxt}${item.statusMessage ? ` \u2022 ${item.statusMessage}` : ''}`;
            content.appendChild(document.createElement('br'));
            content.appendChild(meta);
            captionBox.appendChild(content);
        }

        const dlBtn = modal.querySelector('#tg-preview-btn-dl');
        if (dlBtn) dlBtn.onclick = () => downloadItemDirectly(item);

        const localBtn = modal.querySelector('#tg-preview-btn-local');
        if (localBtn) {
            localBtn.dataset.key = item.canonicalKey || '';
            localBtn.style.display = item.textOnly ? 'none' : '';
            localBtn.onclick = () => toggleLocalMediaSave(item);
            ensureLocalMediaState(item);
            updateLocalMediaControls(item);
        }

        const shareBtn = modal.querySelector('#tg-preview-btn-share');
        if (shareBtn) {
            shareBtn.style.display = item.textOnly ? 'none' : '';
            shareBtn.onclick = () => shareMediaWithCaption(item);
        }

        modal.querySelector('#tg-preview-prev')?.style.setProperty('display', item.localBlob ? 'none' : '');
        modal.querySelector('#tg-preview-next')?.style.setProperty('display', item.localBlob ? 'none' : '');

        const copyBtn = modal.querySelector('#tg-preview-btn-copy');
        if (copyBtn) copyBtn.onclick = () => {
            const link = item.sourceUrl || item.url;
            if (typeof GM_setClipboard === 'function') GM_setClipboard(link);
            else navigator.clipboard.writeText(link);
            showToast('Link direto copiado!');
        };

        const archiveBtn = modal.querySelector('#tg-preview-btn-archive');
        if (archiveBtn) {
            const isArchived = item.status === 'archived';
            archiveBtn.style.display = (item.status === 'detected' || isArchived) ? '' : 'none';
            archiveBtn.innerHTML = `${icon(isArchived ? 'restore' : 'archive')} ${isArchived ? 'Restaurar' : 'Arquivar'}`;
            archiveBtn.onclick = () => {
                if (isArchived) restoreArchivedItems([item]);
                else archiveDetectedItems([item]);
                modal.classList.remove('open');
            };
        }

        const deleteBtn = modal.querySelector('#tg-preview-btn-delete');
        if (deleteBtn) deleteBtn.onclick = async () => {
            if (item.localBlob) {
                await deleteLocalMediaRecord(item.canonicalKey);
                modal.classList.remove('open');
                refreshLocalMediaCount();
                if (currentStatusTab === 'saved') renderPanel(true);
                showToast('Mídia removida do armazenamento local.');
            } else {
                discardPreviewItem(item);
            }
        };

        const sendBtn = modal.querySelector('#tg-preview-btn-send');
        if (sendBtn) {
            sendBtn.innerHTML = item.status === 'failed'
                ? `${icon('retry')} Reenviar`
                : `${icon('send')} ${item.status === 'success' ? 'Reenviar' : 'Enviar'}`;
            sendBtn.onclick = async () => {
                await addToSendQueue([item]);
            };
        }
    }

    // ==========================================
    // 13. RENDERIZA\u00c7\u00c3O DO PAINEL (GRID & LISTA ROBUSTAS)
    // ==========================================
    function getFeedGroups(items) {
        const groups = new Map();
        items.forEach(item => {
            const key = getPostGroupKey(item);
            const group = groups.get(key) || { key, items: [], timestamp: 0 };
            group.items.push(item);
            group.timestamp = Math.max(group.timestamp, Number(item.timestamp || 0));
            groups.set(key, group);
        });
        return Array.from(groups.values())
            .map(group => ({ ...group, primary: group.items[0] }))
            .sort((a, b) => b.timestamp - a.timestamp);
    }

    function getFeedTitle(item) {
        const caption = String(item?.caption || '').replace(/^\ud83d\udcdd\s*/u, '');
        const withoutLink = caption.split(/\n\n\ud83d\udd17/u)[0];
        return withoutLink.replace(/\n\n\ud83d\udd24\s*Original:[\s\S]*/u, '').trim() || 'M\u00eddia sem legenda';
    }

    function renderFeedGroup(container, group) {
        const primary = group.primary;
        const safeMediaUrl = parseHttpUrl(primary?.url)?.href;
        if (!safeMediaUrl) return;

        const allSelected = group.items.every(item => item.selected);
        const anySelected = group.items.some(item => item.selected);
        const card = document.createElement('div');
        card.setAttribute('role', 'article');
        card.className = `tg-feed-card ${allSelected ? 'selected' : ''}`;
        card.dataset.group = encodeURIComponent(group.key);

        const isTextOnly = Boolean(primary.textOnly);
        const isVideo = primary.type === 'video';
        const isArchived = primary.status === 'archived';
        const mediaHtml = isTextOnly
            ? `<div class="tg-text-preview">${icon('feed')}<span>Post sem m\u00eddia</span></div>`
            : isVideo
            ? `<video src="${escapeHtml(safeMediaUrl)}#t=0.001" muted preload="metadata"></video>`
            : `<img src="${escapeHtml(safeMediaUrl)}" loading="lazy" decoding="async" alt="Pr\u00e9via da m\u00eddia">`;
        const thumbsHtml = group.items.slice(1, 5).map(item => {
            const url = parseHttpUrl(item.url)?.href;
            if (!url) return '';
            return item.type === 'video'
                ? `<span class="tg-feed-thumb" title="V\u00eddeo">${icon('video')}</span>`
                : `<img class="tg-feed-thumb" src="${escapeHtml(url)}" loading="lazy" alt="">`;
        }).join('');
        const sourceLabel = [primary.author, primary.subreddit, getItemSite(primary)].filter(Boolean).join(' \u2022 ');
        const diagnostic = primary.status === 'failed' && primary.statusMessage
            ? `<div class="tg-card-diagnostic">${icon('warning')} ${escapeHtml(primary.statusMessage)}</div>`
            : '';

        card.innerHTML = `
            <div class="tg-feed-media" title="Abrir pr\u00e9via">
                ${mediaHtml}
                <input type="checkbox" class="tg-feed-checkbox" title="Selecionar postagem inteira" ${allSelected ? 'checked' : ''}>
                <span class="tg-feed-count">${icon('album')}${group.items.length}</span>
                ${isVideo ? renderVideoQualityControl(primary) : ''}
            </div>
            <div class="tg-feed-info">
                <div class="tg-feed-meta">${icon('user')}<span>${escapeHtml(sourceLabel || primary.source || 'Origem desconhecida')}</span></div>
                <p class="tg-feed-title">${escapeHtml(getFeedTitle(primary))}</p>
                <div class="tg-feed-subtitle">${escapeHtml(isTextOnly ? 'Post sem m\u00eddia' : primary.type === 'video' ? 'V\u00eddeo' : 'Foto')} \u2022 ${group.items.length} item(ns) \u2022 ${escapeHtml(primary.statusMessage || '')}</div>
                ${diagnostic}
            </div>
            ${thumbsHtml ? `<div class="tg-feed-thumbs">${thumbsHtml}</div>` : ''}
            <div class="tg-feed-actions">
                <button class="tg-feed-action btn-feed-open" title="Abrir pr\u00e9via" aria-label="Abrir pr\u00e9via">${icon('image')}</button>
                <button class="tg-feed-action btn-feed-select" title="Selecionar postagem" aria-label="Selecionar postagem">${icon('select')}</button>
                ${isTextOnly ? '' : `<button class="tg-feed-action btn-local-media btn-feed-local" data-key="${escapeHtml(primary.canonicalKey)}" title="Salvar somente no navegador" aria-label="Salvar somente no navegador">${icon('download')}</button>`}
                ${isTextOnly ? '' : `<button class="tg-feed-action btn-feed-share" title="Compartilhar mídia com legenda" aria-label="Compartilhar mídia com legenda">${icon('share')}</button>`}
                <button class="tg-feed-action btn-feed-archive" title="${isArchived ? 'Restaurar para Detectadas' : 'Arquivar esta postagem'}" aria-label="${isArchived ? 'Restaurar para Detectadas' : 'Arquivar esta postagem'}">${icon(isArchived ? 'restore' : 'archive')}</button>
                <button class="tg-feed-action delete btn-feed-delete" title="Apagar esta mídia" aria-label="Apagar esta mídia">${icon('trash')}</button>
                <button class="tg-feed-action send btn-feed-send" title="${group.items.length > 1 ? 'Enviar postagem como álbum' : 'Enviar postagem'}" aria-label="${group.items.length > 1 ? 'Enviar postagem como álbum' : 'Enviar postagem'}">${icon('send')}</button>
            </div>
        `;

        const checkbox = card.querySelector('.tg-feed-checkbox');
        if (checkbox) {
            checkbox.indeterminate = anySelected && !allSelected;
            checkbox.onchange = event => {
                group.items.forEach(item => { item.selected = event.target.checked; });
                updateFooterBar();
                renderPanel(true);
            };
        }
        card.querySelector('.tg-feed-media')?.addEventListener('click', event => {
            if (event.target.closest('.tg-feed-checkbox')) return;
            openPreviewByUrl(primary.canonicalKey);
        });
        bindVideoQualitySelect(card.querySelector('.tg-video-quality-select'), primary, selected => {
            const video = card.querySelector('.tg-feed-media video');
            if (video) {
                video.src = `${selected.url}#t=0.001`;
                video.load();
            }
        });
        card.querySelector('.btn-feed-open')?.addEventListener('click', () => openPreviewByUrl(primary.canonicalKey));
        card.querySelector('.btn-feed-select')?.addEventListener('click', () => {
            const shouldSelect = !group.items.every(item => item.selected);
            group.items.forEach(item => { item.selected = shouldSelect; });
            updateFooterBar();
            renderPanel(true);
        });
        card.querySelector('.btn-feed-delete')?.addEventListener('click', () => {
            discardPreviewItem(primary);
        });
        card.querySelector('.btn-feed-local')?.addEventListener('click', () => {
            toggleLocalMediaSave(primary);
        });
        card.querySelector('.btn-feed-share')?.addEventListener('click', () => {
            shareMediaWithCaption(primary);
        });
        card.querySelector('.btn-feed-archive')?.addEventListener('click', () => {
            if (isArchived) restoreArchivedItems(group.items);
            else archiveDetectedItems(group.items);
        });
        card.querySelector('.btn-feed-send')?.addEventListener('click', async () => {
            await sendPanelItems(group.items);
        });
        ensureLocalMediaState(primary);
        container.appendChild(card);
    }

    const PANEL_BATCH_SIZE = 60;
    let panelRenderLimit = PANEL_BATCH_SIZE;
    let panelRenderContext = '';

    function appendPanelLoadMore(container, total) {
        if (total <= panelRenderLimit) return;
        const button = document.createElement('button');
        button.type = 'button';
        button.className = 'tg-action-btn btn-rescan';
        button.style.cssText = 'grid-column: 1 / -1; min-height: 44px; width: 100%;';
        button.textContent = `Mostrar mais (${Math.min(panelRenderLimit, total)} de ${total})`;
        button.onclick = () => {
            panelRenderLimit += PANEL_BATCH_SIZE;
            renderPanel(true);
        };
        container.appendChild(button);
    }

    async function renderSavedMediaPanel(container, preserveScroll = false) {
        const token = ++localMediaRenderToken;
        const previousScroll = preserveScroll ? container.scrollTop : 0;
        localMediaObjectUrls.forEach(url => URL.revokeObjectURL(url));
        localMediaObjectUrls.clear();
        container.innerHTML = '<div class="tg-local-empty">Carregando mídias salvas...</div>';
        let records = [];
        try {
            records = await getAllLocalMediaRecords();
            records.sort((a, b) => {
                if (mediaSort === 'sizeAsc') return Number(a.size || a.blob?.size || 0) - Number(b.size || b.blob?.size || 0);
                if (mediaSort === 'sizeDesc') return Number(b.size || b.blob?.size || 0) - Number(a.size || a.blob?.size || 0);
                if (mediaSort === 'oldest') return Number(a.savedAt || 0) - Number(b.savedAt || 0);
                return Number(b.savedAt || 0) - Number(a.savedAt || 0);
            });
        } catch (error) {
            container.innerHTML = `<div class="tg-local-empty">${escapeHtml(localMediaErrorMessage(error))}</div>`;
            return;
        }
        if (token !== localMediaRenderToken || currentStatusTab !== 'saved') return;
        localMediaCount = records.length;
        const badge = document.getElementById('tg-badge-saved');
        if (badge) badge.textContent = localMediaCount;
        if (records.length === 0) {
            container.innerHTML = '<div class="tg-local-empty">Nenhuma mídia salva localmente.<br><small>Use “Salvar” em uma mídia para ela aparecer aqui.</small></div>';
            updateFooterBar();
            return;
        }
        const fragment = document.createDocumentFragment();
        records.forEach(record => {
            const objectUrl = URL.createObjectURL(record.blob);
            localMediaObjectUrls.set(record.canonicalKey, objectUrl);
            const item = {
                ...record,
                url: objectUrl,
                sourceUrl: record.sourceUrl || '',
                localBlob: record.blob,
                localSaved: true
            };
            const card = document.createElement('article');
            card.className = 'tg-local-card';
            const media = record.type === 'video'
                ? `<video class="tg-local-media" src="${escapeHtml(objectUrl)}" muted preload="metadata"></video>`
                : `<img class="tg-local-media" src="${escapeHtml(objectUrl)}" loading="lazy" decoding="async" alt="Mídia salva">`;
            card.innerHTML = `${media}
                <div class="tg-local-info">${escapeHtml(record.source || 'Mídia salva')} • ${formatBytes(record.size || record.blob?.size || 0)}${record.caption ? `<br>${escapeHtml(record.caption.slice(0, 140))}` : ''}</div>
                <div class="tg-local-actions">
                    <button class="local-open" type="button">${icon('image')} Abrir</button>
                    <button class="local-share" type="button">${icon('share')} Compartilhar</button>
                    <button class="local-download" type="button">${icon('download')} Baixar</button>
                    <button class="local-delete danger" type="button">${icon('trash')} Apagar</button>
                </div>`;
            card.querySelector('.tg-local-media')?.addEventListener('click', () => openLocalMediaPreview(item));
            card.querySelector('.local-open')?.addEventListener('click', () => openLocalMediaPreview(item));
            card.querySelector('.local-share')?.addEventListener('click', () => showPreparedShareDialog(item, record.blob));
            card.querySelector('.local-download')?.addEventListener('click', () => downloadItemDirectly(item));
            card.querySelector('.local-delete')?.addEventListener('click', async () => {
                await deleteLocalMediaRecord(record.canonicalKey);
                showToast('Mídia removida do armazenamento local.');
                renderPanel(true);
            });
            fragment.appendChild(card);
        });
        container.replaceChildren(fragment);
        if (preserveScroll) container.scrollTop = previousScroll;
        updateFooterBar();
    }

    function renderPanel(preserveScroll = false) {
        const panel = document.getElementById('tg-universal-panel');
        if (!panel?.classList.contains('open')) return;
        const container = document.getElementById('tg-media-container');
        if (!container) return;

        const context = JSON.stringify([viewMode, currentStatusTab, activeFilter, searchQuery, advancedFilters, mediaSort]);
        if (context !== panelRenderContext) {
            panelRenderContext = context;
            panelRenderLimit = PANEL_BATCH_SIZE;
        }
        const previousScroll = preserveScroll ? container.scrollTop : 0;
        container.className = `view-${viewMode}`;
        container.innerHTML = '';

        if (currentStatusTab === 'saved') {
            renderSavedMediaPanel(container, preserveScroll);
            return;
        }

        const items = getDisplayList();

        if (items.length === 0) {
            let emptyMsg = 'Nenhuma m\u00eddia encontrada com os filtros selecionados.';
            if (currentStatusTab === 'detected') emptyMsg = 'Nenhuma m\u00eddia pendente.<br><span style="font-size:11px; color:#555;">Role a p\u00e1gina para capturar novas m\u00eddias.</span>';
            else if (currentStatusTab === 'archived') emptyMsg = 'Nenhuma detec\u00e7\u00e3o arquivada.<br><span style="font-size:11px; color:#555;">Arquive uma m\u00eddia para mant\u00ea-la aqui permanentemente.</span>';
            else if (currentStatusTab === 'sending') emptyMsg = 'Nenhuma m\u00eddia sendo enviada no momento.';
            else if (currentStatusTab === 'completed') emptyMsg = 'Hist\u00f3rico vazio. Suas m\u00eddias enviadas aparecer\u00e3o aqui permanentemente.';
            else if (currentStatusTab === 'failed') emptyMsg = 'Nenhum envio com falha.';

            container.innerHTML = `<div style="padding: 40px 10px; text-align: center; color: #777; font-size: 13px; grid-column: 1 / -1;">${emptyMsg}</div>`;
            return;
        }

        if (viewMode === 'feed') {
            const fragment = document.createDocumentFragment();
            const groups = getFeedGroups(items);
            groups.slice(0, panelRenderLimit).forEach(group => renderFeedGroup(fragment, group));
            container.appendChild(fragment);
            appendPanelLoadMore(container, groups.length);
            if (preserveScroll) container.scrollTop = previousScroll;
            return;
        }

        const fragment = document.createDocumentFragment();
        items.slice(0, panelRenderLimit).forEach((item, index) => {
            const card = document.createElement('div');
            card.className = `tg-card ${item.selected ? 'selected' : ''}`;
            card.dataset.key = encodeURIComponent(item.canonicalKey);

            const safeMediaUrl = parseHttpUrl(item.url)?.href;
            if (!safeMediaUrl) return;
            const name = item.textOnly ? 'Post sem mídia' : (safeMediaUrl.split('/').pop().split('?')[0] || `midia-${index}`);
            const sizeText = item.textOnly ? 'Texto' : (item.size ? formatBytes(item.size) : 'Tamanho ?');
            const durationText = item.duration ? ` \u2022 ${formatDuration(item.duration)}` : '';

            let badgesHTML = '<div class="tg-badge-group">';
            if (item.status === 'success') {
                badgesHTML += `<span class="tg-badge success">${icon('check')} Enviado</span>`;
            } else if (item.status === 'failed') {
                badgesHTML += `<span class="tg-badge failed">${icon('warning')} Falha</span>`;
            } else if (item.status === 'sending') {
                badgesHTML += `<span class="tg-badge sending">${icon('clock')} Enviando</span>`;
            } else if (item.status === 'archived') {
                badgesHTML += `<span class="tg-badge">${icon('archive')} Arquivada</span>`;
            }

            if (item.isNsfw && nsfwConfig.enableBadge) {
                badgesHTML += `<span class="tg-badge nsfw">${icon('warning')} NSFW</span>`;
            }
            if (item.hasPerson) {
                badgesHTML += `<span class="tg-badge person">${icon('user')} Pessoa</span>`;
            }
            badgesHTML += item.type === 'video' ? `<span class="tg-badge">${icon('video')} V\u00eddeo</span>` : item.textOnly ? `<span class="tg-badge">${icon('feed')} Sem m\u00eddia</span>` : `<span class="tg-badge">${icon('image')} Foto</span>`;
            badgesHTML += '</div>';

            let mediaHTML = '';
            if (item.textOnly) {
                mediaHTML = `<div class="tg-text-preview">${icon('feed')}<span>Post sem mídia</span></div>${badgesHTML}`;
            } else if (item.type === 'video') {
                mediaHTML = `
                    <video src="${escapeHtml(safeMediaUrl)}#t=0.001" muted preload="metadata" loop></video>
                    <div class="tg-play-icon">${icon('play')}</div>
                    ${badgesHTML}
                    ${renderVideoQualityControl(item)}
                `;
            } else {
                mediaHTML = `<img src="${escapeHtml(safeMediaUrl)}" loading="lazy" decoding="async" alt="Pr\u00e9via da m\u00eddia">${badgesHTML}`;
            }

            let actionBtnsHTML = '';
            if (item.status === 'sending') {
                actionBtnsHTML = `
                    <div style="flex: 1; text-align: center; font-size: 12px; color: #f39c12; padding: 8px; font-weight: 600;">
                        ${icon('clock')} Enviando ao Telegram...
                    </div>
                `;
            } else if (item.status === 'failed') {
                actionBtnsHTML = `
                    ${item.textOnly ? '' : `<button class="tg-card-btn btn-dl" title="Baixar">${icon('download')}</button>`}
                    <button class="tg-card-btn btn-copy" title="Copiar link">${icon('copy')}</button>
                    <button class="tg-card-btn btn-del" title="Remover">${icon('trash')}</button>
                    <button class="tg-card-btn btn-retry" title="Tentar novamente" aria-label="Tentar novamente">${icon('retry')}</button>
                `;
            } else if (item.status === 'success') {
                actionBtnsHTML = `
                    ${item.textOnly ? '' : `<button class="tg-card-btn btn-dl" title="Baixar">${icon('download')}</button>`}
                    <button class="tg-card-btn btn-copy" title="Copiar link">${icon('copy')}</button>
                    <button class="tg-card-btn btn-del" title="Remover do hist\u00f3rico">${icon('trash')}</button>
                    <button class="tg-card-btn btn-send" title="Reenviar">${icon('send')}</button>
                `;
            } else if (item.status === 'archived') {
                actionBtnsHTML = `
                    ${item.textOnly ? '' : `<button class="tg-card-btn btn-dl" title="Baixar">${icon('download')}</button>`}
                    <button class="tg-card-btn btn-copy" title="Copiar link">${icon('copy')}</button>
                    <button class="tg-card-btn btn-restore" title="Restaurar para Detectadas" aria-label="Restaurar para Detectadas">${icon('restore')}</button>
                    <button class="tg-card-btn btn-del" title="Remover do arquivo">${icon('trash')}</button>
                    <button class="tg-card-btn btn-send" title="Enviar para Telegram" aria-label="Enviar para Telegram">${icon('send')}</button>
                `;
            } else {
                actionBtnsHTML = `
                    ${item.textOnly ? '' : `<button class="tg-card-btn btn-dl" title="Baixar">${icon('download')}</button>`}
                    <button class="tg-card-btn btn-copy" title="Copiar link">${icon('copy')}</button>
                    <button class="tg-card-btn btn-archive" title="Arquivar detecção" aria-label="Arquivar detecção">${icon('archive')}</button>
                    <button class="tg-card-btn btn-del" title="Descartar">${icon('trash')}</button>
                    <button class="tg-card-btn btn-send" title="Enviar para Telegram" aria-label="Enviar para Telegram">${icon('send')}</button>
                `;
            }

            card.innerHTML = `
                <input type="checkbox" class="tg-card-checkbox" ${item.selected ? 'checked' : ''} title="Marcar">
                <div class="tg-card-media" title="Clique para tela cheia">${mediaHTML}</div>
                <div class="tg-card-info">
                    <span class="tg-card-title" title="${escapeHtml(item.caption || name)}">${escapeHtml(name)}</span>
                    <span class="tg-card-subtext">${sizeText}${durationText}</span>
                    ${item.status === 'failed' && item.statusMessage ? `<span class="tg-card-diagnostic">${icon('warning')} ${escapeHtml(item.statusMessage)}</span>` : ''}
                </div>
                <div class="tg-card-actions">
                    ${actionBtnsHTML}
                </div>
            `;

            ensurePersonDetection(item);

            if (item.type === 'video' && !isMobileDevice) {
                const vid = card.querySelector('video');
                card.onmouseenter = () => { if (vid) vid.play().catch(() => {}); };
                card.onmouseleave = () => { if (vid) { vid.pause(); vid.currentTime = 0; } };
            }

            card.querySelector('.tg-card-media').onclick = () => openPreviewByUrl(item.canonicalKey);

            bindVideoQualitySelect(card.querySelector('.tg-video-quality-select'), item, selected => {
                const video = card.querySelector('video');
                if (video) {
                    video.pause();
                    video.src = `${selected.url}#t=0.001`;
                    video.load();
                }
            });

            card.querySelector('.tg-card-checkbox').onchange = (e) => {
                item.selected = e.target.checked;
                card.classList.toggle('selected', item.selected);
                updateFooterBar();
            };

            const btnDl = card.querySelector('.btn-dl');
            if (btnDl) btnDl.onclick = () => downloadItemDirectly(item);

            const btnCopy = card.querySelector('.btn-copy');
            if (btnCopy) btnCopy.onclick = () => {
                if (typeof GM_setClipboard === 'function') GM_setClipboard(item.url);
                else navigator.clipboard.writeText(item.url);
                showToast('Link copiado!');
            };

            const btnDel = card.querySelector('.btn-del');
            if (btnDel) btnDel.onclick = () => {
                mediaMap.delete(item.canonicalKey);
                rememberDismissedKey(item.canonicalKey);
                savePersistedHistory();
                saveArchivedDetections();
                renderPanel(true);
                updateTabBadges();
            };

            const btnArchive = card.querySelector('.btn-archive');
            if (btnArchive) btnArchive.onclick = () => archiveDetectedItems([item]);

            const btnRestore = card.querySelector('.btn-restore');
            if (btnRestore) btnRestore.onclick = () => restoreArchivedItems([item]);

            const btnSend = card.querySelector('.btn-send, .btn-retry');
            if (btnSend) btnSend.onclick = async () => {
                if (item.textOnly) await retryTextPostItem(item);
                else await addToSendQueue([item]);
            };

            fragment.appendChild(card);
        });

        container.appendChild(fragment);

        appendPanelLoadMore(container, items.length);
        if (preserveScroll) {
            container.scrollTop = previousScroll;
        }
    }

    // ==========================================
    // 14. INICIALIZA\u00c7\u00c3O UNIVERSAL
    // ==========================================
    function buildUI() {
        const style = document.createElement('style');
        style.textContent = CSS;
        (document.head || document.documentElement).appendChild(style);

        ensureTriggerInDOM();

        let panel = document.getElementById('tg-universal-panel');
        if (panel && (!panel.querySelector('[data-tab="failed"]') || !panel.querySelector('[data-tab="archived"]'))) {
            panel.remove();
            panel = null;
        }
        if (!panel) {
            panel = document.createElement('div');
            panel.id = 'tg-universal-panel';
            panel.classList.toggle('expanded', isPanelExpanded);
            panel.innerHTML = `
                <div class="tg-panel-header">
                    <h2>${icon('inbox')} Extrator de M\u00eddias <span class="tg-header-badge">${isMobileDevice ? 'Mobile' : 'PC'}</span> <span class="tg-version-label">v17.7.6</span></h2>
                    <div>
                        <button class="tg-btn-icon" id="tg-btn-config" title="Configura\u00e7\u00f5es">${icon('settings')}</button>
                        <button class="tg-btn-icon" id="tg-btn-expand" title="Expandir interface no PC">${icon('expand')}</button>
                        <button class="tg-btn-icon" id="tg-btn-close" title="Fechar (Esc)">${icon('close')}</button>
                    </div>
                </div>

                <!-- ABAS PRINCIPAIS DE STATUS -->
                <div class="tg-main-tabs">
                    <button class="tg-main-tab active" data-tab="detected">
                        ${icon('inbox')} Detectadas <span id="tg-badge-detected" class="tg-tab-badge badge-detected">0</span>
                    </button>
                    <button class="tg-main-tab" data-tab="archived">
                        ${icon('archive')} Arquivadas <span id="tg-badge-archived" class="tg-tab-badge badge-archived">0</span>
                    </button>
                    <button class="tg-main-tab" data-tab="sending">
                        ${icon('clock')} Enviando <span id="tg-badge-sending" class="tg-tab-badge badge-sending">0</span>
                    </button>
                    <button class="tg-main-tab" data-tab="completed">
                        ${icon('check')} Conclu\u00eddas <span id="tg-badge-completed" class="tg-tab-badge badge-completed">0</span>
                    </button>
                    <button class="tg-main-tab" data-tab="failed">
                        ${icon('warning')} Falhas <span id="tg-badge-failed" class="tg-tab-badge badge-failed">0</span>
                    </button>
                    <button class="tg-main-tab" data-tab="saved">
                        ${icon('download')} Salvas <span id="tg-badge-saved" class="tg-tab-badge badge-saved">0</span>
                    </button>
                </div>

                <div class="tg-search-bar">
                    ${icon('search')}
                    <input type="text" id="tg-search-input" placeholder="Filtrar por t\u00edtulo, autor, subreddit ou erro...">
                    <button type="button" class="tg-pholder-profile-btn" id="tg-btn-pholder-profile" title="Pesquisar perfil no Pholder" aria-label="Pesquisar perfil no Pholder">${icon('user')} <span>Perfil Pholder</span></button>
                </div>

                <div class="tg-toolbar">
                    <div class="tg-filter-group" id="tg-filter-tabs">
                        <button class="tg-filter-chip active" data-filter="all">Todas</button>
                        <button class="tg-filter-chip" data-filter="sfw">${icon('shield')} Seguras</button>
                        <button class="tg-filter-chip nsfw-chip" data-filter="nsfw">${icon('warning')} Expl\u00edcitas</button>
                        <button class="tg-filter-chip" data-filter="person">${icon('user')} Pessoas</button>
                        <button class="tg-filter-chip" data-filter="video">${icon('video')} V\u00eddeos</button>
                        <button class="tg-filter-chip" data-filter="photo">${icon('image')} Fotos</button>
                        <button class="tg-filter-chip" data-filter="selected">${icon('select')} Marcadas</button>
                        <button class="tg-filter-chip" data-filter="failed">${icon('warning')} Falhas</button>
                        <button class="tg-filter-chip" data-filter="textOnly">${icon('feed')} Posts sem mídia</button>
                    </div>
                    <button class="tg-filter-toggle" id="tg-btn-advanced-filters" title="Filtros avan\u00e7ados">${icon('filters')}</button>
                    <div class="tg-view-toggles">
                        <button class="tg-view-toggle ${viewMode==='grid'?'active':''}" data-view="grid" title="Grade compacta">${icon('grid')}</button>
                        <button class="tg-view-toggle ${viewMode==='grid2'?'active':''}" data-view="grid2" title="Grade ampliada">${icon('gridWide')}</button>
                        <button class="tg-view-toggle ${viewMode==='list'?'active':''}" data-view="list" title="Lista">${icon('list')}</button>
                        <button class="tg-view-toggle ${viewMode==='feed'?'active':''}" data-view="feed" title="Feed por postagem">${icon('feed')}</button>
                    </div>
                </div>

                <div class="tg-advanced-filters" id="tg-advanced-filters">
                    <select id="tg-filter-site" title="Site"><option value="all">Todos os sites</option><option value="x">X / Twitter</option><option value="instagram">Instagram</option><option value="reddit">Reddit</option><option value="redgifs">Redgifs</option><option value="pholder">Pholder</option><option value="other">Outros</option></select>
                    <select id="tg-filter-media-type" title="Tipo"><option value="all">Todos os tipos</option><option value="photo">Fotos</option><option value="video">V\u00eddeos</option><option value="text">Posts sem m\u00eddia</option></select>
                    <select id="tg-filter-status" title="Status"><option value="all">Todos os status</option><option value="detected">Detectadas</option><option value="archived">Arquivadas</option><option value="sending">Enviando</option><option value="success">Enviadas</option><option value="failed">Falhas</option></select>
                    <input id="tg-filter-author" type="text" placeholder="Autor / usu\u00e1rio">
                    <input id="tg-filter-subreddit" type="text" placeholder="Subreddit">
                    <select id="tg-filter-date" title="Per\u00edodo"><option value="all">Qualquer data</option><option value="today">Hoje</option><option value="week">\u00daltimos 7 dias</option><option value="month">\u00daltimos 30 dias</option></select>
                    <select id="tg-filter-group-size" title="Agrupamento"><option value="all">Tudo</option><option value="album">Posts com \u00e1lbum</option><option value="single">M\u00eddia \u00fanica</option></select>
                    <select id="tg-media-sort" title="Ordenar mídias"><option value="newest">Mais recentes</option><option value="oldest">Mais antigas</option><option value="sizeAsc">Tamanho: menor para maior</option><option value="sizeDesc">Tamanho: maior para menor</option></select>
                    <button class="tg-filter-chip" id="tg-btn-clear-advanced-filters" type="button">Limpar filtros</button>
                </div>

                <div id="tg-media-container" class="view-${viewMode}"></div>

                <div class="tg-footer-bar" id="tg-footer-bar"></div>
            `;
            (document.body || document.documentElement).appendChild(panel);
        }

        let previewModal = document.getElementById('tg-preview-modal');
        if (!previewModal) {
            previewModal = document.createElement('div');
            previewModal.id = 'tg-preview-modal';
            previewModal.innerHTML = `
                <div class="tg-preview-window">
                    <div class="tg-preview-header">
                        <span class="tg-preview-counter" id="tg-preview-count">M\u00eddia 1 de 1</span>
                        <button class="tg-preview-close-btn" id="tg-preview-close" title="Fechar (Esc)">${icon('close')}</button>
                    </div>
                    <div class="tg-preview-body">
                        <div id="tg-preview-render" style="width: 100%; height: 100%; display: flex; align-items: center; justify-content: center;"></div>
                    </div>
                    <!-- NAVEGA\u00c7\u00c3O DE 1 M\u00c3O NO RODAP\u00c9 -->
                    <div class="tg-preview-bottom-nav">
                        <button class="tg-preview-nav-btn" id="tg-preview-prev">${icon('chevronLeft')} Anterior</button>
                        <span class="tg-preview-pos" id="tg-preview-pos">1 / 1</span>
                        <button class="tg-preview-nav-btn" id="tg-preview-next">Pr\u00f3ximo ${icon('chevronRight')}</button>
                    </div>
                    <div class="tg-preview-footer">
                        <div class="tg-preview-caption-box" id="tg-preview-caption"></div>
                        <div class="tg-preview-actions">
                            <button class="tg-preview-act-btn" id="tg-preview-btn-dl">${icon('download')} Baixar</button>
                            <button class="tg-preview-act-btn btn-local-media" id="tg-preview-btn-local" title="Salvar somente no navegador">${icon('download')} Salvar</button>
                            <button class="tg-preview-act-btn" id="tg-preview-btn-share" title="Compartilhar mídia com legenda">${icon('share')} Compartilhar</button>
                            <button class="tg-preview-act-btn" id="tg-preview-btn-copy">${icon('copy')} Copiar</button>
                            <button class="tg-preview-act-btn" id="tg-preview-btn-archive">${icon('archive')} Arquivar</button>
                            <button class="tg-preview-act-btn delete" id="tg-preview-btn-delete">${icon('trash')} Apagar</button>
                            <button class="tg-preview-act-btn send" id="tg-preview-btn-send">${icon('send')} Enviar</button>
                        </div>
                    </div>
                </div>
            `;
            (document.body || document.documentElement).appendChild(previewModal);
        }

        let modal = document.getElementById('tg-modal-overlay');
        if (!modal) {
            modal = document.createElement('div');
            modal.id = 'tg-modal-overlay';
            modal.innerHTML = `
                <div class="tg-modal-box">
                    <h3>${icon('settings')} Configura\u00e7\u00f5es</h3>

                    <label style="font-size: 11px; color: #888;">Telegram Bot Token</label>
                    <input type="password" id="tg-input-token" autocomplete="off" placeholder="123456:ABC-DEF..." value="${escapeHtml(tgConfig.token || '')}">

                    <label style="font-size: 11px; color: #888;">Chat ID ou Canal</label>
                    <input type="text" id="tg-input-chatid" autocomplete="off" placeholder="-100... ou 123456" value="${escapeHtml(tgConfig.chatId || '')}">

                    <label style="font-size: 11px; color: #888;">Importar configura\u00e7\u00e3o em JSON</label>
                    <div class="tg-json-import-row">
                        <textarea id="tg-input-config-json" autocomplete="off" autocapitalize="off" spellcheck="false" placeholder='{&#10;  &quot;token&quot;: &quot;123456:ABC-DEF...&quot;,&#10;  &quot;chatId&quot;: &quot;-1001234567890&quot;&#10;}'></textarea>
                        <button type="button" id="tg-btn-import-json">Importar JSON</button>
                    </div>

                    <div class="tg-nsfw-group">
                        <h4>${icon('warning')} Filtro de Conte\u00fado Expl\u00edcito (NSFW)</h4>
                        <label class="tg-checkbox-label">
                            <input type="checkbox" id="tg-nsfw-badge" ${nsfwConfig.enableBadge ? 'checked' : ''}>
                            <span>Identificar conte\u00fado expl\u00edcito e habilitar filtros nas abas</span>
                        </label>
                        <label class="tg-checkbox-label">
                            <input type="checkbox" id="tg-nsfw-autodiscard" ${nsfwConfig.autoDiscard ? 'checked' : ''}>
                            <span>Ocultar / Descartar automaticamente m\u00eddias NSFW</span>
                        </label>
                        <label class="tg-checkbox-label">
                            <input type="checkbox" id="tg-nsfw-confirm" ${nsfwConfig.confirmBeforeSend ? 'checked' : ''}>
                            <span>Pedir confirma\u00e7\u00e3o antes de enviar m\u00eddias NSFW ao Telegram</span>
                        </label>
                    </div>

                    <div class="tg-nsfw-group">
                        <h4>${icon('filters')} Localiza\u00e7\u00e3o</h4>
                        <label class="tg-checkbox-label">
                            <input type="checkbox" id="tg-units-convert" ${localizationConfig.convertUnits ? 'checked' : ''}>
                            <span>Converter unidades internacionais para o padr\u00e3o brasileiro nas legendas</span>
                        </label>
                    </div>

                    <div class="tg-nsfw-group">
                        <h4>${icon('archive')} Detec\u00e7\u00e3o</h4>
                        <label class="tg-checkbox-label">
                            <input type="checkbox" id="tg-hide-handled" ${detectionVisibilityConfig.hideHandled ? 'checked' : ''}>
                            <span>Ocultar detec\u00e7\u00f5es que j\u00e1 foram enviadas, salvas, apagadas ou arquivadas</span>
                        </label>
                    </div>

                    <div class="tg-nsfw-group">
                        <h4>${icon('video')} V\u00eddeos</h4>
                        <label style="font-size: 12px; color: #ccc; display: grid; gap: 6px;">
                            <span>Qualidade padrão para vídeos detectados</span>
                            <select id="tg-default-video-quality" aria-label="Qualidade padrão dos vídeos">
                                <option value="auto" ${videoQualityConfig.defaultQuality === 'auto' ? 'selected' : ''}>Automática — melhor disponível</option>
                                <option value="2160" ${videoQualityConfig.defaultQuality === '2160' ? 'selected' : ''}>4K — até 2160p</option>
                                <option value="1440" ${videoQualityConfig.defaultQuality === '1440' ? 'selected' : ''}>1440p ou menor</option>
                                <option value="1080" ${videoQualityConfig.defaultQuality === '1080' ? 'selected' : ''}>1080p ou menor</option>
                                <option value="720" ${videoQualityConfig.defaultQuality === '720' ? 'selected' : ''}>720p ou menor</option>
                                <option value="480" ${videoQualityConfig.defaultQuality === '480' ? 'selected' : ''}>480p ou menor</option>
                            </select>
                        </label>
                    </div>

                    <div class="tg-modal-buttons">
                        <button id="tg-btn-test-config" style="background: #333; color: #fff;">Testar Envio</button>
                        <button id="tg-btn-cancel-config" style="background: #252528; color: #aaa;">Cancelar</button>
                        <button id="tg-btn-save-config" style="background: #0088cc; color: #fff;">Salvar</button>
                    </div>
                </div>
            `;
            (document.body || document.documentElement).appendChild(modal);
        }

        bindUIEvents(panel, modal, previewModal);
        bindKeyboardShortcuts();
        updateFooterBar();
        updateTabBadges();
        refreshLocalMediaCount();
    }

    let isInitialized = false;
    function maintenanceTick() {
        ensureTriggerInDOM();
        if (window.location.href !== lastKnownUrl) {
            clearTimeout(navigationDebounceTimer);
            navigationDebounceTimer = setTimeout(() => {
                lastKnownUrl = window.location.href;
                scanPageDeeply();
                injectInPageButtons();
            }, 600);
        }
    }

    const startScript = () => {
        if (isInitialized) return;
        isInitialized = true;
        loadDismissedKeys();
        loadPersistedHistory();
        loadArchivedDetections();
        buildUI();
        injectInPageButtons();
        setupLiveAutoScanner();
        scanPageDeeply();

        maintenanceInterval = setInterval(maintenanceTick, 2000);
    };

    if (document.readyState === 'loading') {
        document.addEventListener('DOMContentLoaded', startScript);
    } else {
        startScript();
    }

})();
