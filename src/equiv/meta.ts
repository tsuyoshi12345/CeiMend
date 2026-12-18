const META_KEYS = ["65627a7a72305820", "65627a7a72315820", "6469706673582212" + "20"];

export function stripMeta(hex: string): string {
  let h = hex;
  if (h.length >= 4) {
    const n = parseInt(h.slice(-4), 16);
    if (n > 0 && n * 2 + 4 <= h.length) h = h.slice(0, -(n * 2 + 4));
  }
  for (const key of META_KEYS)
    for (let i = h.indexOf(key); i >= 0; i = h.indexOf(key, i + 1)) {
      const at = i + key.length;
      if (i % 2 === 0 && /^a[123]$/.test(h.slice(i - 2, i)) && /^[0-9a-f]{64}$/.test(h.slice(at, at + 64))) h = h.slice(0, at) + "0".repeat(64) + h.slice(at + 64);
    }
  return h;
}
