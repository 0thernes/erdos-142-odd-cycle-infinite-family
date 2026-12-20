// SPDX-License-Identifier: Apache-2.0
// Separations, table mutations and a bounded search using BigInt throughout.
const fs = require("node:fs");
const path = require("node:path");
const input =
  process.argv[2] ??
  path.join(__dirname, "lean", "ZeroErrorFrontier", "SeparationCalculus.lean");
const source = fs.readFileSync(input, "utf8").replace(/\r\n?/g, "\n");
const check = (s, ns, maxP) => {
  const L = [..."BNADOHV"],
    ck = (v, m) => {
      if (!v) throw Error(m);
    };
  const words = (body, a) =>
    [
      ...body.matchAll(
        new RegExp("\\bmk" + a + " +\\.([BNADOHV])".repeat(a), "g"),
      ),
    ].map((m) => m.slice(1).map((c) => L.indexOf(c)));
  const cut = (n) => {
    const parts = s.split("def " + n + " :");
    ck(parts.length === 2, "expected a unique definition for " + n);
    return parts[1].split("\n\n")[0];
  };
  const tab = [
    ["T2a", 2, 20],
    ["T3c", 3, 48],
    ["T3e", 3, 53],
  ].map(([name, a, count]) => {
    const p = [
      ...cut("tbl" + name).matchAll(/\| \.([BNADOHV]) => \[([^\]]*)\]/g),
    ];
    ck(p.map((x) => x[1]).join("") === L.join(""), name);
    const t = p.map((x) => words(x[2], a));
    ck(t.flat().length === count, name + " count");
    return [name, a, t];
  });
  const end = [
    ["C4a", 49],
    ["C4b", 57],
  ].map(([n, c]) => {
    let w = words(cut("code" + n), 4);
    ck(w.length === c, n);
    return [n, w];
  });
  const sep = new Set(
    [
      ...cut("Letter.sep").matchAll(/\.([BNADOHV]), \.([BNADOHV]) => true/g),
    ].map((m) => m[1] + m[2]),
  );
  ck(
    sep.size === 22 &&
      [...sep].every((x) => x[0] != x[1] && sep.has(x[1] + x[0])),
    "sep",
  );
  const apart = (a, b) => a.some((x, j) => sep.has(L[x] + L[b[j]]));
  let checks = 0;
  for (const [name, , T] of tab)
    for (let a = 0; a < 7; a++)
      for (let b = a; b < 7; b++)
        if (a === b || sep.has(L[a] + L[b]))
          for (let i = 0; i < T[a].length; i++)
            for (let j = a === b ? i + 1 : 0; j < T[b].length; j++) {
              ck(apart(T[a][i], T[b][j]), name);
              checks++;
            }
  for (const [n, ws] of end)
    for (let i = 0; i < ws.length; i++)
      for (let j = i + 1; j < ws.length; j++) {
        ck(apart(ws[i], ws[j]), n);
        checks++;
      }
  const sum = (ws, w) =>
      ws.reduce((t, x) => t + x.reduce((p, c) => p * w[c], 1n), 0n),
    D = 10n ** 15n;
  const fit = (n, p, N) => {
    const r = N * D ** BigInt(p);
    let lo = 0n,
      hi = n * D;
    while (hi - lo > 1n) {
      const m = (hi + lo) / 2n;
      if (m ** BigInt(p) <= r) lo = m;
      else hi = m;
    }
    ck((lo + 1n) ** BigInt(p) > r, "floor");
    return lo;
  };
  const out = [];
  for (const n0 of ns) {
    const n = BigInt(n0),
      k = (n - 1n) / 8n,
      m = 4n * k * k + k / 2n,
      u = n * n,
      base = [(m - 1n) * u, (m - 2n) * u, u, u, u, u, u];
    const by = new Map();
    let tested = 0;
    const visit = (seq, p, w) => {
      for (const [c, ws] of end) {
        const N = sum(ws, w);
        const z = by.get(p);
        if (!z || z.N < N) by.set(p, { seq, c, N, p });
        tested++;
      }
      for (const [t, a, T] of tab)
        if (p * a <= maxP)
          visit(
            [...seq, t],
            p * a,
            T.map((ws) => sum(ws, w)),
          );
    };
    visit([], 16, base);
    let records = [...by.values()]
      .sort((a, b) => a.p - b.p)
      .map((x) => ({ ...x, d: fit(n, x.p, x.N) })); // Compare roots exactly. Cancelling the gcd keeps exponents small.
    const gcd = (a, b) => (b ? gcd(b, a % b) : a);
    const best = records.reduce((a, b) => {
      const g = gcd(a.p, b.p);
      return a.N ** BigInt(b.p / g) >= b.N ** BigInt(a.p / g) ? a : b;
    });
    out.push({
      n: n0,
      best: { ...best, N: best.N.toString(), d: String(best.d) },
      tested,
      records: records
        .filter((x) => [144, 432, 864, 1296, 1728, 3888].includes(x.p))
        .map((x) => [x.p, x.seq, x.c, String(x.d)]),
    });
  }
  return { checks, out };
};

const result = check(source, [25, 41, 57, 73], 3888);
const controls = {};
for (const [name, kind, re] of [
  ["tblT2a", "T2a", /\bmk2 +\.[BNADOHV] +\.[BNADOHV]/g],
  [
    "codeC4b",
    "C4b",
    /\bmk4 +\.[BNADOHV] +\.[BNADOHV] +\.[BNADOHV] +\.[BNADOHV]/g,
  ],
]) {
  const start = source.indexOf("def " + name + " :"),
    end = source.indexOf("\n\n", start);
  let block = source.slice(start, end);
  const [u, v] = [...block.matchAll(re)];
  if (!u || !v || u[0] === v[0]) throw Error("missing control input");
  block = block.slice(0, v.index) + u[0] + block.slice(v.index + v[0].length);
  try {
    check(source.slice(0, start) + block + source.slice(end), [], 3888);
    throw Error("accepted mutation");
  } catch (e) {
    if (e.message !== kind) throw e;
    controls[kind] = "rejected";
  }
}
if (result.checks !== 4493 || result.out.some((x) => x.tested !== 1224))
  throw Error("wrong coverage");
// The exact targets are independent of how an overall search tie is broken.
const required = [
  [25, 144, "T3c T3c", "12344900235675682"],
  [41, 432, "T3c T3c T3c", "20356925009821411"],
  [57, 864, "T2a T3c T3c T3c", "28362066152175756"],
  [73, 1728, "T2a T2a T3c T3c T3c", "36364949330019131"],
];
for (const [n, p, seq, d] of required) {
  const row = result.out.find((x) => x.n === n).records.find((x) => x[0] === p);
  if (!row || row[1].join(" ") !== seq || row[2] !== "C4b" || row[3] !== d)
    throw Error("unexpected fixed-power result at C" + n);
}
console.log(JSON.stringify({ ...result, controls }, null, 2));
