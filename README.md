# Random Projections Break the Dimension Barrier in the Michael–Simon–Sobolev (1973) Inequality

**Author:** Dave Goel  
**Version:** v1 (`December 22, 2026, 10:29 UTC`)  
**Master record:** https://mathpreprints.org/SDXTM.GZXXL  
**Zenodo DOI (v1):** https://doi.org/10.5281/zenodo.25522576 (latest version: https://doi.org/10.5281/zenodo.25522575)  
**Timestamp proofs:** `timestamps/` (RFC 3161 and OpenTimestamps proofs)

## Abstract

We investigate the sharp Euclidean Michael–Simon–Sobolev inequality for compact smooth immersed $n$-dimensional submanifolds in arbitrary dimension $n \ge 2$ and codimension $m \ge 1$. While the general scalar conjecture for $n \ge 3$ and $m \ge 5$ remains open, we establish four bodies of unconditional theorems and sharp obstructions:

1. **Rank-loss anisotropic tensor inequalities, cylindrical lifts, and universal projection constants (Sections 2–3):** A sharp rank-loss anisotropic tensor inequality in dimension $n = 2$ for all codimensions $m \ge 1$ (extending the sharp square-root Michael–Simon–Sobolev inequality to non-orientable surfaces and characterizing equality with zeros of the weight) and in all dimensions $n \ge 2$ for codimension $m \le 4$; an exact cylindrical lift extending the sharp all-codimension inequality unconditionally to arbitrary compact domains in $`\mathbb{R}^{n-2} \times \Sigma^2`$ with varying weights; and Haar-uniform $(n+4)$-plane projections yielding an unconditional Michael–Simon–Sobolev and tensor inequality across all $n \ge 3$ and $m \ge 5$ (and in separable Hilbert space $`\ell^2`$) with closed-form constants $`\kappa_{n,m} > \kappa_{n,\infty} > e^{-1/2} \approx 0.60653`$ uniform in both dimension and codimension (e.g., $`\kappa_{3,5} \approx 0.98096`$, $`\kappa_{3,\infty} \approx 0.87841`$).
2. **Interior joint stability and the exact 73/74 dimension threshold (Sections 6–7):** Without assuming existence of smooth minimizers, ellipsoidal Fourier blowup and Gaussian comparison exclude every closed smooth weakly convex hypersurface in $`\mathbb{R}^{n+1}`$ ($n \ge 2$), every closed smooth immersion with $`\operatorname{Ric}_\Sigma \ge 0`$ in every finite codimension for $2 \le n \le 73$, and all round spheres, matching our codimension-2 point data for $n \ge 74$, optimal normal-derivative bound $`|\nabla^\perp(H/|H|)|^2 > \frac{1}{2}\varphi(n\varphi - |H|)`$, and exact weight-minimum Hessian ranks.
3. **Polar-free boundary regularity, one-component flat-ball rigidity, and free-boundary spectral rigidity (Sections 4–5):** All-order interior-force flatness at $\partial\Sigma$, one-component flat-ball rigidity ($`C_i > (n-1)(1-p_i)`$ on every boundary component of any non-ball minimum), unconditional free-boundary fold instability across critical catenoids, the critical Möbius band in $`B^4`$, $O(p+1) \times O(q+1)$ hypersurfaces, product/rotational/trigonometric boundary arcs, and narrow spectral bands, plus the all-codimension Morse index bound $`\operatorname{ind}_{\mathrm{FB}}(\Sigma|_{\operatorname{span}(\Sigma)}) \ge n+2`$.
4. **All-codimension spherical-cap convexity and symmetric graph capacity (Sections 8–9):** Strict $(t,q)$-convexity of the flat-cap Neumann potential in all $n \ge 2$ and $-1 < s < 0$ (yielding the sharp all-codimension spherical-cap varifold area bound and flat-section rigidity), unconditional finite convex-partition bounds for conical partitions, thick products, and treewidth at most $n+3$ cuts alongside an explicit $n=3$ degree-4 tree certificate $`18\sqrt{2} > 8\pi`$, and conditional graph capacity $`C_n(B^D) = \omega_n`$ ($n \ge 3$) under limiting first moments and diffuse truncated mean $`o((\log T / \log\log T)^2)`$ (including weak $`L^1`$), together with exact hinge, wall-force, and terminal-aggregation obstructions isolating the remaining $n \ge 3, m \ge 5$ gap.

## Files

- `michael-simon-sobolev-projection-bounds_v1.pdf` — Compiled 96-page manuscript (v1)
- `src/` — Self-contained LaTeX source (`michael-simon-sobolev-projection-bounds_v1.tex`, section files, and `refs.bib`)

## Build

```bash
pdflatex michael-simon-sobolev-projection-bounds_v1.tex
bibtex michael-simon-sobolev-projection-bounds_v1
pdflatex michael-simon-sobolev-projection-bounds_v1.tex
pdflatex michael-simon-sobolev-projection-bounds_v1.tex
```

## Rights

All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 10:31:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981161** (`2026-12-22 10:46:52 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
