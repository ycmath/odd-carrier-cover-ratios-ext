# CAR-O03 Companion Release 25: Higher-Degree Quotient Certificates, Exceptional Cyclic Orbits, and Structural Obstructions

**Author:** Won Chul Yang — Independent Researcher ([wcy0969@gmail.com](mailto:wcy0969@gmail.com), ORCID: [`0009-0004-6447-2688`](https://orcid.org/0009-0004-6447-2688))
**Version:** `1.0.0` (`2026-12-16`) — Companion Release 25 of the Dual-Rail Carrier Program (Releases 22–24 address separate questions).
**Repository:** [`ycmath/odd-carrier-cover-ratios-ext`](https://github.com/ycmath/odd-carrier-cover-ratios-ext)
**Continuation of:** Release 21 `v1.0.1` ([`ycmath/odd-carrier-cover-ratios`](https://github.com/ycmath/odd-carrier-cover-ratios), commit `0196f6b`, Zenodo Version DOI [`10.5281/zenodo.25284190`](https://doi.org/10.5281/zenodo.25284190); Concept DOI [`10.5281/zenodo.25221839`](https://doi.org/10.5281/zenodo.25221839); superseding `v1.0.0` [`10.5281/zenodo.25221840`](https://doi.org/10.5281/zenodo.25221840)), continuing Release 20 ([`odd-carrier-all-strata-assembly`](https://github.com/ycmath/odd-carrier-all-strata-assembly/tree/0bea9a9), commit `0bea9a9`, expanded Section-6 edition: DOI pending Zenodo mint; prior `v1.0.0` `R-#15` snapshot archived at version DOI [`10.5281/zenodo.25179277`](https://doi.org/10.5281/zenodo.25179277), concept DOI [`10.5281/zenodo.25179276`](https://doi.org/10.5281/zenodo.25179276)), `R-#13` ([`10.5281/zenodo.21887403`](https://doi.org/10.5281/zenodo.21887403)), and `R-#14` ([`10.5281/zenodo.22069704`](https://doi.org/10.5281/zenodo.22069704)).

---

## Mathematical Overview

On the odd flat carrier $M_k$ ($|M_k| = 2k + 3$, $2k + 1$ atoms), coordinates $(n, k)$ correspond to the set $O_{k,n}$ of constant-free $n$-ary operations preserving the base relation, whose exact cardinality factors as $|O_{k,n}| = F(k, n)\, Z_{\mathrm{Cover}_n}(w)$ with block weight

$$A(k, m) = \prod_{b=1}^{\min(k, m)} (2b + 1)^{S(m, b)\, 2^{m - b}}, \qquad e_{(k)} = A(k, n - 1).$$

Keeping all five counting quantities strictly distinct—signature-layer count $|L(n, k)| = e_{(k)}^{n - 1}(e_{(k)} + 2n)$, fiber numerator $\mathrm{fiber}_n(k)$, clone cardinality $|O_{k,n}|$, full modulus $M(n, k) = e_{(k)} + 2n$, and reduced odd coprime modulus $M'(n, k) = M(n, k) / \gcd(M(n, k), 2n)$—the diffuse cover-ratio non-integrality problem (`CAR-O03`) asks whether

$$D_n(k) = \frac{\mathrm{fiber}_n(k)}{|L(n, k)|} \notin \mathbb{Z} \quad \Longleftrightarrow \quad M'(n, k) \nmid \Delta(n, k) \qquad (\forall\, n \ge 4,\ k \ge 1),$$

where $\Delta(n, k) = d_{\mathrm{inact}}(n, k) - d_{\mathrm{act}}(n, k)$.

### Provenance Note on the $K_7$ Erratum

The $K_7$ containment-inversion erratum (`1,254` exact subcases with labeled mass `2,350,602 + 1`, replacing the inverted `1,059` subcases with labeled mass `2,097,741 + 1` on $s \in \{1..5\}$) and the official re-certification of $D_{12}(k) \notin \mathbb{Z}$ for all $k \ge 11$ were already published in **Release 21 `v1.0.1`** ([`10.5281/zenodo.25284190`](https://doi.org/10.5281/zenodo.25284190)). This repository archives the supporting cross-version consistency replay for `k = 11` (`data/results_n12_k7_to_k10.json`; note that `src/n12_k7_to_k10_ntt.rs` shares approximately `93.1%` of source lines with the Release 21 engine, so implementation independence rests on the separate Python ground-set checks and the independent $p = 5$ red-sum reconstruction rather than on the `k = 11` replay itself), the exact non-cancellation proof across all differing monomials ($p \in \{3, 11, 13\}$ corrupted; $p \in \{5, 7\}$ identically zero), literal full-ground-set cross-checks at five evaluation points modulo $(2^{61} - 1)$ on `[12]` (`K_7 + d`, $d = 0..4$ at cap `15`, and `K_7 + 5` at its actual production cap `19`) and on `[11]` (`K_7 + d`, $d = 0..4$ at $s = 0$ cap `12` and actual $s = 1$ caps `75, 65, 55, 46, 36`; `K_7 + 5` at its actual production caps `17` and `27`; `K_8` and `K_8 - e` at their actual production caps), and the programmatic clearance showing Release 21's $D_{11}(k) \notin \mathbb{Z}$ ($k \ge 5$) theorem is unaffected (`data/results_combinatorial_crosschecks.json`). Full unpruned equality between `compute_k7_shared_poly` and `process_n12_r3_k7_plus_d(d = 0, 1)` across all `1,254` subcases is verified by the Rust self-test at `src/n12_k6_ntt.rs:3580-3589` (recorded in `data/results_n12_k6.json`), while `src/verify_combinatorial_crosschecks.py` verifies the capped (`max_e8 = 15`) full comparison plus the unpruned `210`-subcase build for $Y_7$ and $s \in \{1..7\}$.

### Verified Results in Companion Release 25

Companion Release 25 proves **seven newly resolved finite pairs**—`(11, 4)`, `(12, 2)`, and `(12, 6..10)`—cutting the unresolved $n \le 12$ finite frontier from `16` pairs to **`9`** pairs, together with general structural theorems and a new infinite density theorem:

1. **Theorem 1 — Generalized Degree-$d$ & Degree-Independent Shifted-Fraction Criteria:**
   For $S = (c + B) q$ with $1 \le q \le q_{\max}$, $\gcd(c, B) = 1$, $d \ge 2$, and $T \mid B^d$ ($\gcd(c, T) = 1$), multiplying by $P_d(c, B) = \sum_{j=0}^{d-1} (-1)^j c^{d-1-j} B^j$ eliminates $B^d q$ modulo $T$. Here $S = S_{\mathrm{big}} + S_{\mathrm{small}} + S_{\mathrm{omitted}}$ with $T \mid S_{\mathrm{omitted}}$, and $S_{\mathrm{small}}$ aggregates the remaining non-omitted small star classes together with the triangle sector ($F_2 = K_3$) when applicable and subtracts the normalized active term $\tilde{d}_{\mathrm{act}}$. With explicit signed-sum guard
   $$c^d q_{\max} + c^{d-1} |S_{\mathrm{small}}| < 2^{-1000} T$$
   (implied strictly for odd $T$ by $\ge 1{,}001$-bit integer separation per term), certifying $\mathrm{frac}(R_{\mathrm{trunc}} / T) \in (2^{-1000}, 1 - 2^{-1000})$ on a `1024`-bit dyadic CRT grid excludes every integer $q \in [1, q_{\max}]$. Supports hybrid-degree local exponents $d_p = \lceil e_p / v_p(B) \rceil$ glued by CRT; $q_{0,\mathrm{trunc}} = (c^d)^{-1} R_{\mathrm{trunc}} \bmod T$ serves strictly as a diagnostic checksum. Includes the explicit signed-tail counterexample ($R_{\mathrm{trunc}} = 6$) showing why the sum bound cannot be replaced by separate $2^{-1000} T$ bounds.
   - **Proposition 2.5 — Degree-independent shifted-fraction criterion:** Whenever $\gcd(M', T) = 1$ (no requirement $T \mid B^d$), setting $L = T / \gcd(B, T)$ and choosing $Z \equiv S \pmod L$ gives $R \equiv S_{\mathrm{big}} - B (M')^{-1} Z \equiv c q - S_{\mathrm{small}} \pmod T$, eliminating higher red levels and the $c^{d-1}$ multiplier on the exclusion interval $[c q_{\min} - \sigma_+,\; c q_{\max} - \sigma_-] \pmod T$ (at the cost of a modular inversion modulo $L$). When $T \mid B^d$, $R_{\mathrm{trunc}} \equiv c^{d-1} R \pmod T$. Verified across `3,600` randomized admissible cases (`3,000` with $T \mid B^d$ for $d = 2..7$ plus `600` general coprime $T$) and the strict interval-improvement example $c = 8, B = 9, T = 81, S = 35, q \in [1, 3]$ ($R = 26 \notin [8, 24]$, whereas $R_{\mathrm{trunc}} = 46 \equiv 127 \in [64, 192] \pmod{81}$; `data/results_r25_sharp_bounds.json`).

2. **Theorem 2 — $D_{11}(4) \notin \mathbb{Z}$ (Closing $n = 11$ for All $k \ge 4$):**
   Applies Theorem 1 with $c = 22$, $d = 4$, $B = A(4, 10)$, $M'(11, 4) = 22 + B$, and nested hybrid-degree moduli $T_1 \mid T_2 \mid B^4$ over $\{3, 5, 7\}$ (local degrees `(2, 4, 2)`):
   - $T_2 = 3^{5507900} \cdot 5^{424500} \cdot 7^{2360600}$, $T_1 = 3^{5507000} \cdot 5^{424000} \cdot 7^{2360000}$.
   - Complete sector/class partition over `127` star classes: `0` omitted, `16` BIG classes (`187,011` orbits: `59,963` at $r = 0$, `126,833` at $r = 1$, `215` at $r = 2$ including `8` $K_7$-containing orbits), `111` SMALL classes (with $S_{\mathrm{small}}$ including $F_2 = K_3$ and subtracting $\tilde{d}_{\mathrm{act}}$; max small class `(1, 15)` at `16,307,723` bits, $22^3 |S_{\mathrm{small}}| \le 2^{16307745}$), and `52 / 12 / 1` conservatively retained RED candidate classes for $j = 1, 2, 3$ (`457` orbits; defined by the conservative `min_vp_safe` retention test). For `11` level-one candidates (`(2, 1..3)`, `(3, 5..8)`, `(4, 9..12)`) and `3` level-two candidates (`(6, 1..3)`), the scaled product $B^j S_{\mathrm{class}}$ vanishes modulo $T_2$ once full common $a_4, a_5$ factors are restored—the classes themselves stay positive below $T_2$, and retaining zero-mod-$T_2$ products $B^j S_{\mathrm{class}}$ preserves hypothesis (H2).
   - True lower-modulus safety margins: **`+30,469` bits** (tail, $T_1$) and **`+77,398` bits** ($q$-side, $T_1$); under $T_2$, **`+34,741` bits** (tail) and **`+81,670` bits** ($q$-side). Diagnostic $q_{0,\mathrm{trunc}} \bmod (10^9 + 7) = 591553361$ ($T_2$, `+81,687`b) and `531715129` ($T_1$, `+77,414`b). Certificate: `data/results_n11_k4.json`.

3. **Theorem 3 — $D_{12}(6..10) \notin \mathbb{Z}$ (Closing $n = 12$ for All $k \ge 6$):**
   Applies degree-`2` two-sided shifted-fraction exclusion $(8 - E) S = (64 - E^2) q$ ($E = A(k, 11)/3$, $M'(12, k) = E + 8$) with exact dual-modulus channel consistency $T_*' \mid T_* \mid E^2$ over $\{3, 5, 7, 11, 13\}$ (local degrees `(2, 2, 2, 1, 1)`), explicit-complement `S_small` tails (subtracting $\tilde{d}_{\mathrm{act}}$; the triangle sector is absorbed in $S_{\mathrm{omitted}}$), and the exact `1,254`-subcase $K_7$ evaluator (`109,177` BIG orbits across `16` BIG classes for $k = 6$; `32,627` BIG orbits across `10` BIG classes for $k = 7..11$, plus the exact `14`-member RED set):

   | Pair $(n, k)$ | Status | $T_*$ / $T_*'$ true $q$-side margin (bits) | $T_*$ / $T_*'$ true tail margin (bits) | $q_{0,\mathrm{trunc}} \bmod (10^9+7)$ ($T_*$ / $T_*'$) |
   | :---: | :---: | :---: | :---: | :---: |
   | `(12, 6)` | **New closure** | `+14,129` / `+8,206` | `+733,415` / `+727,492` | `668064931` / `389643751` |
   | `(12, 7)` | **New closure** | `+367,452` / `+355,004` | `+140,136` / `+127,688` | `838288367` / `737119107` |
   | `(12, 8)` | **New closure** | `+604,177` / `+591,729` | `+26,496` / `+14,048` | `660673973` / `363501905` |
   | `(12, 9)` | **New closure** | `+619,363` / `+606,915` | `+23,009` / `+10,561` | `189171683` / `569889225` |
   | `(12, 10)` | **New closure** | `+619,798` / `+607,350` | `+22,969` / `+10,521` | `460468575` / `433375358` |
   | `(12, 11)` | Cross-version consistency replay (R21 `v1.0.1`) | `+619,803` / `+607,355` | `+22,969` / `+10,521` | `342914800` / `960231448` |

   Certificates: `data/results_n12_k6.json`, `data/results_n12_k7_to_k10.json`. (The row for `(12, 11)` also confirms identical `s_big` across all 5 channels between `k = 10` and `k = 11`.) Independently, `src/verify_r25_sharp_bounds.py` directly reconstructs the nested $p = 5$ red-sum slices for `(11, 4)` ($j = 2, 3$ on $T_2, T_1$) and `(12, 6)` ($j = 1$ on $T_*, T_*'$) from labeled residual graphs, matching **`18/18`** frozen three-modulus checksums.

4. **Theorem 4 — $D_{12}(2) \notin \mathbb{Z}$ via 11-Cycle Orbit Reduction (with Lemma 3.2):**
   Uses $a_{11} + 24 \equiv 33 \pmod{121}$ with $\gcd(a_{11}, 24) = 3$ (so $v_{11}(M'(12, 2)) = 1$), vanishing weights $w_2 = w_6 = w_{10} = 0 \pmod{11}$, the complementary-layer cancellation $a_7 + w_5 = 9 + 2 \equiv 0 \pmod{11}$ (Lemma 3.2, reducing eligible layer-5 choices outside the upper shadow of $A$ to $I(G_A, -1)$), and $d_{\mathrm{act}}(12, 2) \equiv 4 \pmod{11}$ on $\mathbb{Z}_{11} \sqcup \{\infty\}$ (orbit counts all/self-intersecting: `20/5`, `45/25`, `72/67`). Two independent methods in `src/verify_n12_k2_mod11.py` both yield $d_{\mathrm{inact}}(12, 2) \equiv 3 \pmod{11}$: Method A (`1,048,576` $\infty$-only lower configurations [`955,908` nonzero, sum `6`] plus `10` avoiding-$\infty$ [`10` nonzero, sum `8`], `16,504` memoized graph states) and Method B (centered-orbit cancellation across the `30` centered 5-orbits, `775,427` compatible avoiding-$\infty$ subsets, $|K| = 0..12$ residues `3, 0, 8, 4, 3, 5, 2, 10, 8, 7, 7, 5, 7`), giving $\Delta(12, 2) \equiv 10 \pmod{11}$ and $D_{12}(2) \notin \mathbb{Z}$, together with literal brute-force toy checks on `(4, 3)`, `(6, 5)`, and `(5, 5)`. Certificate: `data/results_n12_k2_mod11.json`.

5. **Theorem 5(A), (B), and (C) — Shadow-Duality IE & Sharp `(10, 1)`, `(10, 2)` Obstructions:**
   - **Theorem 5(A):** Shadow-duality inclusion-exclusion repaired with explicit Möbius kernel correction over nonempty kernels $K$, plus down-set IE over maximal intersecting families.
   - **Theorem 5(B) (`(10, 1)`):** Sharpened from the baseline $|F_4| \ge 63$ bound to the **exact sharp thresholds** relative to $Q = \lfloor 2 \cdot 3^{6144} t_5^{126} / (3^{256} + 20) \rfloor$ (`12,655` bits, bracketed without materializing $3^{256}$): universal survival holds **if and only if $i \ge 8$** for two-channel moduli $T = 3^{e_3} t_5^{e_t} > Q$ ($\kappa_6(8) = 26$, $J(8, 26)$ `12,628` bits $< Q < J(7, 42)$), and **if and only if $i \ge 10$** for *arbitrary* moduli $T > Q$ regardless of prime factors ($\kappa_6(10) = 33$, $\lfloor Q / F(10, 33) \rfloor = 399$, $\lfloor F(9, 54) / Q \rfloor = 336$, $\gcd(F(i, h), M'(10, 1)) = 1$). Also preserves shadow minima `(6, 11, 15, 18)` for `i = 1..4`, `13,060`-bit $W_0 = 3^{6144} t_5^{126}$, $\gcd(M'(10, 1), 2 \cdot 3^{16} - 1) = 1$, and `406`-bit $M'(10, 1)$.
   - **Theorem 5(C) (`(10, 2)`):** Under the grouped valuation convention ($c_s$ counting minimal generators and $f_s$ counting free $s$-supersets summed via $a_s^{f_s}$, e.g. `18,012` grouped vs. `18,768` ungrouped 5-adic loss on the 6-triple witness), the baseline mixed modulus $T_{\mathrm{new}} = 3^{5712} \cdot 5^{171426}$ ($D_{\mathrm{LOG}} = 10^5$ lower bracket $\log_2 T_{\mathrm{new}} \ge 407{,}090.74944$; high-precision `Decimal` $\log_2 T_{\mathrm{new}} \approx 407{,}092.1514$, differing by $1.402$ bits from the conservative $10^5$ integer bracket, giving margin $+4.71$ bits rounded down over exact $q_{\max,\mathrm{tight}} \approx 2^{407{,}087.4349}$ vs. $+2.28$ bits for Release 21's $5^{175324}$) strictly dominates $3^{5472} \cdot 5^{171590}$ via a `3,256`-tuple bounded relaxation scan (`0` witnesses), collapses the 3-channel star IE to `4` weighted cases, and gives 5-adic cutoff `15,966` (versus `12,068` for $5^{175324}$ and `15,802` for $3^{5472} \cdot 5^{171590}$). We further establish the **strictly stronger direct modulus** $T_{\mathrm{direct}} = 3^{6000} \cdot 5^{171228}$ (cutoff **`16,164`**; exact reduced integer-power proof $T_{\mathrm{direct}} > q_{\max,\mathrm{tight}}(10, 2) > 3^{6000} \cdot 5^{171227}$, $\log_2 T_{\mathrm{direct}} \approx 407{,}088.8788357$ vs. $\log_2 q_{\max,\mathrm{tight}} \approx 407{,}087.4348685$), proved via $L_5 - \frac{15}{2} V = 1536 r + 256 u + 32 f$, Kruskal–Katona maximum `120 < 152` over $u + 6r \le 57$, $u \ge \kappa_7(r)$, and explicit 63-member strictness witness (`i = 63, h = 126, v_3 = 6144, L_5 = 16,128`: full 4-set star of `84` minus `21` containing a fixed second point), noting the 3-channel dual-star cost tradeoff. Also confirms the $D_{\mathrm{LOG}} = 10^6$ bracket for `76,192`-bit $M'(10, 2)$ ($\log_2 \approx 76{,}191.161489$; $[76{,}191.158264,\; 76{,}191.191159]$ for $3^{256} 5^{32639}$, rounding outward to `76,191.192`). Artifacts: `data/results_frontier_audit_and_theorems.json`, `data/results_frontier_v2_sharpenings.json`, `data/results_r25_sharp_bounds.json`.

6. **Theorem 6 — Subgroup Completeness Theorem:**
   Over any commutative ring and any $S$-invariant submodule $W$, the stabilizer $G_L = \{g \in \langle S \rangle : (g - I) L \in W\}$ is a subgroup of $\langle S \rangle$, so shift membership depends solely on $\langle S^t \rangle = \langle S^{\gcd(t, \mathrm{ord}(S))} \rangle$. Verified together with both failure counterexamples when the hypotheses are dropped (`data/results_parity_adjudication_repro.json`), plus the exact Vandermonde shift order $\mathrm{ord}(I + \delta) = 2^{a + \lfloor \log_2(h - 1) \rfloor}$ on $(\mathbb{Z} / 2^a \mathbb{Z})^h$ for $h \ge 2$ (e.g. `64` at $a = 4, h = 5$, with $16 \mid \binom{64}{j}$ for $1 \le j \le 4$; `data/results_r25_sharp_bounds.json`).

7. **Theorem 7 — Exceptional Cyclic Orbits at $p = 17$ (Density `16/289`):**
   Removes the $h_{\min}^2 < p$ restriction of Release 21's $r = 1$ shift theorem at $p = 17, h_{\min} = 5$. Classifies all `364` cyclic translation orbits of 5-subsets of $\mathbb{Z}_{17}$ (`48` self-intersecting, `0` cross-intersecting distinct pairs, `0` compatible $j$-subsets for $j \in \{1..4\}$), proving
   $$\Delta(8 + 17t, k) \equiv \alpha_k(t) + 48 t\, w_5 \pmod{17} \qquad (k \in \{2, 3\},\; t \ge 1)$$
   with `224`-term polynomial $P_8$, minimal periods $P_2 = 4$ (slope `6`) and $P_3 = 32$ (slope `15`), and $n = 25$ residues `10` ($k = 2$) and `2` ($k = 3$). Because $17 \nmid P_k$ and the slope is nonzero, **16 of every 17 lifts** modulo $17 P_k$ are nonzero, yielding density **`16/289`** among all arities for each of $k \in \{2, 3\}$—in particular $D_{25 + 1156j}(2) \notin \mathbb{Z}$ and $D_{25 + 9248j}(3) \notin \mathbb{Z}$ for all $j \ge 0$ (`data/results_p17_exceptional_orbits.json`, `27/27` checks).

8. **Verified `(12, 5)` Degree-4 Blueprint (Roadmap Only — Not a Certificate):**
   Records and verifies the feasibility blueprint `e = (50953534, 2095000, 15743023, 14298488)` over $\{3, 5, 7, 11\}$ (local degrees `(2, 4, 3, 1)`, `21` BIG classes, `1,003,175` unlabeled graph orbits, RED counts `66 / 19 / 2`, max small-class `(1, 12)` upper bound `179,077,972` bits, `+204,505`-bit tail margin, `+6,774`-bit lower-modulus $q$-side margin) together with the `d3_7cnt == 35` / `d4_7cnt == 35` shortcut warning at $d = 4$. **No modular residues have been computed for `(12, 5)`; it remains open.**

### Honest Open Remainder

- **Finite pairs ($n \le 12$, `9` remaining):** `(10, 1)`, `(10, 2)`, `(11, 1..3)`, `(12, 1)`, and `(12, 3..5)` (with `(12, 5)` holding a verified roadmap blueprint only).
- **Higher arities & general problem:** All $n \ge 13$ (outside infinite shift/exceptional-orbit families) and the general conjecture for all $(n, k)$.

---

## Repository Layout

```text
odd-carrier-cover-ratios-ext/
├── .gitattributes                                  # LF endings for text files, binary for PDF
├── .gitignore
├── .zenodo.json
├── CITATION.cff
├── LICENSE                                         # Apache-2.0 (code & data)
├── LICENSE-text                                    # CC BY 4.0 (manuscript & prose)
├── README.md
├── src/
│   ├── n11_k4_ntt.rs                               # Zero-crate Rust 3-prime Montgomery NTT (D_{11}(4))
│   ├── n12_k6_ntt.rs                               # Zero-crate Rust 3-prime Montgomery NTT (D_{12}(6))
│   ├── n12_k7_to_k10_ntt.rs                        # Zero-crate Rust 3-prime Montgomery NTT (D_{12}(7..11))
│   ├── prove_n11_k4.py                             # D_{11}(4) degree-4 driver (--out, optional --r21-dir)
│   ├── prove_n12_k6.py                             # D_{12}(6) degree-2 driver (--out)
│   ├── prove_n12_k7_to_k10.py                      # D_{12}(7..11) multi-k driver (--out, --check-archived)
│   ├── audit_frontier_and_theorems.py              # 19-pair feasibility matrix & structural identities (--out)
│   ├── verify_p17_exceptional_orbits.py            # Theorem 7 (p = 17, 364 orbits, density 16/289) (--out)
│   ├── verify_combinatorial_crosschecks.py         # K_7 duality, [12]/[11] ground-set checks (--out, --r21-dir)
│   ├── verify_frontier_v2_sharpenings.py           # Theorem 5(A)/(B)/(C) & (12, 5) blueprint (--out)
│   ├── verify_n12_k2_mod11.py                      # Theorem 4 (D_{12}(2) not in Z) 11-cycle verifier (--out)
│   ├── verify_parity_adjudication.py               # Theorem 1, partitions, Theorem 6, dyadic distances (--out)
│   └── verify_r25_sharp_bounds.py                  # Degree-indep. criterion, sharp bounds, p=5 red check (--out)
├── data/
│   ├── data_manifest_sha256.json                   # SHA-256 manifest (10 JSONs, 3 Rust sources, 10 Python scripts)
│   ├── results_n11_k4.json
│   ├── results_n12_k2_mod11.json
│   ├── results_n12_k6.json
│   ├── results_n12_k7_to_k10.json
│   ├── results_frontier_audit_and_theorems.json
│   ├── results_p17_exceptional_orbits.json
│   ├── results_combinatorial_crosschecks.json
│   ├── results_frontier_v2_sharpenings.json
│   ├── results_parity_adjudication_repro.json
│   └── results_r25_sharp_bounds.json
├── verification/
│   ├── verify_release25_gate.py                    # Pure-stdlib independent verifier (0 imports from src/)
│   └── test_release25_gate.py                      # Standalone pytest release gate (with negative mutations)
└── paper/                                          # LaTeX manuscript & deterministic PDF build
```

---

## Verification Discipline, Non-Materialization & Trust Boundaries

### Isolated-Block Non-Materialization vs. Folded Channel Sizes

- **Isolated-block non-materialization holds strictly everywhere (`0 <= m <= 8`):** Neither Python nor Rust ever constructs an exact unreduced integer $A(k, m)$ (or $A(k, m)/p$) for any $m \ge 9$, including $A(1, 9) = 3^{256}$ (every divisibility test uses modular exponentiation `pow(3, 256, mod)`). Exact-block helpers in `src/` enforce `0 <= m <= 8` unconditionally with `ValueError` (active even under `python -O`).
- **Folded prime-power NTT channel sizes:** Individual folded prime-power moduli inside the Rust NTT engines can exceed $\lfloor \log_2 A(k, 9) \rfloor$ without materializing $A(k, 9)$: specifically, at $(11, 4)$ RED class `(8, 1)`, $p = 7$ operates modulo $7^{725764}$ (exact $\lfloor \log_2 7^{725764} \rfloor = 2{,}037{,}477$, bit length $2{,}037{,}478$; $D_{\mathrm{LOG}} = 10^5$ bracket $[2{,}037{,}473,\; 2{,}037{,}481]$), which exceeds $A(4, 9)$ (exact $\lfloor \log_2 A(4, 9) \rfloor = 1{,}407{,}867$; $D_{\mathrm{LOG}} = 10^5$ bracket $[1{,}407{,}865,\; 1{,}407{,}873]$, yielding the rigorous lower-vs-upper bound comparison $2{,}037{,}473 > 1{,}407{,}873$); and at $(12, 6)$ BIG class `(3, 20)`, $p = 3$ operates modulo $3^{3154174}$ (exact $\lfloor \log_2 3^{3154174} \rfloor = 4{,}999{,}247$, bit length $4{,}999{,}248$; $D_{\mathrm{LOG}} = 10^5$ bracket $[4{,}999{,}239,\; 4{,}999{,}272]$), which exceeds $A(6, 9)$ (exact $\lfloor \log_2 A(6, 9) \rfloor = 1{,}870{,}942$; $D_{\mathrm{LOG}} = 10^5$ bracket $[1{,}870{,}939,\; 1{,}870{,}949]$, yielding $4{,}999{,}239 > 1{,}870{,}949$). (In frozen `data/results_parity_adjudication_repro.json`, the legacy keys `floor_log2_A_4_9 = 1407865` and `floor_log2_A_6_9 = 1870939` store the conservative $D_{\mathrm{LOG}} = 10^5$ lower bounds, not exact floors.) Isolated-block non-materialization applies to isolated blocks $A(k, m)$, not to folded channel-modulus widths.

### Certificate Replay Trust Boundary

`verification/verify_release25_gate.py` uses **pure Python stdlib only** and performs **zero imports from `src/`**. It enforces all 10 independent gates: SHA-256 manifest bindings (`23` entries), all Gate 1a bit bounds and explicit-complement `S_small` tails at both $D_{\mathrm{LOG}} = 100{,}000$ and $150{,}000$, exact `14`-member $n = 12$ RED sets plus (H2) annihilation on every excluded class for every $k \in \{6..11\}$, all `14` dyadic `1024`-bit brackets (exact CRT grid width $h - \ell = s$, i.e. `3` for `(11, 4)` and `5` for `(12, 6..11)`, with strict interval intersection), endpoint bindings, exact `1024`-bit $c^d \mathrm{frac}(q_{0,\mathrm{trunc}} / T) = k_T + \mathrm{frac}(R_{\mathrm{trunc}} / T)$ consistency, Theorem 1 signed-sum guards, canonical checksum ranges ($0 \le \mathrm{ck} < m$) across all `66` three-modulus channel checksums (`10^9 + 7`, `2^61 - 1`, `998244353`), literal `[12]` `K_7` checks (`s in {1..5}`, `2,350,602 + 1`), Theorems 5–7 (with Gate 7 evaluating the frozen `224`-term $P_8$ polynomial stored in `data/results_p17_exceptional_orbits.json`, which is regenerated from scratch by `src/verify_p17_exceptional_orbits.py`), Theorem 4 (`D_{12}(2)` orbit reduction), sharp `(10, 1)`/`(10, 2)` bounds, `18/18` independent $p = 5$ red-sum checksum bindings, Vandermonde shift orders, `python -O` rejection on all `10` `src/*.py` scripts, exact `.zenodo.json` related-identifier 4-tuples, exact `CITATION.cff` DOI-to-version bindings, and zero-exemption hygiene scans (LF-only `0` CR, zero caches/binaries, zero host-path leaks, zero AI vendor/model substrings, Homonym Firewall, and fail-closed `pdftotext` text-layer plus `pdfinfo` metadata scanning of `paper/paper.pdf` under `--require-pdf`). Because full multi-megabyte prime-power NTT channel residues are not serialized to JSON, independent bit-for-bit reconstruction of those residues from scratch requires running the three Rust proof drivers (`src/prove_n11_k4.py`, `src/prove_n12_k6.py`, `src/prove_n12_k7_to_k10.py`).

### Rust Source Provenance & Release-Mode `usize` Wrapping Note

All three Rust engines are copied **100% byte-identical** to preserve exact `rust_source_sha256` provenance with the frozen JSON certificates:

- `src/n11_k4_ntt.rs`: `e814ad5621a5c83615c1e49b713155b7a4067553460a7d89a2fefee9a60363c1`
- `src/n12_k6_ntt.rs`: `5c7a0104f8a70ab220529516d6fe5112bb04456c03f544551e548fae77a0746a`
- `src/n12_k7_to_k10_ntt.rs`: `b75a11ab863481e0f1bd59b95fc2a6e9db8951f1eab19a0344e078ab7ce3b940`

All three compile cleanly with `rustc -O` (`0` warnings) strictly into a private per-run temporary directory (cleaned up automatically on exit, never reusing an existing executable by filename alone). Note a benign boundary-class unsigned arithmetic idiom:
- In `src/n12_k6_ntt.rs` (`v_p_rm` line 2298, `eval_class_inner_mod` line 2496) and `src/n12_k7_to_k10_ntt.rs` (`v_p_rm` line 2511, `eval_class_inner_mod` line 2709), `let mr = (11 - r) * (10 - r) / 2;` is evaluated at RED boundary class `(r, m) = (11, 0)`. Under `rustc -O` (release mode), `(10usize).wrapping_sub(11) == usize::MAX` and `0 * usize::MAX / 2 == 0`, yielding the exact mathematical value `0`.
- Likewise, in `src/n11_k4_ntt.rs` (`class_min_vp_11` line 3041, `eval_class_inner_mod_11` line 3233, and `eval_monomap_small` — starts line 3545 — at line 3563), `let t = 10 - r; let mr = t * (t - 1) / 2;` is evaluated at RED boundary class `(r, m) = (10, 0)`, wrapping `0 - 1` to `usize::MAX` and producing `0 * usize::MAX / 2 == 0` in release mode.

Unoptimized debug builds (with overflow checks enabled) would panic on those boundary classes, so all drivers compile strictly with `rustc -O`. The `.rs` sources are left untouched to preserve byte-exact `rust_source_sha256` provenance with the frozen certificates.

### Clean-Host Portability & Running the Gate

Every script in `src/` defaults its `--out` argument to the system temp directory (`%TEMP%` / `tempfile.gettempdir()`) and enforces an `os.path.samefile` guard (plus resolved-path check) refusing to overwrite locked `data/results_*.json` files or `data/data_manifest_sha256.json` (the two deterministic generators `src/verify_n12_k2_mod11.py` and `src/verify_r25_sharp_bounds.py` write their own frozen output only when `--write-frozen` is explicitly passed). Every script in `src/` rejects optimized Python execution (`python -O`) at entry via `if not __debug__: raise RuntimeError(...)`; the proof drivers (`prove_*.py`) and `verify_p17_exceptional_orbits.py` replace proof-critical `assert` statements with unconditional `_require(...)` checks (and `verify_p17_exceptional_orbits.py` exits with status `1` on `GAP`). External Release 21 cross-checks are strictly opt-in via `--r21-dir <path>` and are skipped cleanly when omitted.

Run the lint check, standalone verification gate, and pytest suite (with zero cache directories):

```bash
ruff check --no-cache .
python -B -X utf8 verification/verify_release25_gate.py --require-pdf
python -B -m pytest -p no:cacheprovider -v verification/test_release25_gate.py
```

---

## Licensing

- **Code, Rust solvers, verification suite, and frozen JSON certificates (`src/`, `data/`, `verification/`):** Licensed under the **Apache License, Version 2.0** ([`LICENSE`](LICENSE)).
- **Manuscript and expository documentation (`paper/`, prose):** Licensed under **Creative Commons Attribution 4.0 International (CC BY 4.0)** ([`LICENSE-text`](LICENSE-text)).
