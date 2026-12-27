# PAPER_ISSUES.md

Issues found in the published paper (Tshering–Thailert–Ntouyas, AIMS Math. 9(9) 2024, 25849–25878)
while formalizing. Page numbers are the journal page numbers printed on each page; equation numbers
are the paper's. None blocks the formalization; each records a deviation or a fix we make.

## 1. Theorem 4.1 — unproven positivity of the stability constant (p. 25871)
The proof solves a 2×2 linear system for `‖x−u‖`, `‖y−v‖`, producing constants `G1,G2,B1,B2` and a
determinant `D` (p. 25871, the displayed block after eq. (4.3)), then asserts

> "By virtue of condition (3.20), we note that (G1+B1)/D > 0 and (G2+B2)/D > 0."

with no derivation that `D > 0` or that the numerators are positive under (3.20) = `Ξ<1`.

**Our fix (approved):** we do not use `G/B/D`. Because `F(x,y) − (x,y) = Φ(0,0,ν1,ν2)` is linear in
`(ν1,ν2)` and `F` is a `Ξ`-contraction, the standard a-posteriori estimate
`‖p − q‖ ≤ ‖p − F p‖ / (1 − Ξ)` for the fixed point `q` gives
`c_f = (M+W2)/((1−Ξ)Γ(α1+1))`, `c_g = (M+W1)/((1−Ξ)Γ(α2+1))`, manifestly `>0` since `Ξ<1`.
The theorem *statement* (Def. 2.9: ∃ constant vector `c_{f,g} > 0` with `‖(x,y)−(u,v)‖ ≤ c·εᵀ`) is
unchanged; only the value of the constant differs.

## 2. Remark 2.14 vs. Theorem 4.1 — regularity of the perturbation ν (p. 25855 vs. p. 25868)
Remark 2.14 (p. 25855) characterizes solutions of inequality (2.1) via functions
`ν1, ν2 ∈ C([1,e], ℝ)`. The proof of Theorem 4.1 (p. 25868, first lines) instead writes
`ν1, ν2 ∈ C¹([1,e], ℝ)`. The weaker `C` is what the argument actually needs (only `|ν_i| ≤ ε_i` and
integrability are used). **We use `ν ∈ C`.**

## 3. Typos
- p. 25856, Lemma 3.1 / p. 25860 (notation line after (3.14)): "Note that `A ≤ ω` and `B ≤ ω̄`."
  Should be `|A| ≤ ω` and `|B| ≤ ω̄` (λ_i, μ_j are real of arbitrary sign; cf. `ω = Σ|λ_i|…`).
  We prove the `|·|` versions.
- p. 25857, eq. (3.7): the last term reads `1/Γ(α) ∫₁ᵗ h1(s)/s (log(t/s))^{α1−1} ds`; the `Γ(α)`
  should be `Γ(α1)`. Same slip in (3.8) for `α2`. Corrected in (3.9)/(3.10).
- (H2), p. 25860: the variables `u_i, v_i` are reused — once as the two coordinate arguments of
  `f`/`g`, once (implicitly) as the two functions. Harmless; we use distinct names.

## 4. Lemma 3.1 — regularity gap (affects Phase 5 only) (p. 25856–25859)
Lemma 3.1 states "`u, v ∈ C([1,e],ℝ)` are solutions of (3.1) iff (3.2)–(3.3)". As literally stated
this is not correct for merely continuous `u, v`:
- The ⇒ direction applies Theorem 2.6 (p. 25854) to `u`, which requires
  `(ᴴI^{2−γ1}_{1⁺} u) ∈ AC²_δ[1,e]`, not implied by `u ∈ C`.
- The ⇐ direction needs `ᴴD^{α,β}ᴴI^{α}h = h`; for merely continuous `h` with `β>0` this needs
  `ᴴI^{1−β(2−α)}h` to be absolutely continuous.

So the correct statement quantifies over `u,v` (resp. `h1,h2`) in the appropriate AC-type space, not
all of `C`. **This is the Phase 5 function-space question flagged in the task brief.** The existence
(Phase 3) and stability (Phase 4) results are unaffected: they concern only the integral system
(3.2)–(3.3) / the operator `F`, where continuity suffices.

## 5. Theorem 4.2 — Ulam–Hyers–Rassias conclusion is dimensionally inconsistent (p. 25873–25874)
The conclusion `‖(x,y) − (u,v)‖ ≤ ϵ·c_{f,g,φ}·[φ(t)]ᵀ, t ∈ [1,e]` has a NUMBER on the left
(the sup-sum norm) and a FUNCTION of `t` on the right; the proof mixes `‖x−u‖` (sup over `[1,e]`)
with `φ(t)` (pointwise). The constants `E₁,E₂,Q₁,Q₂` are divided by the same determinant `D` as
Theorem 4.1, inheriting the unproven positivity of PAPER_ISSUES #1. Also "for each ϵ > 1" (p. 25874)
should read "ϵ > 0".

**Our fix (approved):** sup-norm formulation using `φᵢ` increasing (`MonotoneOn [1,e]`), so
`sup|νᵢ| ≤ εᵢ φᵢ(e)`, giving the consistent bound `‖p−q‖ ≤ c_f ε₁ φ₁(e) + c_g ε₂ φ₂(e)`
(Def. 2.11 form with `φ(e)` for `φ(t)`). The `ᴴI^α φ ≤ λ_φ φ` part of (H3) is not needed here;
it only serves the paper's inconsistent pointwise bound. `c_f, c_g` are the contraction constants
of PAPER_ISSUES #1, so no `E/Q/D`.

## 6. BVP differential results assume strictly interior orders (affects Phase 5 only)
Our Phase-5 differential results — the headline `exists_unique_solClass` and the Lemma 3.1 bridge
(`lemma31_mp`, `lemma31_mpr_ac`) — carry the hypotheses `0 < βᵢ(2−αᵢ)` and `0 < (2−αᵢ)(1−βᵢ)`,
i.e. `1 < αᵢ < 2` and `0 < βᵢ < 1` (strict). The paper allows the closed ranges `βᵢ ∈ [0,1]`,
`αᵢ ∈ (1,2]` (with `γᵢ = αᵢ + 2βᵢ − αᵢβᵢ ∈ (1,2]`).

**Cause.** The Hilfer–Hadamard derivative we build composes Hadamard integrals of orders
`β(2−α)` and `(2−α)(1−β)`. At `β = 1` (or `α = 2`) the order `(2−α)(1−β)` becomes `0`. In Lean
`hadInt 0 f = Γ(0)⁻¹ ∫… = 0`, because `Real.Gamma 0 = 0` and so `Γ(0)⁻¹ = 0` — the order-0 operator
is the **zero map**, not the identity. Hence at a boundary order `ᴴD^{α,β}` as formalized would not
reduce to the paper's boundary (Caputo–Hadamard-type) operator, and Lemma 3.1 would not hold as
written. We therefore restrict Phase 5 to strictly interior orders, where every order that appears
is positive and `hadInt` behaves as a genuine fractional integral.

**Scope.** Phases 3 (existence & uniqueness, Banach) and 4 (Ulam–Hyers stability and variants) are
**unaffected**: they live entirely in the integral formulation (the operator `F` / factored `Φ`),
which uses only continuity, the Lipschitz data, and `Ξ < 1` — never the derivative. The interiority
hypotheses enter only through the differential ↔ integral bridge (Lemma 3.1), i.e. the Phase-5
statements `lemma31_mp`, `lemma31_mpr_ac`, `exists_unique_solClass`.

**The paper's numerical examples (Section 5, p. 25874–25876).** Checked against these hypotheses:
- **Example 5.1** (illustrates Thm 3.2, Krasnoselskii, "at least one solution"): `α₁ = α₂ = 3/2`,
  `β₁ = 1/4`, `β₂ = 3/4` (so `γ₁ = 13/8`, `γ₂ = 15/8`). Its orders are strictly interior, **but it is
  a boundedness example, not a Lipschitz one**: the paper verifies only `|f| ≤ π/2` and `|g| ≤ e·t`
  (hypothesis (H1) for Krasnoselskii) and never checks the Lipschitz condition (H2); its constant
  `Ξ = k₁(M+W₂) + k₂(M+W₁) ≈ 0.4916` carries **no** Lipschitz term. So Example 5.1's nonlinearities
  are **not covered by any theorem we formalized** — the theorem it satisfies, Thm 3.2, needs
  Schauder/compactness (not in Mathlib) and is left as future work (Phase 6). It is admissible in
  order, but unused by our results.
- **Example 5.2** (illustrates Thm 3.3 Banach uniqueness, and Thm 4.1 / 4.2 stability):
  `α₁ = 5/4`, `β₁ = 1/2` (interior) but `α₂ = 3/2`, **`β₂ = 1`** — the paper lists `γ₂ = 2`
  explicitly, and `(2 − α₂)(1 − β₂) = (1/2)(0) = 0`. The `v`-component sits **exactly on the excluded
  boundary**. So Example 5.2 is **not** covered by `exists_unique_solClass`. It *is* still covered by
  our integral-level results — Banach `exists_unique_fixedPoint` / `exists_unique_solution` and all
  four stability theorems — which never use these interiority hypotheses; only the differential-level
  `exists_unique_solClass` excludes it.

So, of the paper's two worked examples, neither is fully covered by our top differential theorem:
**5.1** is a Krasnoselskii (bounded, non-Lipschitz) example whose theorem, Thm 3.2, we did not
formalize; and **5.2** — the Banach + stability example — uses the boundary value `β₂ = 1` that
`exists_unique_solClass` excludes. Example 5.2 *is* covered by our integral-level existence/uniqueness
(`exists_unique_fixedPoint`/`exists_unique_solution`) and by all four stability theorems, which do not
use the interiority hypotheses; Example 5.1 is covered by none of our results.

**Future work.** Define the order-0 fractional integral as the identity (`rlInt 0 = id`,
`hadInt 0 = id`, as a special case on top of the `Γ(0)⁻¹ = 0` convention) and extend the
Hilfer–Hadamard derivative and Lemma 3.1 to the boundary cases `β ∈ {0,1}`, `α = 2`, recovering the
paper's full closed parameter range — in particular bringing Example 5.2 within the
differential-level headline.
