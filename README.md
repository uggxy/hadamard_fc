# hadamard_fc

A [Lean 4](https://leanprover.github.io/) + [Mathlib](https://github.com/leanprover-community/mathlib4)
formalization of the core results of

> U.S. Tshering, E. Thailert, S.K. Ntouyas,
> *Existence and stability results for a coupled system of Hilfer–Hadamard sequential fractional
> differential equations with multi-point fractional integral boundary conditions*,
> **AIMS Mathematics 9(9) (2024), 25849–25878.**

Every result below is **`sorry`-free** and **axiom-clean**: `#print axioms` reports only
`propext`, `Classical.choice`, `Quot.sound` (Lean/Mathlib's standard axioms). No `axiom` is ever
declared, and there is no fractional-calculus or fixed-point content assumed — only what is built
from Mathlib.

## What is formalized

The project builds the coupled Hilfer–Hadamard boundary-value problem as a fixed-point problem for a
nonlinear operator `F = (F₁, F₂)` on the sum-normed pair space `C([1,e]) × C([1,e])`, and proves:

- **Definitions** of the Riemann–Liouville and Hadamard fractional integrals, with the
  change-of-variables bridge `(ᴴI^α f)(e^τ) = (I^α₀ (f∘exp))(τ)` that transfers every RL property to
  the Hadamard setting.
- **Existence and uniqueness** of a solution via the Banach fixed-point theorem, under the paper's
  contraction condition `Ξ < 1`.
- **Boundary validation**: the fixed point satisfies the multi-point fractional integral boundary
  conditions.
- **Ulam–Hyers stability** and its generalized, Rassias, and generalized-Rassias variants.

The existence and stability results are proved in the **integral formulation** (the operator `F` /
factored form `Φ`). The link between this integral system and the paper's *differential* formulation
is **Lemma 3.1**, which depends on the Hilfer–Hadamard derivative and its function space; this
**Phase 5** bridge is now formalized (`lemma31_mp`, `lemma31_mpr_ac`, and the headline
`exists_unique_solClass`), over the solution class `SolClass` and for strictly interior orders — see
[BLUEPRINT.md](BLUEPRINT.md) and [PAPER_ISSUES.md](PAPER_ISSUES.md) #4 (the `AC`-type regularity) and
#6 (the interior-order restriction).

## Paper → Lean map

| Paper result | Lean name | File |
|---|---|---|
| Def. 2.1 — Riemann–Liouville integral `I^α_{a⁺}` | `HadamardFc.rlInt` | [`HadamardFc/RLDef.lean`](HadamardFc/RLDef.lean) |
| Def. 2.2 — Hadamard integral `ᴴI^α` | `HadamardFc.hadInt` | [`HadamardFc/HadDef.lean`](HadamardFc/HadDef.lean) |
| RL ↔ Hadamard transfer (via `exp`) | `HadamardFc.hadInt_eq_rlInt` | [`HadamardFc/HadDef.lean`](HadamardFc/HadDef.lean) |
| Constants `A, B, Δ, ω, ω̄, M, W₁, W₂, Ξ` | `BVPData.A`, `…`, `BVPData.Ξ` | [`HadamardFc/OpConstants.lean`](HadamardFc/OpConstants.lean) |
| Operator (3.13)–(3.14), factored form `Φ`, `F` | `BVPData.Φ₁`/`Φ₂`, `BVPData.F₁`/`F₂` | [`HadamardFc/OpDef.lean`](HadamardFc/OpDef.lean) |
| `F` as a self-map `Fop` of the pair space | `BVPData.Fop` | [`HadamardFc/OpSelfMap.lean`](HadamardFc/OpSelfMap.lean) |
| Contraction estimate (Lipschitz of `F`) | `BVPData.Fop_lipschitz` | [`HadamardFc/OpBanach.lean`](HadamardFc/OpBanach.lean) |
| Thm. 3.3 — existence & uniqueness (Banach) | `BVPData.exists_unique_fixedPoint` | [`HadamardFc/OpBanach.lean`](HadamardFc/OpBanach.lean) |
| Boundary-condition validation | `BVPData.fixedPoint_boundary` | [`HadamardFc/OpValidation.lean`](HadamardFc/OpValidation.lean) |
| Lemma 3.1 `⟸` (operator shape ⇒ BVP solution, AC forcing) | `BVPData.lemma31_mpr_ac` | [`HadamardFc/HadLemma31AC.lean`](HadamardFc/HadLemma31AC.lean) |
| Lemma 3.1 `⟹` (BVP solution ⇒ operator shape) | `BVPData.lemma31_mp` | [`HadamardFc/HadLemma31Mp.lean`](HadamardFc/HadLemma31Mp.lean) |
| Solution class `C(J)` + `HilferReg` + `DeltaAC` | `BVPData.SolClass` | [`HadamardFc/HadLemma31Mp.lean`](HadamardFc/HadLemma31Mp.lean) |
| Existence of a BVP solution (fixed-point form) | `BVPData.exists_unique_solution` | [`HadamardFc/OpSolvesBVP.lean`](HadamardFc/OpSolvesBVP.lean) |
| **Existence & uniqueness of the BVP solution in `SolClass`** | `BVPData.exists_unique_solClass` | [`HadamardFc/HadUnique.lean`](HadamardFc/HadUnique.lean) |
| Thm. 4.1 — Ulam–Hyers stability | `BVPData.ulamHyers` | [`HadamardFc/OpStability.lean`](HadamardFc/OpStability.lean) |
| Def. 2.9 — Ulam–Hyers (`∃!` form) | `BVPData.ulamHyers_exists` | [`HadamardFc/OpStability.lean`](HadamardFc/OpStability.lean) |
| Def. 2.10 — generalized Ulam–Hyers | `BVPData.generalizedUlamHyers` | [`HadamardFc/OpStability.lean`](HadamardFc/OpStability.lean) |
| Def. 2.11 / Thm. 4.2 — Ulam–Hyers–Rassias | `BVPData.ulamHyersRassias` | [`HadamardFc/OpStability.lean`](HadamardFc/OpStability.lean) |
| Def. 2.12 — generalized Ulam–Hyers–Rassias | `BVPData.generalizedUlamHyersRassias` | [`HadamardFc/OpStability.lean`](HadamardFc/OpStability.lean) |

Hypotheses are the paper's: **(H1)** joint continuity of `f, g` is `BVPData.JointCont`, and
**(H2)** the coupled Lipschitz condition is `HadamardFc.LipOn`
(both in [`HadamardFc/OpSelfMap.lean`](HadamardFc/OpSelfMap.lean) / [`OpBanach.lean`](HadamardFc/OpBanach.lean)).
The pair norm is the paper's **sum norm** `‖(u,v)‖ = ‖u‖∞ + ‖v‖∞`, realized as `WithLp 1 (Cf × Cf)`.

[`HadamardFc/Main.lean`](HadamardFc/Main.lean) collects all headline theorems in one place, each with a
`#check` of its statement and a `#print axioms` audit confirming it rests on only the three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`). Run it with

```sh
lake env lean HadamardFc/Main.lean
```

to print every restatement and axiom report. (It is kept out of the default `lake build` target: at
this project's import depth, Lake's build *orchestrator* — not Lean, and not the proofs — can hit a
stack overflow when scheduling the extra module; the file itself checks cleanly under `lake env lean`,
and every theorem it audits is built by the ordinary `lake build`.)

## Building

Requires [`elan`](https://github.com/leanprover/elan) (the toolchain in [`lean-toolchain`](lean-toolchain),
currently `leanprover/lean4:v4.37.1`, is installed automatically). From the repository root:

```sh
lake exe cache get   # download the prebuilt Mathlib cache (strongly recommended)
lake build           # build the whole project
```

Build a single file (against the already-built dependencies):

```sh
lake env lean HadamardFc/OpStability.lean
```

Continuous integration (GitHub Actions) runs `lake build` on every push and pull request, then runs
`HadamardFc/Main.lean` and **fails the build** if any headline theorem no longer compiles, regresses
to a `sorry`, or picks up any axiom beyond the three standard ones; see
[`.github/workflows/lean_action_ci.yml`](.github/workflows/lean_action_ci.yml).

## Deviations from the paper

While formalizing we found several issues in the published paper. None blocks the formalization;
each is recorded with its fix in [PAPER_ISSUES.md](PAPER_ISSUES.md). In brief:

1. **Thm. 4.1 stability constant** — the paper asserts positivity of a constant `(Gᵢ+Bᵢ)/D` without
   proving `D > 0`. We instead use the standard a-posteriori contraction estimate
   `‖p − q‖ ≤ ‖p − F p‖ / (1 − Ξ)`, giving explicit positive constants `c_f, c_g`. The theorem
   *statement* (Def. 2.9) is unchanged.
2. **Regularity of the perturbation ν** — Remark 2.14 says `ν ∈ C`, the Thm. 4.1 proof says
   `ν ∈ C¹`. Only `C` is needed; we use `C`.
3. **Typos** — `A ≤ ω` should be `|A| ≤ ω` (and `|B| ≤ ω̄`); `Γ(α)` for `Γ(α₁)` in (3.7)/(3.8);
   reused variable names in (H2). We prove the corrected `|·|` versions.
4. **Lemma 3.1 regularity gap** — as literally stated for `u, v ∈ C` it is not correct; the correct
   statement quantifies over an `AC`-type space, captured here by `BVPData.SolClass`
   (`C(J)` + `HilferReg` + the one-sided `DeltaAC`). A naïve two-sided `δw`-continuity hypothesis is
   *vacuous* for genuine solutions (`δw = δ(ᴴI^{2-γ}u)` is discontinuous at `t = 1`, since
   `ᴴI^{2-γ}u ≡ 0` below `1` while `∼ c·log` above), so `DeltaAC` requires only agreement with a
   `HadamardAC` function on the *open* interval — which every genuine solution satisfies
   (`shape_delta_hadamardAC`). With this class both directions of Lemma 3.1 hold, and the Banach fixed
   point lands in `SolClass`, giving the uniqueness-in-`SolClass` headline `exists_unique_solClass`.
5. **Thm. 4.2 (UHR) dimensional inconsistency** — the conclusion puts a number (sup-norm) on the left
   and a function `φ(t)` on the right, and reuses the unproven determinant `D`; also "for each ϵ > 1"
   should read "ϵ > 0". We give the consistent **sup-norm** bound `‖p − q‖ ≤ c_f ε₁ φ₁(e) + c_g ε₂ φ₂(e)`
   using only that `φ` is increasing. A fully pointwise version is optional future work.
6. **BVP differential results assume strictly interior orders** — the Phase-5 differential results
   (`exists_unique_solClass`, the Lemma 3.1 bridge) assume `0 < βᵢ(2−αᵢ)` and `0 < (2−αᵢ)(1−βᵢ)`,
   i.e. `1 < αᵢ < 2` and `0 < βᵢ < 1`, whereas the paper allows `βᵢ ∈ [0,1]`, `αᵢ ∈ (1,2]`. At a
   boundary order `(2−α)(1−β)` becomes `0`, and in Lean `hadInt 0 f = 0` (since `Γ(0)⁻¹ = 0`), not
   `f` — so `ᴴD^{α,β}` would not match the paper's boundary operator there. **Phases 3–4 (existence,
   stability) are unaffected** — they are purely integral and never touch these hypotheses. Of the
   paper's examples, **5.1** is a Krasnoselskii (bounded, non-Lipschitz) example illustrating the
   unformalized Thm 3.2 — interior in order but covered by none of our theorems — and **5.2** (the
   Banach + stability example) uses `β₂ = 1` (γ₂ = 2), which `exists_unique_solClass` does not cover,
   though our integral-level existence/uniqueness and the stability theorems do. Defining order 0 as
   the identity and extending to the boundary cases is listed as future work in
   [PAPER_ISSUES.md](PAPER_ISSUES.md) #6.

## Repository layout

- [`HadamardFc/`](HadamardFc/) — the formalization, one topic per file (RL integrals, Hadamard
  integrals, the operator, Banach existence, boundary validation, stability).
- [`HadamardFc.lean`](HadamardFc.lean) — the library root importing every module.
- [`BLUEPRINT.md`](BLUEPRINT.md) — the proof plan, per-lemma status, and design decisions.
- [`PROGRESS.md`](PROGRESS.md) — a dated session-by-session log.
- [`PAPER_ISSUES.md`](PAPER_ISSUES.md) — issues found in the paper and how we resolve them.
- [`CONVENTIONS.md`](CONVENTIONS.md) — mathematical conventions and build commands.
- [`VERIFY.md`](VERIFY.md) — how to independently reproduce the build, axiom audit, and kernel replay.
