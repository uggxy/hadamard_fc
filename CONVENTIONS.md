# Conventions — hadamard_fc

Lean 4 + Mathlib formalization of the core results of
U.S. Tshering, E. Thailert, S.K. Ntouyas, *Existence and stability results for a coupled system of
Hilfer-Hadamard sequential fractional differential equations with multi-point fractional integral
boundary conditions*, AIMS Math. 9(9) (2024) 25849–25878. PDF: `./aims2024.pdf`.

## Working rules
- Mathlib first. Relevant building blocks: `Real.Gamma`, `Complex.betaIntegral`
  (+ `betaIntegral_eq_Gamma_mul_div`), `intervalIntegral`, `integral_integral_swap`,
  `ContractingWith.exists_fixedPoint`, Arzelà–Ascoli. Mathlib has no fractional calculus and no
  Schauder/Brouwer; those parts are built from scratch here.
- A lemma is considered done only if it has no `sorry` and `#print axioms` shows only
  `propext`, `Classical.choice`, `Quot.sound`. No `axiom` is ever declared.
- One topic per file under `HadamardFc/`, files kept short. New files are imported in `HadamardFc.lean`.

## Mathematical conventions
- RL integral base point `a`, order α>0: `(I^α_a f)(t) = Γ(α)⁻¹ ∫_a^t (t-s)^(α-1) f s ds`.
- Hadamard integral on [1,e]: `(ᴴI^α f)(t) = Γ(α)⁻¹ ∫_1^t (log(t/s))^(α-1) f s / s ds`.
- Key strategy: `(ᴴI^α f)(exp τ) = (I^α_0 (f ∘ exp))(τ)`. Each property is proved once for the
  Riemann–Liouville integral and transferred to the Hadamard integral, never proved twice.
- Hilfer–Hadamard (n=2): `ᴴD^{α,β} = ᴴI^{β(2-α)} δ² ᴴI^{(1-β)(2-α)}`, δ = t d/dt,
  γ = α + 2β − αβ ∈ (1,2].
- Boundary integrals `I^{δ_i}_1`, `I^{σ_j}_1` are RIEMANN–LIOUVILLE (plain variable, base 1), NOT Hadamard.
- Norm on pairs: `‖(u,v)‖ = ‖u‖∞ + ‖v‖∞` (the paper's sum norm, not Mathlib's default sup norm
  on products — see BLUEPRINT design decision D4).
- Constants (paper §3): A, B, Δ = 1 − A·B ≠ 0, ω, ω̄, M = (1+ωω̄+|Δ|)/|Δ|, W1 = 2ω/|Δ|,
  W2 = 2ω̄/|Δ|, Ξ = k1(M+W2)+k2(M+W1)+L(M+W2)/Γ(α1+1)+L̄(M+W1)/Γ(α2+1).
- Operator F = (F1,F2) is eqs. (3.13)–(3.14); see BLUEPRINT for the factored form Φ.

## Commands
- Build: `lake build`
- Single file: `lake env lean HadamardFc/Foo.lean`
- Toolchain: Lean 4.37.1, Mathlib `v4.37.1` (pinned in lakefile.toml / lake-manifest.json).
