import HadamardFc.RLSemigroup
import HadamardFc.HadBasic

/-!
# Semigroup property of the Hadamard integral (Lemma 2.7)

`ᴴI^α (ᴴI^β f) = ᴴI^{α+β} f` on `[1, e^τ]`, obtained from the Riemann–Liouville semigroup
`rlInt_semigroup` by the change-of-variables transfer `hadInt_eq_rlInt` (the KEY STRATEGY:
never prove a property twice).
-/

namespace HadamardFc

open scoped Real
open intervalIntegral MeasureTheory Set

/-- **Lemma 2.7 (Hadamard semigroup).** For `α, β > 0` and `f` continuous on `[1, e^τ]`,
`(ᴴI^α (ᴴI^β f))(e^τ) = (ᴴI^{α+β} f)(e^τ)` for every `τ ≥ 0`. In particular this holds at every
point of `[1, e]` (take `τ = log t`). -/
theorem hadInt_semigroup {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {f : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hf : ContinuousOn f (Set.Icc 1 (Real.exp τ))) :
    hadInt α (hadInt β f) (Real.exp τ) = hadInt (α + β) f (Real.exp τ) := by
  -- `f ∘ exp` is continuous on `[0, τ]`
  have hfe : ContinuousOn (fun σ => f (Real.exp σ)) (Set.Icc 0 τ) :=
    hf.comp Real.continuous_exp.continuousOn
      (fun σ hσ => ⟨Real.one_le_exp hσ.1, Real.exp_le_exp.mpr hσ.2⟩)
  rw [hadInt_eq_rlInt α (hadInt β f) hτ]
  -- rewrite the inner Hadamard integral as an RL integral (valid for `σ ∈ [0, τ]`)
  have hcongr : rlInt 0 α (fun σ => hadInt β f (Real.exp σ)) τ
      = rlInt 0 α (rlInt 0 β (fun ρ => f (Real.exp ρ))) τ := by
    show (Real.Gamma α)⁻¹ * ∫ s in (0:ℝ)..τ, (τ - s) ^ (α - 1) * hadInt β f (Real.exp s)
       = (Real.Gamma α)⁻¹ * ∫ s in (0:ℝ)..τ, (τ - s) ^ (α - 1)
           * rlInt 0 β (fun ρ => f (Real.exp ρ)) s
    congr 1
    refine intervalIntegral.integral_congr (fun σ hσ => ?_)
    rw [Set.uIcc_of_le hτ] at hσ
    rw [hadInt_eq_rlInt β f hσ.1]
  rw [hcongr, rlInt_semigroup hα hβ hτ hfe, ← hadInt_eq_rlInt (α + β) f hτ]

end HadamardFc
