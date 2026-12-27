import HadamardFc.OpLinear

/-!
# Continuity of the operator `Φ` (Phase 3.3)

For continuous inputs `u, v, h₁, h₂` on `[1,e]`, the maps `t ↦ Φ₁ u v h₁ h₂ t` and
`t ↦ Φ₂ u v h₁ h₂ t` are continuous on `[1,e]`.  The boundary quantities `X₁, X₂` do not depend
on `t`, so each `Φᵢ` is a combination of the three continuous pieces `(log t)^{γᵢ−1}`,
`ᴴI¹·(t)` and `ᴴI^{αᵢ}·(t)`.  This lets us package `F` as a self-map of `C(Icc 1 e, ℝ)²`.
-/

namespace HadamardFc

open scoped Real BigOperators
open intervalIntegral MeasureTheory

namespace BVPData
variable (P : BVPData)

/-- `t ↦ (log t)^{γ−1}` is continuous on `[1,e]` when `γ ≥ 1`. -/
lemma continuousOn_logpow {γ : ℝ} (hγ : 1 ≤ γ) :
    ContinuousOn (fun t => (Real.log t) ^ (γ - 1)) (Set.Icc 1 (Real.exp 1)) :=
  (Real.continuousOn_log.mono (fun t ht => (show (0:ℝ) < t by linarith [ht.1]).ne')).rpow_const
    (fun t _ => Or.inr (by linarith))

/-- Continuity of `Φ₁ u v h₁ h₂` on `[1,e]`. -/
lemma Φ₁_continuousOn {u v h₁ h₂ : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 1 (Real.exp 1)))
    (hh₁ : ContinuousOn h₁ (Set.Icc 1 (Real.exp 1))) :
    ContinuousOn (fun t => P.Φ₁ u v h₁ h₂ t) (Set.Icc 1 (Real.exp 1)) := by
  have h1e : (1:ℝ) ≤ Real.exp 1 := by nlinarith [Real.add_one_le_exp (1:ℝ)]
  have hterm1 : ContinuousOn
      (fun t => (Real.log t) ^ (P.γ₁ - 1) / P.Δ * (P.X₁ u v h₁ h₂ + P.A * P.X₂ u v h₁ h₂))
      (Set.Icc 1 (Real.exp 1)) :=
    ((continuousOn_logpow P.one_le_γ₁).div_const P.Δ).mul_const _
  have hterm2 : ContinuousOn (fun t => P.k₁ * hadInt 1 u t) (Set.Icc 1 (Real.exp 1)) :=
    (hadInt_continuousOn one_pos h1e hu).const_mul P.k₁
  have hterm3 : ContinuousOn (fun t => hadInt P.α₁ h₁ t) (Set.Icc 1 (Real.exp 1)) :=
    hadInt_continuousOn (by linarith [P.hα₁.1]) h1e hh₁
  unfold Φ₁
  exact (hterm1.sub hterm2).add hterm3

/-- Continuity of `Φ₂ u v h₁ h₂` on `[1,e]`. -/
lemma Φ₂_continuousOn {u v h₁ h₂ : ℝ → ℝ}
    (hv : ContinuousOn v (Set.Icc 1 (Real.exp 1)))
    (hh₂ : ContinuousOn h₂ (Set.Icc 1 (Real.exp 1))) :
    ContinuousOn (fun t => P.Φ₂ u v h₁ h₂ t) (Set.Icc 1 (Real.exp 1)) := by
  have h1e : (1:ℝ) ≤ Real.exp 1 := by nlinarith [Real.add_one_le_exp (1:ℝ)]
  have hterm1 : ContinuousOn
      (fun t => (Real.log t) ^ (P.γ₂ - 1) / P.Δ * (P.X₂ u v h₁ h₂ + P.B * P.X₁ u v h₁ h₂))
      (Set.Icc 1 (Real.exp 1)) :=
    ((continuousOn_logpow P.one_le_γ₂).div_const P.Δ).mul_const _
  have hterm2 : ContinuousOn (fun t => P.k₂ * hadInt 1 v t) (Set.Icc 1 (Real.exp 1)) :=
    (hadInt_continuousOn one_pos h1e hv).const_mul P.k₂
  have hterm3 : ContinuousOn (fun t => hadInt P.α₂ h₂ t) (Set.Icc 1 (Real.exp 1)) :=
    hadInt_continuousOn (by linarith [P.hα₂.1]) h1e hh₂
  unfold Φ₂
  exact (hterm1.sub hterm2).add hterm3

end BVPData
end HadamardFc
