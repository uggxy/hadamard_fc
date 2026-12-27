import HadamardFc.OpSelfMap
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Banach contraction: Lipschitz estimate and fixed point (Phase 3.7–3.8)

Combining the difference identity `Φᵢ_sub` (3.2), the norm bound `abs_Φᵢ_le` (3.4) and the
Lipschitz hypothesis (H2) on `f, g`, the operator `Fop` is a contraction with constant `Ξ`:

  `‖Fop p − Fop q‖ ≤ Ξ · ‖p − q‖`.

When `Ξ < 1` this gives a unique fixed point (`ContractingWith`), i.e. existence and uniqueness
for the integral system.  Every statement assumes `hΔ : P.Δ ≠ 0`.
-/

namespace HadamardFc

open scoped Real BigOperators
open intervalIntegral MeasureTheory

namespace BVPData
variable (P : BVPData)

/-- Hypothesis (H2): `f` is Lipschitz in the last two arguments, uniformly for `t ∈ [1,e]`. -/
def LipOn (f : ℝ → ℝ → ℝ → ℝ) (L : ℝ) : Prop :=
  ∀ t ∈ Set.Icc 1 (Real.exp 1), ∀ x₁ x₂ y₁ y₂ : ℝ,
    |f t x₁ y₁ - f t x₂ y₂| ≤ L * (|x₁ - x₂| + |y₁ - y₂|)

/-- `M ≥ 0`. -/
lemma M_nonneg : 0 ≤ P.M := by
  unfold M
  exact div_nonneg
    (add_nonneg (add_nonneg zero_le_one (mul_nonneg P.ω_nonneg P.ωbar_nonneg)) (abs_nonneg _))
    (abs_nonneg _)

/-- `W₁ ≥ 0`. -/
lemma W₁_nonneg : 0 ≤ P.W₁ := by
  unfold W₁; exact div_nonneg (mul_nonneg (by norm_num) P.ω_nonneg) (abs_nonneg _)

/-- `W₂ ≥ 0`. -/
lemma W₂_nonneg : 0 ≤ P.W₂ := by
  unfold W₂; exact div_nonneg (mul_nonneg (by norm_num) P.ωbar_nonneg) (abs_nonneg _)

/-- **Phase 3.7.** `Fop` is `Ξ`-Lipschitz (sum norm on `Pair`). -/
theorem Fop_lipschitz (hΔ : P.Δ ≠ 0)
    {f g : ℝ → ℝ → ℝ → ℝ} {L Lbar : ℝ} (hL : 0 ≤ L) (hLbar : 0 ≤ Lbar)
    (hf : JointCont f) (hg : JointCont g) (hfL : LipOn f L) (hgL : LipOn g Lbar)
    (p q : Pair) :
    ‖P.Fop f g hf hg p - P.Fop f g hf hg q‖ ≤ P.Ξ L Lbar * ‖p - q‖ := by
  have hmem1 : (1:ℝ) ∈ Set.Icc 1 (Real.exp 1) := ⟨le_refl _, one_le_exp_one⟩
  have hΓ₁ : (0:ℝ) < Real.Gamma (P.α₁ + 1) := Real.Gamma_pos_of_pos (by linarith [P.hα₁.1])
  have hΓ₂ : (0:ℝ) < Real.Gamma (P.α₂ + 1) := Real.Gamma_pos_of_pos (by linarith [P.hα₂.1])
  -- continuity of the extended arguments and composed nonlinearities
  have cu := continuousOn_ext p.fst
  have cu' := continuousOn_ext q.fst
  have cv := continuousOn_ext p.snd
  have cv' := continuousOn_ext q.snd
  have ch1 := continuousOn_comp_nonlin hf cu cv
  have ch1' := continuousOn_comp_nonlin hf cu' cv'
  have ch2 := continuousOn_comp_nonlin hg cu cv
  have ch2' := continuousOn_comp_nonlin hg cu' cv'
  -- pointwise bounds on the differences, in terms of ‖p.fst-q.fst‖, ‖p.snd-q.snd‖
  have hbu : ∀ s ∈ Set.Icc (1:ℝ) (Real.exp 1),
      |ext p.fst s - ext q.fst s| ≤ ‖p.fst - q.fst‖ := by
    intro s hs
    rw [ext_of_mem p.fst hs, ext_of_mem q.fst hs]
    simpa using (p.fst - q.fst).norm_coe_le_norm ⟨s, hs⟩
  have hbv : ∀ s ∈ Set.Icc (1:ℝ) (Real.exp 1),
      |ext p.snd s - ext q.snd s| ≤ ‖p.snd - q.snd‖ := by
    intro s hs
    rw [ext_of_mem p.snd hs, ext_of_mem q.snd hs]
    simpa using (p.snd - q.snd).norm_coe_le_norm ⟨s, hs⟩
  have hbh1 : ∀ s ∈ Set.Icc (1:ℝ) (Real.exp 1),
      |f s (ext p.fst s) (ext p.snd s) - f s (ext q.fst s) (ext q.snd s)|
        ≤ L * (‖p.fst - q.fst‖ + ‖p.snd - q.snd‖) := by
    intro s hs
    refine (hfL s hs (ext p.fst s) (ext q.fst s) (ext p.snd s) (ext q.snd s)).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add (hbu s hs) (hbv s hs)) hL
  have hbh2 : ∀ s ∈ Set.Icc (1:ℝ) (Real.exp 1),
      |g s (ext p.fst s) (ext p.snd s) - g s (ext q.fst s) (ext q.snd s)|
        ≤ Lbar * (‖p.fst - q.fst‖ + ‖p.snd - q.snd‖) := by
    intro s hs
    refine (hgL s hs (ext p.fst s) (ext q.fst s) (ext p.snd s) (ext q.snd s)).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add (hbu s hs) (hbv s hs)) hLbar
  set Bu := ‖p.fst - q.fst‖ with hBu
  set Bv := ‖p.snd - q.snd‖ with hBv
  have hBu0 : 0 ≤ Bu := by rw [hBu]; exact norm_nonneg _
  have hBv0 : 0 ≤ Bv := by rw [hBv]; exact norm_nonneg _
  -- component-wise sup bounds
  have hcomp1 : ∀ t : Set.Icc (1:ℝ) (Real.exp 1),
      |(P.Fop f g hf hg p).fst t - (P.Fop f g hf hg q).fst t|
        ≤ P.M * (|P.k₁| * Bu + L * (Bu + Bv) / Real.Gamma (P.α₁ + 1))
          + P.W₁ * (|P.k₂| * Bv + Lbar * (Bu + Bv) / Real.Gamma (P.α₂ + 1)) := by
    intro t
    have hsub : (P.Fop f g hf hg p).fst t - (P.Fop f g hf hg q).fst t
        = P.Φ₁ (fun s => ext p.fst s - ext q.fst s) (fun s => ext p.snd s - ext q.snd s)
            (fun s => f s (ext p.fst s) (ext p.snd s) - f s (ext q.fst s) (ext q.snd s))
            (fun s => g s (ext p.fst s) (ext p.snd s) - g s (ext q.fst s) (ext q.snd s)) ↑t := by
      rw [Fop_fst_apply, Fop_fst_apply]
      exact P.Φ₁_sub cu cu' cv cv' ch1 ch1' ch2 ch2' t.2
    rw [hsub]
    exact P.abs_Φ₁_le hΔ (cu.sub cu') (cv.sub cv') (ch1.sub ch1') (ch2.sub ch2')
      hbu hbv hbh1 hbh2 t.2
  have hcomp2 : ∀ t : Set.Icc (1:ℝ) (Real.exp 1),
      |(P.Fop f g hf hg p).snd t - (P.Fop f g hf hg q).snd t|
        ≤ P.M * (|P.k₂| * Bv + Lbar * (Bu + Bv) / Real.Gamma (P.α₂ + 1))
          + P.W₂ * (|P.k₁| * Bu + L * (Bu + Bv) / Real.Gamma (P.α₁ + 1)) := by
    intro t
    have hsub : (P.Fop f g hf hg p).snd t - (P.Fop f g hf hg q).snd t
        = P.Φ₂ (fun s => ext p.fst s - ext q.fst s) (fun s => ext p.snd s - ext q.snd s)
            (fun s => f s (ext p.fst s) (ext p.snd s) - f s (ext q.fst s) (ext q.snd s))
            (fun s => g s (ext p.fst s) (ext p.snd s) - g s (ext q.fst s) (ext q.snd s)) ↑t := by
      rw [Fop_snd_apply, Fop_snd_apply]
      exact P.Φ₂_sub cu cu' cv cv' ch1 ch1' ch2 ch2' t.2
    rw [hsub]
    exact P.abs_Φ₂_le hΔ (cu.sub cu') (cv.sub cv') (ch1.sub ch1') (ch2.sub ch2')
      hbu hbv hbh1 hbh2 t.2
  -- turn into sup-norm bounds on the components
  have hR10 : 0 ≤ P.M * (|P.k₁| * Bu + L * (Bu + Bv) / Real.Gamma (P.α₁ + 1))
      + P.W₁ * (|P.k₂| * Bv + Lbar * (Bu + Bv) / Real.Gamma (P.α₂ + 1)) :=
    le_trans (abs_nonneg _) (hcomp1 ⟨1, hmem1⟩)
  have hR20 : 0 ≤ P.M * (|P.k₂| * Bv + Lbar * (Bu + Bv) / Real.Gamma (P.α₂ + 1))
      + P.W₂ * (|P.k₁| * Bu + L * (Bu + Bv) / Real.Gamma (P.α₁ + 1)) :=
    le_trans (abs_nonneg _) (hcomp2 ⟨1, hmem1⟩)
  have hnorm1 : ‖(P.Fop f g hf hg p).fst - (P.Fop f g hf hg q).fst‖
      ≤ P.M * (|P.k₁| * Bu + L * (Bu + Bv) / Real.Gamma (P.α₁ + 1))
        + P.W₁ * (|P.k₂| * Bv + Lbar * (Bu + Bv) / Real.Gamma (P.α₂ + 1)) :=
    (ContinuousMap.norm_le _ hR10).mpr hcomp1
  have hnorm2 : ‖(P.Fop f g hf hg p).snd - (P.Fop f g hf hg q).snd‖
      ≤ P.M * (|P.k₂| * Bv + Lbar * (Bu + Bv) / Real.Gamma (P.α₂ + 1))
        + P.W₂ * (|P.k₁| * Bu + L * (Bu + Bv) / Real.Gamma (P.α₁ + 1)) :=
    (ContinuousMap.norm_le _ hR20).mpr hcomp2
  -- combine
  have hpq : ‖p - q‖ = Bu + Bv := by
    rw [hBu, hBv]; exact WithLp.prod_norm_eq_of_L1 (p - q)
  have hslack : P.Ξ L Lbar * (Bu + Bv)
      - ((P.M * (|P.k₁| * Bu + L * (Bu + Bv) / Real.Gamma (P.α₁ + 1))
            + P.W₁ * (|P.k₂| * Bv + Lbar * (Bu + Bv) / Real.Gamma (P.α₂ + 1)))
        + (P.M * (|P.k₂| * Bv + Lbar * (Bu + Bv) / Real.Gamma (P.α₂ + 1))
            + P.W₂ * (|P.k₁| * Bu + L * (Bu + Bv) / Real.Gamma (P.α₁ + 1))))
      = |P.k₁| * (P.M + P.W₂) * Bv + |P.k₂| * (P.M + P.W₁) * Bu := by
    unfold Ξ
    field_simp
    ring
  have hsl0 : 0 ≤ |P.k₁| * (P.M + P.W₂) * Bv + |P.k₂| * (P.M + P.W₁) * Bu :=
    add_nonneg
      (mul_nonneg (mul_nonneg (abs_nonneg _) (add_nonneg P.M_nonneg P.W₂_nonneg)) hBv0)
      (mul_nonneg (mul_nonneg (abs_nonneg _) (add_nonneg P.M_nonneg P.W₁_nonneg)) hBu0)
  rw [WithLp.prod_norm_eq_of_L1, hpq]
  calc ‖(P.Fop f g hf hg p - P.Fop f g hf hg q).fst‖
        + ‖(P.Fop f g hf hg p - P.Fop f g hf hg q).snd‖
      ≤ (P.M * (|P.k₁| * Bu + L * (Bu + Bv) / Real.Gamma (P.α₁ + 1))
            + P.W₁ * (|P.k₂| * Bv + Lbar * (Bu + Bv) / Real.Gamma (P.α₂ + 1)))
        + (P.M * (|P.k₂| * Bv + Lbar * (Bu + Bv) / Real.Gamma (P.α₂ + 1))
            + P.W₂ * (|P.k₁| * Bu + L * (Bu + Bv) / Real.Gamma (P.α₁ + 1))) :=
        add_le_add hnorm1 hnorm2
    _ ≤ P.Ξ L Lbar * (Bu + Bv) := by linarith [hslack, hsl0]

/-- `Ξ ≥ 0`. -/
lemma Ξ_nonneg {L Lbar : ℝ} (hL : 0 ≤ L) (hLbar : 0 ≤ Lbar) : 0 ≤ P.Ξ L Lbar := by
  have hΓ₁ : (0:ℝ) < Real.Gamma (P.α₁ + 1) := Real.Gamma_pos_of_pos (by linarith [P.hα₁.1])
  have hΓ₂ : (0:ℝ) < Real.Gamma (P.α₂ + 1) := Real.Gamma_pos_of_pos (by linarith [P.hα₂.1])
  unfold Ξ
  exact add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (abs_nonneg _) (add_nonneg P.M_nonneg P.W₂_nonneg))
    (mul_nonneg (abs_nonneg _) (add_nonneg P.M_nonneg P.W₁_nonneg)))
    (div_nonneg (mul_nonneg hL (add_nonneg P.M_nonneg P.W₂_nonneg)) hΓ₁.le))
    (div_nonneg (mul_nonneg hLbar (add_nonneg P.M_nonneg P.W₁_nonneg)) hΓ₂.le)

/-- **Phase 3.8.** Existence and uniqueness: when `Ξ < 1` the operator `Fop` has a unique fixed
point, i.e. the integral system has a unique solution in `Pair`. -/
theorem exists_unique_fixedPoint (hΔ : P.Δ ≠ 0)
    {f g : ℝ → ℝ → ℝ → ℝ} {L Lbar : ℝ} (hL : 0 ≤ L) (hLbar : 0 ≤ Lbar)
    (hf : JointCont f) (hg : JointCont g) (hfL : LipOn f L) (hgL : LipOn g Lbar)
    (hΞ : P.Ξ L Lbar < 1) :
    ∃! p : Pair, P.Fop f g hf hg p = p := by
  have hΞ0 : 0 ≤ P.Ξ L Lbar := P.Ξ_nonneg hL hLbar
  set K := (P.Ξ L Lbar).toNNReal with hKdef
  have hcoe : (K : ℝ) = P.Ξ L Lbar := Real.coe_toNNReal _ hΞ0
  have hlip : LipschitzWith K (P.Fop f g hf hg) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm, hcoe]
    exact P.Fop_lipschitz hΔ hL hLbar hf hg hfL hgL x y
  have hcontract : ContractingWith K (P.Fop f g hf hg) := by
    refine ⟨?_, hlip⟩
    rw [← NNReal.coe_lt_coe, hcoe, NNReal.coe_one]; exact hΞ
  refine ⟨ContractingWith.fixedPoint _ hcontract, hcontract.fixedPoint_isFixedPt, ?_⟩
  intro y hy
  exact hcontract.fixedPoint_unique' hy hcontract.fixedPoint_isFixedPt

end BVPData
end HadamardFc
