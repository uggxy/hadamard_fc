import HadamardFc.OpBanach

/-!
# Ulam–Hyers stability, integral formulation (Phase 4.1–4.2)

Let `(x,y) = p` be an `ε`-approximate solution of the integral system: there are continuous
perturbations `ν₁, ν₂` with `|νᵢ| ≤ εᵢ` on `[1,e]` such that

  `x = Φ₁(x, y, f(·,x,y)+ν₁, g(·,x,y)+ν₂)`,  `y = Φ₂(…)`  on `[1,e]`.

Then `p` is close to the genuine solution `q` (the unique fixed point of `Fop`):

  `‖p − q‖ ≤ c_f·ε₁ + c_g·ε₂`,
  `c_f = (M+W₂)/((1−Ξ)Γ(α₁+1))`,  `c_g = (M+W₁)/((1−Ξ)Γ(α₂+1))`.

The two constants come from the contraction, **not** from the paper's unproven `G/B/D`
positivity argument (PAPER_ISSUES #1); the theorem *statement* (Def. 2.9) is unchanged.
The perturbations are merely continuous, `νᵢ ∈ C` (PAPER_ISSUES #2 — the paper's proof writes
`C¹`, but only continuity and `|νᵢ| ≤ εᵢ` are used).

The proof is the standard a-posteriori estimate: `p − Fop p = Φ(0,0,ν₁,ν₂)` by linearity
(`Φᵢ_sub`), bounded by `abs_Φᵢ_le`, then `(1−Ξ)‖p−q‖ ≤ ‖p−Fop p‖` from `Fop_lipschitz`.
-/

namespace HadamardFc

open scoped Real BigOperators
open intervalIntegral MeasureTheory

namespace BVPData
variable (P : BVPData)

/-- Ulam–Hyers constant for the first coordinate. -/
noncomputable def c_f (L Lbar : ℝ) : ℝ :=
  (P.M + P.W₂) / ((1 - P.Ξ L Lbar) * Real.Gamma (P.α₁ + 1))

/-- Ulam–Hyers constant for the second coordinate. -/
noncomputable def c_g (L Lbar : ℝ) : ℝ :=
  (P.M + P.W₁) / ((1 - P.Ξ L Lbar) * Real.Gamma (P.α₂ + 1))

/-- **Theorem 4.1 (Ulam–Hyers stability, integral formulation).** An `ε`-approximate solution
`p = (x,y)` of the integral system lies within `c_f·ε₁ + c_g·ε₂` of any genuine solution `q`
(the unique fixed point of `Fop`, by `exists_unique_fixedPoint`). -/
theorem ulamHyers (hΔ : P.Δ ≠ 0)
    {f g : ℝ → ℝ → ℝ → ℝ} {L Lbar : ℝ} (hL : 0 ≤ L) (hLbar : 0 ≤ Lbar)
    (hf : JointCont f) (hg : JointCont g) (hfL : LipOn f L) (hgL : LipOn g Lbar)
    (hΞ : P.Ξ L Lbar < 1)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) {ν₁ ν₂ : ℝ → ℝ}
    (hν₁c : ContinuousOn ν₁ (Set.Icc 1 (Real.exp 1)))
    (hν₂c : ContinuousOn ν₂ (Set.Icc 1 (Real.exp 1)))
    (hν₁ : ∀ s ∈ Set.Icc (1:ℝ) (Real.exp 1), |ν₁ s| ≤ ε₁)
    (hν₂ : ∀ s ∈ Set.Icc (1:ℝ) (Real.exp 1), |ν₂ s| ≤ ε₂)
    (p q : Pair) (hq : P.Fop f g hf hg q = q)
    (hpx : ∀ t : Set.Icc (1:ℝ) (Real.exp 1),
        p.fst t = P.Φ₁ (ext p.fst) (ext p.snd)
          (fun s => f s (ext p.fst s) (ext p.snd s) + ν₁ s)
          (fun s => g s (ext p.fst s) (ext p.snd s) + ν₂ s) ↑t)
    (hpy : ∀ t : Set.Icc (1:ℝ) (Real.exp 1),
        p.snd t = P.Φ₂ (ext p.fst) (ext p.snd)
          (fun s => f s (ext p.fst s) (ext p.snd s) + ν₁ s)
          (fun s => g s (ext p.fst s) (ext p.snd s) + ν₂ s) ↑t) :
    ‖p - q‖ ≤ P.c_f L Lbar * ε₁ + P.c_g L Lbar * ε₂ := by
  have hΓ₁ : (0:ℝ) < Real.Gamma (P.α₁ + 1) := Real.Gamma_pos_of_pos (by linarith [P.hα₁.1])
  have hΓ₂ : (0:ℝ) < Real.Gamma (P.α₂ + 1) := Real.Gamma_pos_of_pos (by linarith [P.hα₂.1])
  have h1mΞ : (0:ℝ) < 1 - P.Ξ L Lbar := by linarith [hΞ]
  -- continuity of the arguments and composed nonlinearities
  have cu := continuousOn_ext p.fst
  have cv := continuousOn_ext p.snd
  have hc1 := continuousOn_comp_nonlin hf cu cv
  have hc2 := continuousOn_comp_nonlin hg cu cv
  have hc1p : ContinuousOn (fun s => f s (ext p.fst s) (ext p.snd s) + ν₁ s)
      (Set.Icc 1 (Real.exp 1)) := hc1.add hν₁c
  have hc2p : ContinuousOn (fun s => g s (ext p.fst s) (ext p.snd s) + ν₂ s)
      (Set.Icc 1 (Real.exp 1)) := hc2.add hν₂c
  -- pointwise bounds feeding abs_Φᵢ_le (zero on the u,v slots)
  have hbu0 : ∀ s ∈ Set.Icc (1:ℝ) (Real.exp 1), |ext p.fst s - ext p.fst s| ≤ 0 := by
    intro s _; simp
  have hbv0 : ∀ s ∈ Set.Icc (1:ℝ) (Real.exp 1), |ext p.snd s - ext p.snd s| ≤ 0 := by
    intro s _; simp
  have hbh1 : ∀ s ∈ Set.Icc (1:ℝ) (Real.exp 1),
      |(f s (ext p.fst s) (ext p.snd s) + ν₁ s) - f s (ext p.fst s) (ext p.snd s)| ≤ ε₁ := by
    intro s hs
    have he : (f s (ext p.fst s) (ext p.snd s) + ν₁ s) - f s (ext p.fst s) (ext p.snd s) = ν₁ s := by
      ring
    rw [he]; exact hν₁ s hs
  have hbh2 : ∀ s ∈ Set.Icc (1:ℝ) (Real.exp 1),
      |(g s (ext p.fst s) (ext p.snd s) + ν₂ s) - g s (ext p.fst s) (ext p.snd s)| ≤ ε₂ := by
    intro s hs
    have he : (g s (ext p.fst s) (ext p.snd s) + ν₂ s) - g s (ext p.fst s) (ext p.snd s) = ν₂ s := by
      ring
    rw [he]; exact hν₂ s hs
  -- component-wise bound on `p − Fop p`
  have hcomp1 : ∀ t : Set.Icc (1:ℝ) (Real.exp 1),
      |(p - P.Fop f g hf hg p).fst t|
        ≤ P.M * ε₁ / Real.Gamma (P.α₁ + 1) + P.W₁ * ε₂ / Real.Gamma (P.α₂ + 1) := by
    intro t
    have hval : (p - P.Fop f g hf hg p).fst t
        = P.Φ₁ (fun s => ext p.fst s - ext p.fst s) (fun s => ext p.snd s - ext p.snd s)
            (fun s => (f s (ext p.fst s) (ext p.snd s) + ν₁ s) - f s (ext p.fst s) (ext p.snd s))
            (fun s => (g s (ext p.fst s) (ext p.snd s) + ν₂ s) - g s (ext p.fst s) (ext p.snd s))
            ↑t := by
      have e1 : (p - P.Fop f g hf hg p).fst t = p.fst t - (P.Fop f g hf hg p).fst t := by
        rw [WithLp.sub_fst, sub_apply]
      rw [e1, hpx t, Fop_fst_apply]
      exact P.Φ₁_sub cu cu cv cv hc1p hc1 hc2p hc2 t.2
    rw [hval]
    refine (P.abs_Φ₁_le hΔ (cu.sub cu) (cv.sub cv) (hc1p.sub hc1) (hc2p.sub hc2)
      hbu0 hbv0 hbh1 hbh2 t.2).trans_eq ?_
    ring
  have hcomp2 : ∀ t : Set.Icc (1:ℝ) (Real.exp 1),
      |(p - P.Fop f g hf hg p).snd t|
        ≤ P.M * ε₂ / Real.Gamma (P.α₂ + 1) + P.W₂ * ε₁ / Real.Gamma (P.α₁ + 1) := by
    intro t
    have hval : (p - P.Fop f g hf hg p).snd t
        = P.Φ₂ (fun s => ext p.fst s - ext p.fst s) (fun s => ext p.snd s - ext p.snd s)
            (fun s => (f s (ext p.fst s) (ext p.snd s) + ν₁ s) - f s (ext p.fst s) (ext p.snd s))
            (fun s => (g s (ext p.fst s) (ext p.snd s) + ν₂ s) - g s (ext p.fst s) (ext p.snd s))
            ↑t := by
      have e1 : (p - P.Fop f g hf hg p).snd t = p.snd t - (P.Fop f g hf hg p).snd t := by
        rw [WithLp.sub_snd, sub_apply]
      rw [e1, hpy t, Fop_snd_apply]
      exact P.Φ₂_sub cu cu cv cv hc1p hc1 hc2p hc2 t.2
    rw [hval]
    refine (P.abs_Φ₂_le hΔ (cu.sub cu) (cv.sub cv) (hc1p.sub hc1) (hc2p.sub hc2)
      hbu0 hbv0 hbh1 hbh2 t.2).trans_eq ?_
    ring
  -- turn into a bound on `‖p − Fop p‖`
  have hR1 : (0:ℝ) ≤ P.M * ε₁ / Real.Gamma (P.α₁ + 1) + P.W₁ * ε₂ / Real.Gamma (P.α₂ + 1) :=
    add_nonneg (div_nonneg (mul_nonneg P.M_nonneg hε₁) hΓ₁.le)
      (div_nonneg (mul_nonneg P.W₁_nonneg hε₂) hΓ₂.le)
  have hR2 : (0:ℝ) ≤ P.M * ε₂ / Real.Gamma (P.α₂ + 1) + P.W₂ * ε₁ / Real.Gamma (P.α₁ + 1) :=
    add_nonneg (div_nonneg (mul_nonneg P.M_nonneg hε₂) hΓ₂.le)
      (div_nonneg (mul_nonneg P.W₂_nonneg hε₁) hΓ₁.le)
  have hpfp : ‖p - P.Fop f g hf hg p‖
      ≤ (P.M * ε₁ / Real.Gamma (P.α₁ + 1) + P.W₁ * ε₂ / Real.Gamma (P.α₂ + 1))
        + (P.M * ε₂ / Real.Gamma (P.α₂ + 1) + P.W₂ * ε₁ / Real.Gamma (P.α₁ + 1)) := by
    rw [WithLp.prod_norm_eq_of_L1]
    exact add_le_add ((ContinuousMap.norm_le _ hR1).mpr hcomp1)
      ((ContinuousMap.norm_le _ hR2).mpr hcomp2)
  -- a-posteriori contraction estimate
  have hlip := P.Fop_lipschitz hΔ hL hLbar hf hg hfL hgL p q
  rw [hq] at hlip
  have htri : ‖p - q‖ ≤ ‖p - P.Fop f g hf hg p‖ + ‖P.Fop f g hf hg p - q‖ := by
    rw [← sub_add_sub_cancel p (P.Fop f g hf hg p) q]
    exact norm_add_le _ _
  have hcomb : ‖p - q‖ ≤ ‖p - P.Fop f g hf hg p‖ + P.Ξ L Lbar * ‖p - q‖ := by
    linarith [htri, hlip]
  have hone : (1 - P.Ξ L Lbar) * ‖p - q‖ ≤ ‖p - P.Fop f g hf hg p‖ := by
    rw [sub_mul, one_mul]; linarith [hcomb]
  -- divide by `1 − Ξ > 0` and identify the constant
  have hdiv : ‖p - q‖
      ≤ ((P.M * ε₁ / Real.Gamma (P.α₁ + 1) + P.W₁ * ε₂ / Real.Gamma (P.α₂ + 1))
          + (P.M * ε₂ / Real.Gamma (P.α₂ + 1) + P.W₂ * ε₁ / Real.Gamma (P.α₁ + 1)))
        / (1 - P.Ξ L Lbar) := by
    rw [le_div_iff₀ h1mΞ, mul_comm]
    exact hone.trans hpfp
  refine hdiv.trans_eq ?_
  unfold c_f c_g
  field_simp
  ring

/-- **Corollary (paper's form, Def. 2.9).** Under the Ulam–Hyers hypotheses there is a *unique*
genuine solution `q`, and `p` is within `c_f·ε₁ + c_g·ε₂` of it. -/
theorem ulamHyers_exists (hΔ : P.Δ ≠ 0)
    {f g : ℝ → ℝ → ℝ → ℝ} {L Lbar : ℝ} (hL : 0 ≤ L) (hLbar : 0 ≤ Lbar)
    (hf : JointCont f) (hg : JointCont g) (hfL : LipOn f L) (hgL : LipOn g Lbar)
    (hΞ : P.Ξ L Lbar < 1)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) {ν₁ ν₂ : ℝ → ℝ}
    (hν₁c : ContinuousOn ν₁ (Set.Icc 1 (Real.exp 1)))
    (hν₂c : ContinuousOn ν₂ (Set.Icc 1 (Real.exp 1)))
    (hν₁ : ∀ s ∈ Set.Icc (1:ℝ) (Real.exp 1), |ν₁ s| ≤ ε₁)
    (hν₂ : ∀ s ∈ Set.Icc (1:ℝ) (Real.exp 1), |ν₂ s| ≤ ε₂)
    (p : Pair)
    (hpx : ∀ t : Set.Icc (1:ℝ) (Real.exp 1),
        p.fst t = P.Φ₁ (ext p.fst) (ext p.snd)
          (fun s => f s (ext p.fst s) (ext p.snd s) + ν₁ s)
          (fun s => g s (ext p.fst s) (ext p.snd s) + ν₂ s) ↑t)
    (hpy : ∀ t : Set.Icc (1:ℝ) (Real.exp 1),
        p.snd t = P.Φ₂ (ext p.fst) (ext p.snd)
          (fun s => f s (ext p.fst s) (ext p.snd s) + ν₁ s)
          (fun s => g s (ext p.fst s) (ext p.snd s) + ν₂ s) ↑t) :
    ∃! q : Pair, P.Fop f g hf hg q = q
      ∧ ‖p - q‖ ≤ P.c_f L Lbar * ε₁ + P.c_g L Lbar * ε₂ := by
  obtain ⟨q, hqfix, hquniq⟩ := P.exists_unique_fixedPoint hΔ hL hLbar hf hg hfL hgL hΞ
  refine ⟨q, ⟨hqfix, P.ulamHyers hΔ hL hLbar hf hg hfL hgL hΞ hε₁ hε₂ hν₁c hν₂c hν₁ hν₂
    p q hqfix hpx hpy⟩, ?_⟩
  rintro q' ⟨hq'fix, -⟩
  exact hquniq q' hq'fix

/-- **Generalized Ulam–Hyers stability.** The error bound `β(ε₁,ε₂) = c_f·ε₁ + c_g·ε₂` is a
continuous function of the defects, vanishing at the origin, and it controls the distance from the
approximate solution `p` to the exact solution `q`.  (This is the generalized-UH form: the constant
bound of Thm 4.1 is exhibited as `β(ε)` with `β` continuous and `β(0) = 0`.) -/
theorem generalizedUlamHyers (hΔ : P.Δ ≠ 0)
    {f g : ℝ → ℝ → ℝ → ℝ} {L Lbar : ℝ} (hL : 0 ≤ L) (hLbar : 0 ≤ Lbar)
    (hf : JointCont f) (hg : JointCont g) (hfL : LipOn f L) (hgL : LipOn g Lbar)
    (hΞ : P.Ξ L Lbar < 1)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) {ν₁ ν₂ : ℝ → ℝ}
    (hν₁c : ContinuousOn ν₁ (Set.Icc 1 (Real.exp 1)))
    (hν₂c : ContinuousOn ν₂ (Set.Icc 1 (Real.exp 1)))
    (hν₁ : ∀ s ∈ Set.Icc (1:ℝ) (Real.exp 1), |ν₁ s| ≤ ε₁)
    (hν₂ : ∀ s ∈ Set.Icc (1:ℝ) (Real.exp 1), |ν₂ s| ≤ ε₂)
    (p q : Pair) (hq : P.Fop f g hf hg q = q)
    (hpx : ∀ t : Set.Icc (1:ℝ) (Real.exp 1),
        p.fst t = P.Φ₁ (ext p.fst) (ext p.snd)
          (fun s => f s (ext p.fst s) (ext p.snd s) + ν₁ s)
          (fun s => g s (ext p.fst s) (ext p.snd s) + ν₂ s) ↑t)
    (hpy : ∀ t : Set.Icc (1:ℝ) (Real.exp 1),
        p.snd t = P.Φ₂ (ext p.fst) (ext p.snd)
          (fun s => f s (ext p.fst s) (ext p.snd s) + ν₁ s)
          (fun s => g s (ext p.fst s) (ext p.snd s) + ν₂ s) ↑t) :
    Continuous (fun e : ℝ × ℝ => P.c_f L Lbar * e.1 + P.c_g L Lbar * e.2)
      ∧ P.c_f L Lbar * (0:ℝ) + P.c_g L Lbar * (0:ℝ) = 0
      ∧ ‖p - q‖ ≤ P.c_f L Lbar * ε₁ + P.c_g L Lbar * ε₂ :=
  ⟨(continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd),
    by ring,
    P.ulamHyers hΔ hL hLbar hf hg hfL hgL hΞ hε₁ hε₂ hν₁c hν₂c hν₁ hν₂ p q hq hpx hpy⟩

/-- **Theorem 4.3 (Ulam–Hyers–Rassias stability, integral form).** With a `φ`-weighted perturbation
`|νᵢ| ≤ εᵢ·φᵢ` (inequality (2.3)) and each `φᵢ` increasing and continuous (the monotonicity part of
(H3)), the approximate solution `p` is within `c_f·ε₁·φ₁(e) + c_g·ε₂·φ₂(e)` of the exact solution `q`
(Def. 2.11 form, with `φ(e)` in place of the paper's dimensionally inconsistent pointwise `φ(t)`).
The integral condition `ᴴI^α φ ≤ λ_φ φ` of (H3) is not needed in the sup-norm formulation. -/
theorem ulamHyersRassias (hΔ : P.Δ ≠ 0)
    {f g : ℝ → ℝ → ℝ → ℝ} {L Lbar : ℝ} (hL : 0 ≤ L) (hLbar : 0 ≤ Lbar)
    (hf : JointCont f) (hg : JointCont g) (hfL : LipOn f L) (hgL : LipOn g Lbar)
    (hΞ : P.Ξ L Lbar < 1)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) {φ₁ φ₂ ν₁ ν₂ : ℝ → ℝ}
    (hφ₁ : MonotoneOn φ₁ (Set.Icc 1 (Real.exp 1)))
    (hφ₂ : MonotoneOn φ₂ (Set.Icc 1 (Real.exp 1)))
    (hν₁c : ContinuousOn ν₁ (Set.Icc 1 (Real.exp 1)))
    (hν₂c : ContinuousOn ν₂ (Set.Icc 1 (Real.exp 1)))
    (hν₁ : ∀ s ∈ Set.Icc (1:ℝ) (Real.exp 1), |ν₁ s| ≤ ε₁ * φ₁ s)
    (hν₂ : ∀ s ∈ Set.Icc (1:ℝ) (Real.exp 1), |ν₂ s| ≤ ε₂ * φ₂ s)
    (p q : Pair) (hq : P.Fop f g hf hg q = q)
    (hpx : ∀ t : Set.Icc (1:ℝ) (Real.exp 1),
        p.fst t = P.Φ₁ (ext p.fst) (ext p.snd)
          (fun s => f s (ext p.fst s) (ext p.snd s) + ν₁ s)
          (fun s => g s (ext p.fst s) (ext p.snd s) + ν₂ s) ↑t)
    (hpy : ∀ t : Set.Icc (1:ℝ) (Real.exp 1),
        p.snd t = P.Φ₂ (ext p.fst) (ext p.snd)
          (fun s => f s (ext p.fst s) (ext p.snd s) + ν₁ s)
          (fun s => g s (ext p.fst s) (ext p.snd s) + ν₂ s) ↑t) :
    ‖p - q‖ ≤ P.c_f L Lbar * (ε₁ * φ₁ (Real.exp 1))
            + P.c_g L Lbar * (ε₂ * φ₂ (Real.exp 1)) := by
  have he : (Real.exp 1) ∈ Set.Icc (1:ℝ) (Real.exp 1) := ⟨one_le_exp_one, le_refl _⟩
  -- bound each `νᵢ` by `εᵢ·φᵢ(e)` using monotonicity of `φᵢ`
  have hν₁e : ∀ s ∈ Set.Icc (1:ℝ) (Real.exp 1), |ν₁ s| ≤ ε₁ * φ₁ (Real.exp 1) := fun s hs =>
    (hν₁ s hs).trans (mul_le_mul_of_nonneg_left (hφ₁ hs he hs.2) hε₁)
  have hν₂e : ∀ s ∈ Set.Icc (1:ℝ) (Real.exp 1), |ν₂ s| ≤ ε₂ * φ₂ (Real.exp 1) := fun s hs =>
    (hν₂ s hs).trans (mul_le_mul_of_nonneg_left (hφ₂ hs he hs.2) hε₂)
  have h1 : (0:ℝ) ≤ ε₁ * φ₁ (Real.exp 1) := le_trans (abs_nonneg _) (hν₁e (Real.exp 1) he)
  have h2 : (0:ℝ) ≤ ε₂ * φ₂ (Real.exp 1) := le_trans (abs_nonneg _) (hν₂e (Real.exp 1) he)
  exact P.ulamHyers hΔ hL hLbar hf hg hfL hgL hΞ h1 h2 hν₁c hν₂c hν₁e hν₂e p q hq hpx hpy

/-- **Generalized Ulam–Hyers–Rassias stability (Def. 2.12).** The `ε = 1` case: an unweighted
`φ`-dominated perturbation `|νᵢ| ≤ φᵢ` (inequality (2.2)) gives `‖p − q‖ ≤ c_f·φ₁(e) + c_g·φ₂(e)`. -/
theorem generalizedUlamHyersRassias (hΔ : P.Δ ≠ 0)
    {f g : ℝ → ℝ → ℝ → ℝ} {L Lbar : ℝ} (hL : 0 ≤ L) (hLbar : 0 ≤ Lbar)
    (hf : JointCont f) (hg : JointCont g) (hfL : LipOn f L) (hgL : LipOn g Lbar)
    (hΞ : P.Ξ L Lbar < 1) {φ₁ φ₂ ν₁ ν₂ : ℝ → ℝ}
    (hφ₁ : MonotoneOn φ₁ (Set.Icc 1 (Real.exp 1)))
    (hφ₂ : MonotoneOn φ₂ (Set.Icc 1 (Real.exp 1)))
    (hν₁c : ContinuousOn ν₁ (Set.Icc 1 (Real.exp 1)))
    (hν₂c : ContinuousOn ν₂ (Set.Icc 1 (Real.exp 1)))
    (hν₁ : ∀ s ∈ Set.Icc (1:ℝ) (Real.exp 1), |ν₁ s| ≤ φ₁ s)
    (hν₂ : ∀ s ∈ Set.Icc (1:ℝ) (Real.exp 1), |ν₂ s| ≤ φ₂ s)
    (p q : Pair) (hq : P.Fop f g hf hg q = q)
    (hpx : ∀ t : Set.Icc (1:ℝ) (Real.exp 1),
        p.fst t = P.Φ₁ (ext p.fst) (ext p.snd)
          (fun s => f s (ext p.fst s) (ext p.snd s) + ν₁ s)
          (fun s => g s (ext p.fst s) (ext p.snd s) + ν₂ s) ↑t)
    (hpy : ∀ t : Set.Icc (1:ℝ) (Real.exp 1),
        p.snd t = P.Φ₂ (ext p.fst) (ext p.snd)
          (fun s => f s (ext p.fst s) (ext p.snd s) + ν₁ s)
          (fun s => g s (ext p.fst s) (ext p.snd s) + ν₂ s) ↑t) :
    ‖p - q‖ ≤ P.c_f L Lbar * φ₁ (Real.exp 1) + P.c_g L Lbar * φ₂ (Real.exp 1) := by
  have hν₁' : ∀ s ∈ Set.Icc (1:ℝ) (Real.exp 1), |ν₁ s| ≤ (1:ℝ) * φ₁ s := fun s hs => by
    rw [one_mul]; exact hν₁ s hs
  have hν₂' : ∀ s ∈ Set.Icc (1:ℝ) (Real.exp 1), |ν₂ s| ≤ (1:ℝ) * φ₂ s := fun s hs => by
    rw [one_mul]; exact hν₂ s hs
  have h := P.ulamHyersRassias hΔ hL hLbar hf hg hfL hgL hΞ zero_le_one zero_le_one
    hφ₁ hφ₂ hν₁c hν₂c hν₁' hν₂' p q hq hpx hpy
  simpa using h

end BVPData
end HadamardFc
