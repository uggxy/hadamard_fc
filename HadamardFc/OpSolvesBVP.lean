import HadamardFc.OpBanach
import HadamardFc.HadLemma31AC
import HadamardFc.HadShapeC1
import HadamardFc.HadForcingAC

/-!
# The fixed point solves the BVP (5.3b) and the headline existence/uniqueness theorem

Phase 5.3b, **non-vacuity**. Under (H1) joint continuity, (H2) Lipschitz, `Ξ < 1`, `Δ ≠ 0` and
`f, g` **jointly `C¹`**, the Phase-3 Banach fixed point of `Fop` solves the coupled Hilfer–Hadamard
BVP (1.1)–(1.2) and has the sharp Hilfer regularity. The forcing `h = f(·,u,v)` is only
**absolutely continuous** at `t = 1` (since `u′ ∼ (log t)^{γ-2}` blows up): it is `HadamardAC`, via
`shape_hadamardAC` (the Φ-shape of `u,v` is `HadamardAC`) and `comp_jointC1_hadamardAC` (a jointly-
`C¹` nonlinearity composed with `HadamardAC` arguments is `HadamardAC`). We then discharge
`lemma31_mpr_ac` (Lemma 3.1 `⟸` with AC forcing).
-/

namespace HadamardFc

open scoped Real
open Set MeasureTheory

namespace BVPData
variable (P : BVPData)

/-- **Phase 5.3b (non-vacuity).** Any fixed point `p` of `Fop` (with `f,g` jointly `C¹`) yields a
genuine solution `(u,v) = (ext p.fst, ext p.snd)` of the BVP (1.1)–(1.2) together with the sharp
Hilfer regularity of both components. -/
theorem fixedPoint_solvesBVP (hΔ : P.Δ ≠ 0) {f g : ℝ → ℝ → ℝ → ℝ}
    (hf : JointCont f) (hg : JointCont g)
    (hf1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ => f q.1 q.2.1 q.2.2)
      (Set.Icc 1 (Real.exp 1) ×ˢ (Set.univ : Set (ℝ × ℝ))))
    (hg1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ => g q.1 q.2.1 q.2.2)
      (Set.Icc 1 (Real.exp 1) ×ˢ (Set.univ : Set (ℝ × ℝ))))
    (hκ₁ : 0 < P.β₁ * (2 - P.α₁)) (hγ₁ : 0 < (2 - P.α₁) * (1 - P.β₁))
    (hκ₂ : 0 < P.β₂ * (2 - P.α₂)) (hγ₂ : 0 < (2 - P.α₂) * (1 - P.β₂))
    {p : Pair} (hp : P.Fop f g hf hg p = p) :
    P.SolvesBVP (fun s => f s (ext p.fst s) (ext p.snd s))
        (fun s => g s (ext p.fst s) (ext p.snd s)) (ext p.fst) (ext p.snd)
      ∧ HilferReg P.α₁ P.β₁ (ext p.fst) ∧ HilferReg P.α₂ P.β₂ (ext p.snd)
      ∧ HadamardAC (fun s => f s (ext p.fst s) (ext p.snd s))
      ∧ HadamardAC (fun s => g s (ext p.fst s) (ext p.snd s))
      ∧ (∀ t ∈ Set.Ioo 1 (Real.exp 1), ext p.fst t =
          (P.X₁ (ext p.fst) (ext p.snd) (fun s => f s (ext p.fst s) (ext p.snd s))
              (fun s => g s (ext p.fst s) (ext p.snd s))
            + P.A * P.X₂ (ext p.fst) (ext p.snd) (fun s => f s (ext p.fst s) (ext p.snd s))
              (fun s => g s (ext p.fst s) (ext p.snd s))) / P.Δ * (Real.log t) ^ (P.γ₁ - 1)
            - P.k₁ * hadInt 1 (ext p.fst) t
            + hadInt P.α₁ (fun s => f s (ext p.fst s) (ext p.snd s)) t)
      ∧ (∀ t ∈ Set.Ioo 1 (Real.exp 1), ext p.snd t =
          (P.X₂ (ext p.fst) (ext p.snd) (fun s => f s (ext p.fst s) (ext p.snd s))
              (fun s => g s (ext p.fst s) (ext p.snd s))
            + P.B * P.X₁ (ext p.fst) (ext p.snd) (fun s => f s (ext p.fst s) (ext p.snd s))
              (fun s => g s (ext p.fst s) (ext p.snd s))) / P.Δ * (Real.log t) ^ (P.γ₂ - 1)
            - P.k₂ * hadInt 1 (ext p.snd) t
            + hadInt P.α₂ (fun s => g s (ext p.fst s) (ext p.snd s)) t) := by
  have hucont : ContinuousOn (ext p.fst) (Set.Icc 1 (Real.exp 1)) := continuousOn_ext p.fst
  have hvcont : ContinuousOn (ext p.snd) (Set.Icc 1 (Real.exp 1)) := continuousOn_ext p.snd
  have hh₁cont : ContinuousOn (fun s => f s (ext p.fst s) (ext p.snd s)) (Set.Icc 1 (Real.exp 1)) :=
    continuousOn_comp_nonlin hf hucont hvcont
  have hh₂cont : ContinuousOn (fun s => g s (ext p.fst s) (ext p.snd s)) (Set.Icc 1 (Real.exp 1)) :=
    continuousOn_comp_nonlin hg hucont hvcont
  -- the fixed-point relations `u = Φ₁ …`, `v = Φ₂ …`
  have hu : ∀ t ∈ Set.Icc 1 (Real.exp 1), ext p.fst t =
      P.Φ₁ (ext p.fst) (ext p.snd) (fun s => f s (ext p.fst s) (ext p.snd s))
        (fun s => g s (ext p.fst s) (ext p.snd s)) t := by
    intro t ht
    have hcong := DFunLike.congr_fun (congrArg (fun q : Pair => q.fst) hp) ⟨t, ht⟩
    rw [ext_of_mem p.fst ht, ← hcong, Fop_fst_apply]; rfl
  have hv : ∀ t ∈ Set.Icc 1 (Real.exp 1), ext p.snd t =
      P.Φ₂ (ext p.fst) (ext p.snd) (fun s => f s (ext p.fst s) (ext p.snd s))
        (fun s => g s (ext p.fst s) (ext p.snd s)) t := by
    intro t ht
    have hcong := DFunLike.congr_fun (congrArg (fun q : Pair => q.snd) hp) ⟨t, ht⟩
    rw [ext_of_mem p.snd ht, ← hcong, Fop_snd_apply]; rfl
  -- the shape forms on `Ioo 1 e`
  have hformU : ∀ t ∈ Set.Ioo 1 (Real.exp 1), ext p.fst t =
      (P.X₁ (ext p.fst) (ext p.snd) (fun s => f s (ext p.fst s) (ext p.snd s))
          (fun s => g s (ext p.fst s) (ext p.snd s))
        + P.A * P.X₂ (ext p.fst) (ext p.snd) (fun s => f s (ext p.fst s) (ext p.snd s))
          (fun s => g s (ext p.fst s) (ext p.snd s))) / P.Δ * (Real.log t) ^ (P.γ₁ - 1)
        - P.k₁ * hadInt 1 (ext p.fst) t
        + hadInt P.α₁ (fun s => f s (ext p.fst s) (ext p.snd s)) t := by
    intro t ht; rw [hu t ⟨ht.1.le, ht.2.le⟩]; unfold BVPData.Φ₁; ring
  have hformV : ∀ t ∈ Set.Ioo 1 (Real.exp 1), ext p.snd t =
      (P.X₂ (ext p.fst) (ext p.snd) (fun s => f s (ext p.fst s) (ext p.snd s))
          (fun s => g s (ext p.fst s) (ext p.snd s))
        + P.B * P.X₁ (ext p.fst) (ext p.snd) (fun s => f s (ext p.fst s) (ext p.snd s))
          (fun s => g s (ext p.fst s) (ext p.snd s))) / P.Δ * (Real.log t) ^ (P.γ₂ - 1)
        - P.k₂ * hadInt 1 (ext p.snd) t
        + hadInt P.α₂ (fun s => g s (ext p.fst s) (ext p.snd s)) t := by
    intro t ht; rw [hv t ⟨ht.1.le, ht.2.le⟩]; unfold BVPData.Φ₂; ring
  -- `γᵢ > 1`
  have hγ₁pos : (1 : ℝ) < P.γ₁ := by
    rw [show P.γ₁ = P.α₁ + 2 * P.β₁ - P.α₁ * P.β₁ from rfl]
    nlinarith [P.hα₁.1, P.hα₁.2, P.hβ₁.1,
      mul_nonneg P.hβ₁.1 (show (0:ℝ) ≤ 2 - P.α₁ by linarith [P.hα₁.2])]
  have hγ₂pos : (1 : ℝ) < P.γ₂ := by
    rw [show P.γ₂ = P.α₂ + 2 * P.β₂ - P.α₂ * P.β₂ from rfl]
    nlinarith [P.hα₂.1, P.hα₂.2, P.hβ₂.1,
      mul_nonneg P.hβ₂.1 (show (0:ℝ) ≤ 2 - P.α₂ by linarith [P.hα₂.2])]
  -- `u, v` are `HadamardAC` (shape), hence so are the forcings `f(·,u,v)`, `g(·,u,v)`
  have hu_had : HadamardAC (ext p.fst) :=
    shape_hadamardAC P.hα₁.1 hγ₁pos hucont hh₁cont hformU
  have hv_had : HadamardAC (ext p.snd) :=
    shape_hadamardAC P.hα₂.1 hγ₂pos hvcont hh₂cont hformV
  have hh₁ : HadamardAC (fun s => f s (ext p.fst s) (ext p.snd s)) :=
    comp_jointC1_hadamardAC hf1 hu_had hv_had
  have hh₂ : HadamardAC (fun s => g s (ext p.fst s) (ext p.snd s)) :=
    comp_jointC1_hadamardAC hg1 hu_had hv_had
  obtain ⟨hsolve, hr1, hr2⟩ :=
    P.lemma31_mpr_ac hΔ hκ₁ hγ₁ hκ₂ hγ₂ hh₁ hh₂ hucont hvcont hu hv
  exact ⟨hsolve, hr1, hr2, hh₁, hh₂, hformU, hformV⟩

/-- **Headline existence theorem (5.3b).** Under (H1) `JointCont`, (H2) `LipOn`, `Ξ < 1`, `Δ ≠ 0`
and `f, g` jointly `C¹`, the coupled Hilfer–Hadamard BVP (1.1)–(1.2) has a solution `(u,v)`, namely
the (unique) Banach fixed point of `Fop`, with the sharp Hilfer regularity of both components.

Uniqueness here is **uniqueness among fixed points of `Fop`** (the second conjunct). Uniqueness
*among all BVP solutions* is a separate statement that requires Lemma 3.1 `⟹` (`lemma31_mp`,
Phase 5.3c): a solution of the BVP must coincide with a fixed point of `Fop`. -/
theorem exists_unique_solution (hΔ : P.Δ ≠ 0) {f g : ℝ → ℝ → ℝ → ℝ} {L Lbar : ℝ}
    (hL : 0 ≤ L) (hLbar : 0 ≤ Lbar) (hf : JointCont f) (hg : JointCont g)
    (hfL : LipOn f L) (hgL : LipOn g Lbar)
    (hf1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ => f q.1 q.2.1 q.2.2)
      (Set.Icc 1 (Real.exp 1) ×ˢ (Set.univ : Set (ℝ × ℝ))))
    (hg1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ => g q.1 q.2.1 q.2.2)
      (Set.Icc 1 (Real.exp 1) ×ˢ (Set.univ : Set (ℝ × ℝ))))
    (hκ₁ : 0 < P.β₁ * (2 - P.α₁)) (hγ₁ : 0 < (2 - P.α₁) * (1 - P.β₁))
    (hκ₂ : 0 < P.β₂ * (2 - P.α₂)) (hγ₂ : 0 < (2 - P.α₂) * (1 - P.β₂))
    (hΞ : P.Ξ L Lbar < 1) :
    ∃ p : Pair,
      (P.Fop f g hf hg p = p ∧ ∀ q : Pair, P.Fop f g hf hg q = q → q = p)
      ∧ P.SolvesBVP (fun s => f s (ext p.fst s) (ext p.snd s))
          (fun s => g s (ext p.fst s) (ext p.snd s)) (ext p.fst) (ext p.snd)
      ∧ HilferReg P.α₁ P.β₁ (ext p.fst) ∧ HilferReg P.α₂ P.β₂ (ext p.snd) := by
  obtain ⟨p, hp, huniq⟩ := P.exists_unique_fixedPoint hΔ hL hLbar hf hg hfL hgL hΞ
  obtain ⟨hsolve, hr1, hr2, _, _, _, _⟩ :=
    P.fixedPoint_solvesBVP hΔ hf hg hf1 hg1 hκ₁ hγ₁ hκ₂ hγ₂ hp
  exact ⟨p, ⟨hp, huniq⟩, hsolve, hr1, hr2⟩

end BVPData
end HadamardFc
