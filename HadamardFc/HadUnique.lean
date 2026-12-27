import HadamardFc.OpSolvesBVP
import HadamardFc.HadLemma31Mp
import HadamardFc.HadDeltaReg

/-!
# Headline existence & uniqueness in `SolClass` (Phase 5.3c)

Combining the existence side (`fixedPoint_solvesBVP`, now landing in `SolClass`) with Lemma 3.1 `⟹`
(`lemma31_mp`), we obtain the paper's main result in the sharp form: under (H1), (H2), `Ξ < 1`,
`Δ ≠ 0` and jointly-`C¹` nonlinearities, the coupled Hilfer–Hadamard BVP (1.1)–(1.2) has a `SolClass`
solution, unique on the domain `J = [1,e]` among all `SolClass` solutions.

The uniqueness bridge: a second `SolClass` solution `(u',v')` satisfies, by `lemma31_mp`, the
fixed-point equation `u' = F₁(u',v')`, `v' = F₂(u',v')` on `[1,e]`; bundling `u',v'` as a `Pair` makes
it a fixed point of `Fop`, so by uniqueness of the Banach fixed point it equals the existence solution
on `[1,e]`. This needs only that `F₁,F₂` depend on their arguments through `[1,e]`-values
(`F₁_congr_EqOn` / `F₂_congr_EqOn`).
-/

namespace HadamardFc

open scoped Real BigOperators
open Set MeasureTheory

namespace BVPData
variable (P : BVPData)

/-- `Φ₁` depends on its four function arguments only through their values on `[1,e]`. -/
lemma Φ₁_congr_EqOn {u v h₁ h₂ u' v' h₁' h₂' : ℝ → ℝ}
    (hu : Set.EqOn u u' (Set.Icc 1 (Real.exp 1))) (hv : Set.EqOn v v' (Set.Icc 1 (Real.exp 1)))
    (hh₁ : Set.EqOn h₁ h₁' (Set.Icc 1 (Real.exp 1))) (hh₂ : Set.EqOn h₂ h₂' (Set.Icc 1 (Real.exp 1)))
    {t : ℝ} (ht : t ∈ Set.Icc 1 (Real.exp 1)) :
    P.Φ₁ u v h₁ h₂ t = P.Φ₁ u' v' h₁' h₂' t := by
  have hmem_e : Real.exp 1 ∈ Set.Icc 1 (Real.exp 1) := ⟨one_le_exp_one, le_refl _⟩
  -- pointwise `hadInt` congruence from an `EqOn` on `[1,e]`
  have cI : ∀ (ν : ℝ) (w w' : ℝ → ℝ), Set.EqOn w w' (Set.Icc 1 (Real.exp 1)) →
      ∀ r ∈ Set.Icc 1 (Real.exp 1), hadInt ν w r = hadInt ν w' r := fun ν w w' hw r hr =>
    hadInt_congr_Ioo hr.1 (fun s hs => hw ⟨hs.1.le, (le_of_lt hs.2).trans hr.2⟩)
  have hX₁ : P.X₁ u v h₁ h₂ = P.X₁ u' v' h₁' h₂' := by
    unfold BVPData.X₁
    rw [cI 1 u u' hu _ hmem_e, cI P.α₁ h₁ h₁' hh₁ _ hmem_e]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    congr 1
    refine rlInt_congr (P.hθ i).1 (fun s hs => ?_)
    have hs' : s ∈ Set.Icc 1 (Real.exp 1) := Set.Icc_subset_Icc_right (P.hθ i).2 hs
    rw [cI 1 v v' hv s hs', cI P.α₂ h₂ h₂' hh₂ s hs']
  have hX₂ : P.X₂ u v h₁ h₂ = P.X₂ u' v' h₁' h₂' := by
    unfold BVPData.X₂
    rw [cI 1 v v' hv _ hmem_e, cI P.α₂ h₂ h₂' hh₂ _ hmem_e]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    refine rlInt_congr (P.hη j).1 (fun s hs => ?_)
    have hs' : s ∈ Set.Icc 1 (Real.exp 1) := Set.Icc_subset_Icc_right (P.hη j).2 hs
    rw [cI 1 u u' hu s hs', cI P.α₁ h₁ h₁' hh₁ s hs']
  unfold BVPData.Φ₁
  rw [cI 1 u u' hu t ht, cI P.α₁ h₁ h₁' hh₁ t ht, hX₁, hX₂]

/-- `Φ₂` depends on its four function arguments only through their values on `[1,e]`. -/
lemma Φ₂_congr_EqOn {u v h₁ h₂ u' v' h₁' h₂' : ℝ → ℝ}
    (hu : Set.EqOn u u' (Set.Icc 1 (Real.exp 1))) (hv : Set.EqOn v v' (Set.Icc 1 (Real.exp 1)))
    (hh₁ : Set.EqOn h₁ h₁' (Set.Icc 1 (Real.exp 1))) (hh₂ : Set.EqOn h₂ h₂' (Set.Icc 1 (Real.exp 1)))
    {t : ℝ} (ht : t ∈ Set.Icc 1 (Real.exp 1)) :
    P.Φ₂ u v h₁ h₂ t = P.Φ₂ u' v' h₁' h₂' t := by
  have hmem_e : Real.exp 1 ∈ Set.Icc 1 (Real.exp 1) := ⟨one_le_exp_one, le_refl _⟩
  have cI : ∀ (ν : ℝ) (w w' : ℝ → ℝ), Set.EqOn w w' (Set.Icc 1 (Real.exp 1)) →
      ∀ r ∈ Set.Icc 1 (Real.exp 1), hadInt ν w r = hadInt ν w' r := fun ν w w' hw r hr =>
    hadInt_congr_Ioo hr.1 (fun s hs => hw ⟨hs.1.le, (le_of_lt hs.2).trans hr.2⟩)
  have hX₁ : P.X₁ u v h₁ h₂ = P.X₁ u' v' h₁' h₂' := by
    unfold BVPData.X₁
    rw [cI 1 u u' hu _ hmem_e, cI P.α₁ h₁ h₁' hh₁ _ hmem_e]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    congr 1
    refine rlInt_congr (P.hθ i).1 (fun s hs => ?_)
    have hs' : s ∈ Set.Icc 1 (Real.exp 1) := Set.Icc_subset_Icc_right (P.hθ i).2 hs
    rw [cI 1 v v' hv s hs', cI P.α₂ h₂ h₂' hh₂ s hs']
  have hX₂ : P.X₂ u v h₁ h₂ = P.X₂ u' v' h₁' h₂' := by
    unfold BVPData.X₂
    rw [cI 1 v v' hv _ hmem_e, cI P.α₂ h₂ h₂' hh₂ _ hmem_e]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    refine rlInt_congr (P.hη j).1 (fun s hs => ?_)
    have hs' : s ∈ Set.Icc 1 (Real.exp 1) := Set.Icc_subset_Icc_right (P.hη j).2 hs
    rw [cI 1 u u' hu s hs', cI P.α₁ h₁ h₁' hh₁ s hs']
  unfold BVPData.Φ₂
  rw [cI 1 v v' hv t ht, cI P.α₂ h₂ h₂' hh₂ t ht, hX₁, hX₂]

/-- `F₁ = Φ₁(·,·,f(·,u,v),g(·,u,v))` depends on `u,v` only through their `[1,e]`-values. -/
lemma F₁_congr_EqOn {f g : ℝ → ℝ → ℝ → ℝ} {u v u' v' : ℝ → ℝ}
    (hu : Set.EqOn u u' (Set.Icc 1 (Real.exp 1))) (hv : Set.EqOn v v' (Set.Icc 1 (Real.exp 1)))
    {t : ℝ} (ht : t ∈ Set.Icc 1 (Real.exp 1)) :
    P.F₁ f g u v t = P.F₁ f g u' v' t :=
  P.Φ₁_congr_EqOn hu hv (fun s hs => by simp only [hu hs, hv hs]) (fun s hs => by simp only [hu hs, hv hs]) ht

/-- `F₂` depends on `u,v` only through their `[1,e]`-values. -/
lemma F₂_congr_EqOn {f g : ℝ → ℝ → ℝ → ℝ} {u v u' v' : ℝ → ℝ}
    (hu : Set.EqOn u u' (Set.Icc 1 (Real.exp 1))) (hv : Set.EqOn v v' (Set.Icc 1 (Real.exp 1)))
    {t : ℝ} (ht : t ∈ Set.Icc 1 (Real.exp 1)) :
    P.F₂ f g u v t = P.F₂ f g u' v' t :=
  P.Φ₂_congr_EqOn hu hv (fun s hs => by simp only [hu hs, hv hs]) (fun s hs => by simp only [hu hs, hv hs]) ht

/-- **Existence and uniqueness in `SolClass` (headline).** Under (H1) `JointCont`, (H2) `LipOn`,
`Ξ < 1`, `Δ ≠ 0`, and `f,g` jointly `C¹`, the coupled Hilfer–Hadamard BVP (1.1)–(1.2) has a solution
`(u,v)` in `SolClass`, and it is the unique `SolClass` solution on the domain `J = [1,e]`. -/
theorem exists_unique_solClass (hΔ : P.Δ ≠ 0) {f g : ℝ → ℝ → ℝ → ℝ} {L Lbar : ℝ}
    (hL : 0 ≤ L) (hLbar : 0 ≤ Lbar) (hf : JointCont f) (hg : JointCont g)
    (hfL : LipOn f L) (hgL : LipOn g Lbar)
    (hf1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ => f q.1 q.2.1 q.2.2)
      (Set.Icc 1 (Real.exp 1) ×ˢ (Set.univ : Set (ℝ × ℝ))))
    (hg1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ => g q.1 q.2.1 q.2.2)
      (Set.Icc 1 (Real.exp 1) ×ˢ (Set.univ : Set (ℝ × ℝ))))
    (hκ₁ : 0 < P.β₁ * (2 - P.α₁)) (hγ₁ : 0 < (2 - P.α₁) * (1 - P.β₁))
    (hκ₂ : 0 < P.β₂ * (2 - P.α₂)) (hγ₂ : 0 < (2 - P.α₂) * (1 - P.β₂))
    (hΞ : P.Ξ L Lbar < 1) :
    ∃ u v : ℝ → ℝ,
      P.SolClass u v
      ∧ P.SolvesBVP (fun s => f s (u s) (v s)) (fun s => g s (u s) (v s)) u v
      ∧ ∀ u' v' : ℝ → ℝ, P.SolClass u' v' →
          P.SolvesBVP (fun s => f s (u' s) (v' s)) (fun s => g s (u' s) (v' s)) u' v' →
          Set.EqOn u' u (Set.Icc 1 (Real.exp 1))
            ∧ Set.EqOn v' v (Set.Icc 1 (Real.exp 1)) := by
  obtain ⟨p, hp, huniq⟩ := P.exists_unique_fixedPoint hΔ hL hLbar hf hg hfL hgL hΞ
  obtain ⟨hsolve, hr1, hr2, hhad1, hhad2, hformU, hformV⟩ :=
    P.fixedPoint_solvesBVP hΔ hf hg hf1 hg1 hκ₁ hγ₁ hκ₂ hγ₂ hp
  -- `DeltaAC` of the fixed-point shape, via `shape_delta_hadamardAC`/`shape_delta_eq`
  have hγ₁pos : (1 : ℝ) < P.γ₁ := by
    rw [show P.γ₁ = P.α₁ + 2 * P.β₁ - P.α₁ * P.β₁ from rfl]
    nlinarith [P.hα₁.1, P.hα₁.2, P.hβ₁.1,
      mul_nonneg P.hβ₁.1 (show (0:ℝ) ≤ 2 - P.α₁ by linarith [P.hα₁.2])]
  have hγ₂pos : (1 : ℝ) < P.γ₂ := by
    rw [show P.γ₂ = P.α₂ + 2 * P.β₂ - P.α₂ * P.β₂ from rfl]
    nlinarith [P.hα₂.1, P.hα₂.2, P.hβ₂.1,
      mul_nonneg P.hβ₂.1 (show (0:ℝ) ≤ 2 - P.α₂ by linarith [P.hα₂.2])]
  have hκ1₁ : P.β₁ * (2 - P.α₁) < 1 := by nlinarith [P.hβ₁.1, P.hβ₁.2, P.hα₁.1, P.hα₁.2]
  have hκ1₂ : P.β₂ * (2 - P.α₂) < 1 := by nlinarith [P.hβ₂.1, P.hβ₂.2, P.hα₂.1, P.hα₂.2]
  have hδ1 : DeltaAC P.α₁ P.β₁ (ext p.fst) :=
    ⟨_, shape_delta_hadamardAC rfl hγ₁pos.le P.hα₁.1 hγ₁ hκ1₁ (continuousOn_ext _) hhad1 hformU,
        shape_delta_eq rfl hγ₁pos.le P.hα₁.1 hγ₁ (continuousOn_ext _) hhad1.1 hformU⟩
  have hδ2 : DeltaAC P.α₂ P.β₂ (ext p.snd) :=
    ⟨_, shape_delta_hadamardAC rfl hγ₂pos.le P.hα₂.1 hγ₂ hκ1₂ (continuousOn_ext _) hhad2 hformV,
        shape_delta_eq rfl hγ₂pos.le P.hα₂.1 hγ₂ (continuousOn_ext _) hhad2.1 hformV⟩
  refine ⟨ext p.fst, ext p.snd,
    ⟨continuousOn_ext _, continuousOn_ext _, hr1, hr2, hδ1, hδ2⟩, hsolve, ?_⟩
  intro u' v' hcls' hsolve'
  obtain ⟨hu'cont, hv'cont, hreg₁', hreg₂', hδ₁', hδ₂'⟩ := hcls'
  -- forcings are continuous (H1 + continuity of `u',v'`)
  have hh₁'cont : ContinuousOn (fun s => f s (u' s) (v' s)) (Set.Icc 1 (Real.exp 1)) :=
    continuousOn_comp_nonlin hf hu'cont hv'cont
  have hh₂'cont : ContinuousOn (fun s => g s (u' s) (v' s)) (Set.Icc 1 (Real.exp 1)) :=
    continuousOn_comp_nonlin hg hu'cont hv'cont
  -- Lemma 3.1 `⟹`: the shape/fixed-point equation on `[1,e]`
  obtain ⟨hmpU, hmpV⟩ := P.lemma31_mp hΔ hκ₁ hγ₁ hκ₂ hγ₂ hh₁'cont hh₂'cont
    hu'cont hv'cont hreg₁' hreg₂' hδ₁' hδ₂' hsolve'
  -- bundle `u',v'` into a `Pair`
  set U' : Cf := ⟨fun t : Set.Icc 1 (Real.exp 1) => u' ↑t,
    continuousOn_iff_continuous_domRestrict.mp hu'cont⟩ with hU'
  set V' : Cf := ⟨fun t : Set.Icc 1 (Real.exp 1) => v' ↑t,
    continuousOn_iff_continuous_domRestrict.mp hv'cont⟩ with hV'
  set q' : Pair := WithLp.toLp 1 (U', V') with hq'
  have hextU : Set.EqOn (ext U') u' (Set.Icc 1 (Real.exp 1)) := fun x hx => ext_of_mem U' hx
  have hextV : Set.EqOn (ext V') v' (Set.Icc 1 (Real.exp 1)) := fun x hx => ext_of_mem V' hx
  -- `q'` is a fixed point of `Fop`
  have e1 : P.F₁cm f g hf U' V' = U' := by
    ext x
    show P.F₁ f g (ext U') (ext V') ↑x = u' ↑x
    rw [P.F₁_congr_EqOn hextU hextV x.2]
    unfold BVPData.F₁
    exact (hmpU ↑x x.2).symm
  have e2 : P.F₂cm f g hg U' V' = V' := by
    ext x
    show P.F₂ f g (ext U') (ext V') ↑x = v' ↑x
    rw [P.F₂_congr_EqOn hextU hextV x.2]
    unfold BVPData.F₂
    exact (hmpV ↑x x.2).symm
  have hfix : P.Fop f g hf hg q' = q' := by
    unfold BVPData.Fop
    rw [show q'.fst = U' from rfl, show q'.snd = V' from rfl, e1, e2]
  have hqp : q' = p := huniq q' hfix
  -- conclude agreement on `[1,e]`
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [← hqp]; exact (hextU hx).symm
  · rw [← hqp]; exact (hextV hx).symm

end BVPData
end HadamardFc
