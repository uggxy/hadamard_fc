import HadamardFc.OpBound

/-!
# Linearity of the operator `Φ` (Phase 3.2)

`Φ₁, Φ₂` are linear in `(u, v, h₁, h₂)`, so each satisfies a *difference identity*
`Φᵢ p − Φᵢ q = Φᵢ (p − q)` (componentwise difference of functions).  This is the algebraic
half of the Banach contraction estimate (3.7): combined with the norm bound `abs_Φ₁_le`
(Phase 3.4) it turns a Lipschitz hypothesis on `f, g` into the constant `Ξ`.

We first record `rlInt_congr` (the RL integral sees only values on `[a,t]`) and a generic
difference lemma `rlInt_kHadSub_sub` for the inner map `s ↦ k·ᴴI¹w(s) − ᴴI^a h(s)`.
-/

namespace HadamardFc

open scoped Real BigOperators
open intervalIntegral MeasureTheory

/-- `rlInt` depends only on the values of `f` on `[a,t]`. -/
lemma rlInt_congr {a α t : ℝ} {f g : ℝ → ℝ} (hat : a ≤ t)
    (h : Set.EqOn f g (Set.Icc a t)) : rlInt a α f t = rlInt a α g t := by
  unfold rlInt
  congr 1
  refine intervalIntegral.integral_congr ?_
  intro s hs
  rw [Set.uIcc_of_le hat] at hs
  show (t - s) ^ (α - 1) * f s = (t - s) ^ (α - 1) * g s
  rw [h hs]

/-- Difference identity for the inner map under an RL boundary integral:
`I^ρ_{1⁺}[k·ᴴI¹(w−w') − ᴴI^a(h−h')](p) = I^ρ[k·ᴴI¹w − ᴴI^a h] − I^ρ[k·ᴴI¹w' − ᴴI^a h']`. -/
lemma rlInt_kHadSub_sub {k a ρ p : ℝ} {w w' h h' : ℝ → ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hp : p ∈ Set.Icc 1 (Real.exp 1))
    (hw : ContinuousOn w (Set.Icc 1 (Real.exp 1)))
    (hw' : ContinuousOn w' (Set.Icc 1 (Real.exp 1)))
    (hh : ContinuousOn h (Set.Icc 1 (Real.exp 1)))
    (hh' : ContinuousOn h' (Set.Icc 1 (Real.exp 1))) :
    rlInt 1 ρ (fun s => k * hadInt 1 (fun r => w r - w' r) s
        - hadInt a (fun r => h r - h' r) s) p
      = rlInt 1 ρ (fun s => k * hadInt 1 w s - hadInt a h s) p
        - rlInt 1 ρ (fun s => k * hadInt 1 w' s - hadInt a h' s) p := by
  obtain ⟨hp1, hpe⟩ := hp
  have hsubp : Set.Icc 1 p ⊆ Set.Icc 1 (Real.exp 1) := Set.Icc_subset_Icc_right hpe
  rw [← rlInt_sub hρ hp1
      (continuousOn_kHadSub ha hp1 (hw.mono hsubp) (hh.mono hsubp))
      (continuousOn_kHadSub ha hp1 (hw'.mono hsubp) (hh'.mono hsubp))]
  refine rlInt_congr hp1 (fun s hs => ?_)
  obtain ⟨hs1, hsp⟩ := hs
  have hsube : Set.Icc 1 s ⊆ Set.Icc 1 (Real.exp 1) :=
    Set.Icc_subset_Icc_right (le_trans hsp hpe)
  show k * hadInt 1 (fun r => w r - w' r) s - hadInt a (fun r => h r - h' r) s
      = (k * hadInt 1 w s - hadInt a h s) - (k * hadInt 1 w' s - hadInt a h' s)
  rw [hadInt_sub one_pos hs1 (hw.mono hsube) (hw'.mono hsube),
      hadInt_sub ha hs1 (hh.mono hsube) (hh'.mono hsube)]
  ring

namespace BVPData
variable (P : BVPData)

/-- Difference identity for `X₁`. -/
lemma X₁_sub {u v h₁ h₂ u' v' h₁' h₂' : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 1 (Real.exp 1)))
    (hu' : ContinuousOn u' (Set.Icc 1 (Real.exp 1)))
    (hv : ContinuousOn v (Set.Icc 1 (Real.exp 1)))
    (hv' : ContinuousOn v' (Set.Icc 1 (Real.exp 1)))
    (hh₁ : ContinuousOn h₁ (Set.Icc 1 (Real.exp 1)))
    (hh₁' : ContinuousOn h₁' (Set.Icc 1 (Real.exp 1)))
    (hh₂ : ContinuousOn h₂ (Set.Icc 1 (Real.exp 1)))
    (hh₂' : ContinuousOn h₂' (Set.Icc 1 (Real.exp 1))) :
    P.X₁ u v h₁ h₂ - P.X₁ u' v' h₁' h₂'
      = P.X₁ (fun s => u s - u' s) (fun s => v s - v' s)
          (fun s => h₁ s - h₁' s) (fun s => h₂ s - h₂' s) := by
  have h1e : (1:ℝ) ≤ Real.exp 1 := by nlinarith [Real.add_one_le_exp (1:ℝ)]
  have e1 : hadInt 1 (fun s => u s - u' s) (Real.exp 1)
      = hadInt 1 u (Real.exp 1) - hadInt 1 u' (Real.exp 1) :=
    hadInt_sub one_pos h1e hu hu'
  have e2 : hadInt P.α₁ (fun s => h₁ s - h₁' s) (Real.exp 1)
      = hadInt P.α₁ h₁ (Real.exp 1) - hadInt P.α₁ h₁' (Real.exp 1) :=
    hadInt_sub (by linarith [P.hα₁.1]) h1e hh₁ hh₁'
  have e3 : (∑ i, P.lam i * rlInt 1 (P.δ i)
          (fun s => P.k₂ * hadInt 1 (fun r => v r - v' r) s
            - hadInt P.α₂ (fun r => h₂ r - h₂' r) s) (P.θ i))
        = (∑ i, P.lam i * rlInt 1 (P.δ i)
            (fun s => P.k₂ * hadInt 1 v s - hadInt P.α₂ h₂ s) (P.θ i))
          - (∑ i, P.lam i * rlInt 1 (P.δ i)
            (fun s => P.k₂ * hadInt 1 v' s - hadInt P.α₂ h₂' s) (P.θ i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [rlInt_kHadSub_sub (by linarith [P.hα₂.1]) (P.hδ i) (P.hθ i) hv hv' hh₂ hh₂']
    ring
  unfold X₁
  rw [e1, e2, e3]
  ring

/-- Difference identity for `X₂`. -/
lemma X₂_sub {u v h₁ h₂ u' v' h₁' h₂' : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 1 (Real.exp 1)))
    (hu' : ContinuousOn u' (Set.Icc 1 (Real.exp 1)))
    (hv : ContinuousOn v (Set.Icc 1 (Real.exp 1)))
    (hv' : ContinuousOn v' (Set.Icc 1 (Real.exp 1)))
    (hh₁ : ContinuousOn h₁ (Set.Icc 1 (Real.exp 1)))
    (hh₁' : ContinuousOn h₁' (Set.Icc 1 (Real.exp 1)))
    (hh₂ : ContinuousOn h₂ (Set.Icc 1 (Real.exp 1)))
    (hh₂' : ContinuousOn h₂' (Set.Icc 1 (Real.exp 1))) :
    P.X₂ u v h₁ h₂ - P.X₂ u' v' h₁' h₂'
      = P.X₂ (fun s => u s - u' s) (fun s => v s - v' s)
          (fun s => h₁ s - h₁' s) (fun s => h₂ s - h₂' s) := by
  have h1e : (1:ℝ) ≤ Real.exp 1 := by nlinarith [Real.add_one_le_exp (1:ℝ)]
  have e1 : hadInt 1 (fun s => v s - v' s) (Real.exp 1)
      = hadInt 1 v (Real.exp 1) - hadInt 1 v' (Real.exp 1) :=
    hadInt_sub one_pos h1e hv hv'
  have e2 : hadInt P.α₂ (fun s => h₂ s - h₂' s) (Real.exp 1)
      = hadInt P.α₂ h₂ (Real.exp 1) - hadInt P.α₂ h₂' (Real.exp 1) :=
    hadInt_sub (by linarith [P.hα₂.1]) h1e hh₂ hh₂'
  have e3 : (∑ j, P.mu j * rlInt 1 (P.σ j)
          (fun s => P.k₁ * hadInt 1 (fun r => u r - u' r) s
            - hadInt P.α₁ (fun r => h₁ r - h₁' r) s) (P.η j))
        = (∑ j, P.mu j * rlInt 1 (P.σ j)
            (fun s => P.k₁ * hadInt 1 u s - hadInt P.α₁ h₁ s) (P.η j))
          - (∑ j, P.mu j * rlInt 1 (P.σ j)
            (fun s => P.k₁ * hadInt 1 u' s - hadInt P.α₁ h₁' s) (P.η j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [rlInt_kHadSub_sub (by linarith [P.hα₁.1]) (P.hσ j) (P.hη j) hu hu' hh₁ hh₁']
    ring
  unfold X₂
  rw [e1, e2, e3]
  ring

/-- Difference identity for `Φ₁` at `t ∈ [1,e]`. -/
lemma Φ₁_sub {u v h₁ h₂ u' v' h₁' h₂' : ℝ → ℝ} {t : ℝ}
    (hu : ContinuousOn u (Set.Icc 1 (Real.exp 1)))
    (hu' : ContinuousOn u' (Set.Icc 1 (Real.exp 1)))
    (hv : ContinuousOn v (Set.Icc 1 (Real.exp 1)))
    (hv' : ContinuousOn v' (Set.Icc 1 (Real.exp 1)))
    (hh₁ : ContinuousOn h₁ (Set.Icc 1 (Real.exp 1)))
    (hh₁' : ContinuousOn h₁' (Set.Icc 1 (Real.exp 1)))
    (hh₂ : ContinuousOn h₂ (Set.Icc 1 (Real.exp 1)))
    (hh₂' : ContinuousOn h₂' (Set.Icc 1 (Real.exp 1)))
    (ht : t ∈ Set.Icc 1 (Real.exp 1)) :
    P.Φ₁ u v h₁ h₂ t - P.Φ₁ u' v' h₁' h₂' t
      = P.Φ₁ (fun s => u s - u' s) (fun s => v s - v' s)
          (fun s => h₁ s - h₁' s) (fun s => h₂ s - h₂' s) t := by
  obtain ⟨ht1, hte⟩ := ht
  have hsubt : Set.Icc 1 t ⊆ Set.Icc 1 (Real.exp 1) := Set.Icc_subset_Icc_right hte
  have hX₁ := P.X₁_sub hu hu' hv hv' hh₁ hh₁' hh₂ hh₂'
  have hX₂ := P.X₂_sub hu hu' hv hv' hh₁ hh₁' hh₂ hh₂'
  have eu : hadInt 1 (fun s => u s - u' s) t = hadInt 1 u t - hadInt 1 u' t :=
    hadInt_sub one_pos ht1 (hu.mono hsubt) (hu'.mono hsubt)
  have eh : hadInt P.α₁ (fun s => h₁ s - h₁' s) t = hadInt P.α₁ h₁ t - hadInt P.α₁ h₁' t :=
    hadInt_sub (by linarith [P.hα₁.1]) ht1 (hh₁.mono hsubt) (hh₁'.mono hsubt)
  unfold Φ₁
  rw [← hX₁, ← hX₂, eu, eh]
  ring

/-- Difference identity for `Φ₂` at `t ∈ [1,e]`. -/
lemma Φ₂_sub {u v h₁ h₂ u' v' h₁' h₂' : ℝ → ℝ} {t : ℝ}
    (hu : ContinuousOn u (Set.Icc 1 (Real.exp 1)))
    (hu' : ContinuousOn u' (Set.Icc 1 (Real.exp 1)))
    (hv : ContinuousOn v (Set.Icc 1 (Real.exp 1)))
    (hv' : ContinuousOn v' (Set.Icc 1 (Real.exp 1)))
    (hh₁ : ContinuousOn h₁ (Set.Icc 1 (Real.exp 1)))
    (hh₁' : ContinuousOn h₁' (Set.Icc 1 (Real.exp 1)))
    (hh₂ : ContinuousOn h₂ (Set.Icc 1 (Real.exp 1)))
    (hh₂' : ContinuousOn h₂' (Set.Icc 1 (Real.exp 1)))
    (ht : t ∈ Set.Icc 1 (Real.exp 1)) :
    P.Φ₂ u v h₁ h₂ t - P.Φ₂ u' v' h₁' h₂' t
      = P.Φ₂ (fun s => u s - u' s) (fun s => v s - v' s)
          (fun s => h₁ s - h₁' s) (fun s => h₂ s - h₂' s) t := by
  obtain ⟨ht1, hte⟩ := ht
  have hsubt : Set.Icc 1 t ⊆ Set.Icc 1 (Real.exp 1) := Set.Icc_subset_Icc_right hte
  have hX₁ := P.X₁_sub hu hu' hv hv' hh₁ hh₁' hh₂ hh₂'
  have hX₂ := P.X₂_sub hu hu' hv hv' hh₁ hh₁' hh₂ hh₂'
  have ev : hadInt 1 (fun s => v s - v' s) t = hadInt 1 v t - hadInt 1 v' t :=
    hadInt_sub one_pos ht1 (hv.mono hsubt) (hv'.mono hsubt)
  have eh : hadInt P.α₂ (fun s => h₂ s - h₂' s) t = hadInt P.α₂ h₂ t - hadInt P.α₂ h₂' t :=
    hadInt_sub (by linarith [P.hα₂.1]) ht1 (hh₂.mono hsubt) (hh₂'.mono hsubt)
  unfold Φ₂
  rw [← hX₁, ← hX₂, ev, eh]
  ring

end BVPData
end HadamardFc
