import HadamardFc.OpValidation
import HadamardFc.HadFwdInv

/-!
# Lemma 3.1, direction `⟹` (`lemma31_mp`), Phase 5.3c

The forward direction: a genuine solution `(u,v)` of the coupled Hilfer–Hadamard BVP (1.1)–(1.2)
*must* coincide with the factored integral operator `(Φ₁,Φ₂)` — i.e. it is a fixed point of `Fop`.
Together with `lemma31_mpr_ac` this closes Lemma 3.1 and upgrades the headline theorem's uniqueness
(currently "among fixed points") to **uniqueness among all BVP solutions**.

Hypotheses (user-approved design):
* the `κ/γ` positivity conditions (as in `lemma31_mpr_ac`);
* `HadamardAC h₁`, `HadamardAC h₂` (the forcings are absolutely continuous, matching the AC `⟸`);
* `HilferReg` for both components (so `w = ᴴI^{2-γ}u ∈ C¹[1,e]`);
* `DeltaAC` for both components: `δw = δ(ᴴI^{2-γ}u)` agrees on the *open* interval with a `HadamardAC`
  function. This is the sharp, one-sided extra regularity the forward `hhD2` inversion needs (`δ²w ∈ L¹`
  near `1`). Bare `HilferReg` (`C²` only on `Ioc`) does not force it, but every genuine solution
  satisfies it (`shape_delta_hadamardAC`); the vacuous two-sided variant (`δw` `HadamardAC`) would
  exclude real solutions, since `δw` is genuinely discontinuous at `t=1`;
* `hucont`, `hvcont` (the solution lives in `C(J)`, the paper's solution space).

The proof applies `ᴴI^{α}` to `seqD u = h₁` and inverts via `hadInt_α_hhD2_eq` / `hadInt_α_hhD1_eq`
to get `u = c₁·(log)^{γ₁-1} − k₁ᴴI¹u + ᴴI^{α₁}h₁` on `Ioo`, then pins `c₁ = (X₁+A·X₂)/Δ` from the
multi-point boundary conditions (the `2×2` linear solve, reverse of `boundary_of_phi`, needs `Δ≠0`).
-/

namespace HadamardFc

open scoped Real BigOperators
open Set MeasureTheory

/-- **Forward shape (STEP 1).** Applying `ᴴI^α` to `seqD α β k u = h` on `Ioo` and inverting via
`hadInt_α_hhD2_eq` / `hadInt_α_hhD1_eq` yields the Φ-shape of `u` with constant `c = (δw)(1)/Γγ`:
`u t = (δw)(1)/Γγ · (log t)^{γ-1} − k·ᴴI¹u t + ᴴI^α h t` on `Ioo 1 e`.

The trick avoiding `L¹`-additivity over the singular `hhD2 u`: rearrange `seqD u = h` to
`hhD2 u = h − k·hhD1 u`, whose right side is **continuous** on `[1,e]` (`δw` is continuous by the
`HadamardAC(δw)` hypothesis), so `ᴴI^α` distributes over it by the continuous `hadInt_sub`. -/
lemma forward_shape {α β k : ℝ} (hα : 1 < α)
    (hκ : 0 < β * (2 - α)) (hp : 0 < (2 - α) * (1 - β)) (hγ1 : 1 < α + 2 * β - α * β)
    {h u G : ℝ → ℝ} (hhcont : ContinuousOn h (Set.Icc 1 (Real.exp 1)))
    (hucont : ContinuousOn u (Set.Icc 1 (Real.exp 1)))
    (hw : ContDiffOn ℝ 1 (hadInt ((2 - α) * (1 - β)) u) (Set.Icc 1 (Real.exp 1)))
    (hG : HadamardAC G)
    (hGeq : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      eulerδ (hadInt ((2 - α) * (1 - β)) u) t = G t)
    (hEq : ∀ t ∈ Set.Ioo 1 (Real.exp 1), seqD α β k u t = h t) :
    ∀ t ∈ Set.Ioo 1 (Real.exp 1), u t =
      G 1 / Real.Gamma (α + 2 * β - α * β)
          * (Real.log t) ^ (α + 2 * β - α * β - 1)
        - k * hadInt 1 u t + hadInt α h t := by
  intro t ht
  have hαpos : (0 : ℝ) < α := by linarith
  have hsub : Set.Icc 1 t ⊆ Set.Icc 1 (Real.exp 1) := Set.Icc_subset_Icc le_rfl ht.2.le
  have h2 := hadInt_α_hhD2_eq hα hκ hp hγ1 hucont hw hG hGeq t ht
  have h1 := hadInt_α_hhD1_eq hα hκ hp hucont hw t ht
  -- `hhD1 u = ᴴI^κ G` on `Ioo 1 t` (the integral only sees the open interval)
  have hhD1eq : ∀ s ∈ Set.Ioo 1 t, hhD1 α β u s = hadInt (β * (2 - α)) G s := by
    intro s hs
    rw [show hhD1 α β u = hadInt (β * (2 - α)) (eulerδ (hadInt ((2 - α) * (1 - β)) u)) from rfl]
    exact hadInt_congr_Ioo hs.1.le
      (fun s' hs' => hGeq s' ⟨hs'.1, lt_trans hs'.2 (lt_trans hs.2 ht.2)⟩)
  -- `ᴴI^κ G` is continuous on the *closed* `[1,e]` (`G` is `HadamardAC`, so continuous there)
  have hIκG_cont : ContinuousOn (hadInt (β * (2 - α)) G) (Set.Icc 1 (Real.exp 1)) :=
    hadInt_continuousOn hκ one_le_exp_one hG.1
  -- rearranged `hhD2 u = h − k·ᴴI^κ G` on `Ioo 1 t` (right side continuous on the closed interval)
  have hcongr : ∀ s ∈ Set.Ioo 1 t, hhD2 α β u s = h s - k * hadInt (β * (2 - α)) G s := by
    intro s hs
    have hss : s ∈ Set.Ioo 1 (Real.exp 1) := ⟨hs.1, lt_trans hs.2 ht.2⟩
    have hval : hhD2 α β u s + k * hhD1 α β u s = h s := hEq s hss
    rw [hhD1eq s hs] at hval
    linarith [hval]
  have hAeq : hadInt α (hhD2 α β u) t
      = hadInt α h t - k * hadInt α (hadInt (β * (2 - α)) G) t := by
    rw [hadInt_congr_Ioo ht.1.le hcongr,
      hadInt_sub hαpos ht.1.le (hhcont.mono hsub) ((hIκG_cont.const_mul k).mono hsub),
      hadInt_const_mul k (hadInt (β * (2 - α)) G) ht.1.le]
  -- `ᴴI^α(ᴴI^κ G) = ᴴI^α(hhD1 u) = ᴴI¹u`
  have h1' : hadInt α (hadInt (β * (2 - α)) G) t = hadInt 1 u t := by
    rw [hadInt_congr_Ioo ht.1.le (fun s hs => (hhD1eq s hs).symm), h1]
  rw [h1', h2] at hAeq
  linarith [hAeq]

namespace BVPData
variable (P : BVPData)

/-- **The common solution/regularity class of Lemma 3.1.** A pair `(u,v)` is in `SolClass` when both
components are continuous on `[1,e]` (the paper's `C(J)`), have the sharp Hilfer regularity
(`HilferReg`: `ᴴI^{2-γ}· ∈ C¹[1,e] ∩ C²(Ioc]`), and satisfy the one-sided `δ`-absolute-continuity
`DeltaAC` (`δ(ᴴI^{2-γ}·)` agrees on the open interval with a `HadamardAC` function). Both the forward
direction (`lemma31_mp`) and the existence side (`fixedPoint_solvesBVP` via `shape_delta_hadamardAC`)
speak about *this same class*, so existence and uniqueness concern one and the same set of solutions. -/
def SolClass (u v : ℝ → ℝ) : Prop :=
  ContinuousOn u (Set.Icc 1 (Real.exp 1)) ∧ ContinuousOn v (Set.Icc 1 (Real.exp 1)) ∧
    HilferReg P.α₁ P.β₁ u ∧ HilferReg P.α₂ P.β₂ v ∧
    DeltaAC P.α₁ P.β₁ u ∧ DeltaAC P.α₂ P.β₂ v

/-- **Lemma 3.1, direction `⟹` (`lemma31_mp`).** A `C(J)` solution of the BVP (1.1)–(1.2) with
`HadamardAC` forcing, sharp `HilferReg`, and `HadamardAC(δw)` regularity coincides with the factored
operator `(Φ₁,Φ₂)` on `[1,e]` — hence is the Phase-3 fixed point. -/
theorem lemma31_mp (hΔ : P.Δ ≠ 0)
    (hκ₁ : 0 < P.β₁ * (2 - P.α₁)) (hγ₁ : 0 < (2 - P.α₁) * (1 - P.β₁))
    (hκ₂ : 0 < P.β₂ * (2 - P.α₂)) (hγ₂ : 0 < (2 - P.α₂) * (1 - P.β₂))
    {h₁ h₂ u v : ℝ → ℝ}
    (hh₁ : ContinuousOn h₁ (Set.Icc 1 (Real.exp 1)))
    (hh₂ : ContinuousOn h₂ (Set.Icc 1 (Real.exp 1)))
    (hucont : ContinuousOn u (Set.Icc 1 (Real.exp 1)))
    (hvcont : ContinuousOn v (Set.Icc 1 (Real.exp 1)))
    (hreg₁ : HilferReg P.α₁ P.β₁ u) (hreg₂ : HilferReg P.α₂ P.β₂ v)
    (hδw₁ : DeltaAC P.α₁ P.β₁ u) (hδw₂ : DeltaAC P.α₂ P.β₂ v)
    (hsolve : P.SolvesBVP h₁ h₂ u v) :
    (∀ t ∈ Set.Icc 1 (Real.exp 1), u t = P.Φ₁ u v h₁ h₂ t)
      ∧ (∀ t ∈ Set.Icc 1 (Real.exp 1), v t = P.Φ₂ u v h₁ h₂ t) := by
  have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hα₁1 : 1 < P.α₁ := P.hα₁.1
  have hα₂1 : 1 < P.α₂ := P.hα₂.1
  have hγ₁1 : 1 < P.α₁ + 2 * P.β₁ - P.α₁ * P.β₁ := by
    nlinarith [P.hα₁.1, P.hα₁.2, P.hβ₁.1,
      mul_nonneg P.hβ₁.1 (show (0:ℝ) ≤ 2 - P.α₁ by linarith [P.hα₁.2])]
  have hγ₂1 : 1 < P.α₂ + 2 * P.β₂ - P.α₂ * P.β₂ := by
    nlinarith [P.hα₂.1, P.hα₂.2, P.hβ₂.1,
      mul_nonneg P.hβ₂.1 (show (0:ℝ) ≤ 2 - P.α₂ by linarith [P.hα₂.2])]
  have hγ₁eq : P.α₁ + 2 * P.β₁ - P.α₁ * P.β₁ = P.γ₁ := rfl
  have hγ₂eq : P.α₂ + 2 * P.β₂ - P.α₂ * P.β₂ = P.γ₂ := rfl
  -- continuity atoms
  have hI1u_cont : ContinuousOn (hadInt 1 u) (Set.Icc 1 (Real.exp 1)) :=
    hadInt_continuousOn one_pos one_le_exp_one hucont
  have hI1v_cont : ContinuousOn (hadInt 1 v) (Set.Icc 1 (Real.exp 1)) :=
    hadInt_continuousOn one_pos one_le_exp_one hvcont
  have hIα1h1_cont : ContinuousOn (hadInt P.α₁ h₁) (Set.Icc 1 (Real.exp 1)) :=
    hadInt_continuousOn (by linarith) one_le_exp_one hh₁
  have hIα2h2_cont : ContinuousOn (hadInt P.α₂ h₂) (Set.Icc 1 (Real.exp 1)) :=
    hadInt_continuousOn (by linarith) one_le_exp_one hh₂
  -- the `DeltaAC` witnesses
  obtain ⟨G₁, hG₁, hGeq₁⟩ := hδw₁
  obtain ⟨G₂, hG₂, hGeq₂⟩ := hδw₂
  -- STEP 1: shapes on `Ioo`
  have shapeU_Ioo := forward_shape hα₁1 hκ₁ hγ₁ hγ₁1 hh₁ hucont hreg₁.1 hG₁ hGeq₁ hsolve.1
  have shapeV_Ioo := forward_shape hα₂1 hκ₂ hγ₂ hγ₂1 hh₂ hvcont hreg₂.1 hG₂ hGeq₂ hsolve.2.1
  rw [hγ₁eq] at shapeU_Ioo
  rw [hγ₂eq] at shapeV_Ioo
  set cu := G₁ 1 / Real.Gamma P.γ₁ with hcu_def
  set cv := G₂ 1 / Real.Gamma P.γ₂ with hcv_def
  -- continuity of the shape functions
  have funU_cont : ContinuousOn
      (fun t => cu * (Real.log t) ^ (P.γ₁ - 1) - P.k₁ * hadInt 1 u t + hadInt P.α₁ h₁ t)
      (Set.Icc 1 (Real.exp 1)) :=
    (((continuousOn_logpow P.one_le_γ₁).const_mul cu).sub (hI1u_cont.const_mul P.k₁)).add
      hIα1h1_cont
  have funV_cont : ContinuousOn
      (fun t => cv * (Real.log t) ^ (P.γ₂ - 1) - P.k₂ * hadInt 1 v t + hadInt P.α₂ h₂ t)
      (Set.Icc 1 (Real.exp 1)) :=
    (((continuousOn_logpow P.one_le_γ₂).const_mul cv).sub (hI1v_cont.const_mul P.k₂)).add
      hIα2h2_cont
  -- STEP 1′: extend shapes to `Icc` by continuity
  have hcl : Set.Icc (1 : ℝ) (Real.exp 1) ⊆ closure (Set.Ioo (1 : ℝ) (Real.exp 1)) :=
    (closure_Ioo (ne_of_lt he1)).ge
  have shapeU_Icc : ∀ t ∈ Set.Icc 1 (Real.exp 1),
      u t = cu * (Real.log t) ^ (P.γ₁ - 1) - P.k₁ * hadInt 1 u t + hadInt P.α₁ h₁ t := fun t ht =>
    (Set.EqOn.of_subset_closure (fun s hs => shapeU_Ioo s hs) hucont funU_cont
      Set.Ioo_subset_Icc_self hcl) ht
  have shapeV_Icc : ∀ t ∈ Set.Icc 1 (Real.exp 1),
      v t = cv * (Real.log t) ^ (P.γ₂ - 1) - P.k₂ * hadInt 1 v t + hadInt P.α₂ h₂ t := fun t ht =>
    (Set.EqOn.of_subset_closure (fun s hs => shapeV_Ioo s hs) hvcont funV_cont
      Set.Ioo_subset_Icc_self hcl) ht
  -- constants read off at `t = e`
  have hUe : cu = u (Real.exp 1) + P.k₁ * hadInt 1 u (Real.exp 1) - hadInt P.α₁ h₁ (Real.exp 1) := by
    have hee := shapeU_Icc (Real.exp 1) ⟨one_le_exp_one, le_refl _⟩
    rw [Real.log_exp, Real.one_rpow, mul_one] at hee
    linarith [hee]
  have hVe : cv = v (Real.exp 1) + P.k₂ * hadInt 1 v (Real.exp 1) - hadInt P.α₂ h₂ (Real.exp 1) := by
    have hee := shapeV_Icc (Real.exp 1) ⟨one_le_exp_one, le_refl _⟩
    rw [Real.log_exp, Real.one_rpow, mul_one] at hee
    linarith [hee]
  -- rearranged shapes for the boundary-integral congruence
  have hVrel : ∀ s ∈ Set.Icc 1 (Real.exp 1),
      v s + (P.k₂ * hadInt 1 v s - hadInt P.α₂ h₂ s) = cv * (Real.log s) ^ (P.γ₂ - 1) := by
    intro s hs; linarith [shapeV_Icc s hs]
  have hUrel : ∀ s ∈ Set.Icc 1 (Real.exp 1),
      u s + (P.k₁ * hadInt 1 u s - hadInt P.α₁ h₁ s) = cu * (Real.log s) ^ (P.γ₁ - 1) := by
    intro s hs; linarith [shapeU_Icc s hs]
  have hcont_kv : ContinuousOn (fun s => P.k₂ * hadInt 1 v s - hadInt P.α₂ h₂ s)
      (Set.Icc 1 (Real.exp 1)) := (hI1v_cont.const_mul P.k₂).sub hIα2h2_cont
  have hcont_ku : ContinuousOn (fun s => P.k₁ * hadInt 1 u s - hadInt P.α₁ h₁ s)
      (Set.Icc 1 (Real.exp 1)) := (hI1u_cont.const_mul P.k₁).sub hIα1h1_cont
  -- STEP 2: pin the constants via the boundary conditions
  have hperU : ∀ i : Fin P.n, P.lam i * rlInt 1 (P.δ i) v (P.θ i)
        + P.lam i * rlInt 1 (P.δ i) (fun s => P.k₂ * hadInt 1 v s - hadInt P.α₂ h₂ s) (P.θ i)
      = cv * (P.lam i * rlInt 1 (P.δ i) (fun s => (Real.log s) ^ (P.γ₂ - 1)) (P.θ i)) := by
    intro i
    have hθ1 : (1 : ℝ) ≤ P.θ i := (P.hθ i).1
    have hsubθ : Set.Icc 1 (P.θ i) ⊆ Set.Icc 1 (Real.exp 1) := Set.Icc_subset_Icc_right (P.hθ i).2
    rw [← mul_add, ← rlInt_add (P.hδ i) hθ1 (hvcont.mono hsubθ) (hcont_kv.mono hsubθ),
      rlInt_congr hθ1 (fun s hs => hVrel s (hsubθ hs)), rlInt_const_mul cv]
    ring
  have hperV : ∀ j : Fin P.m, P.mu j * rlInt 1 (P.σ j) u (P.η j)
        + P.mu j * rlInt 1 (P.σ j) (fun s => P.k₁ * hadInt 1 u s - hadInt P.α₁ h₁ s) (P.η j)
      = cu * (P.mu j * rlInt 1 (P.σ j) (fun s => (Real.log s) ^ (P.γ₁ - 1)) (P.η j)) := by
    intro j
    have hη1 : (1 : ℝ) ≤ P.η j := (P.hη j).1
    have hsubη : Set.Icc 1 (P.η j) ⊆ Set.Icc 1 (Real.exp 1) := Set.Icc_subset_Icc_right (P.hη j).2
    rw [← mul_add, ← rlInt_add (P.hσ j) hη1 (hucont.mono hsubη) (hcont_ku.mono hsubη),
      rlInt_congr hη1 (fun s hs => hUrel s (hsubη hs)), rlInt_const_mul cu]
    ring
  have hSumU : (∑ i, P.lam i * rlInt 1 (P.δ i) v (P.θ i))
        + (∑ i, P.lam i * rlInt 1 (P.δ i)
            (fun s => P.k₂ * hadInt 1 v s - hadInt P.α₂ h₂ s) (P.θ i)) = cv * P.A := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun i _ => hperU i), ← Finset.mul_sum]
    rfl
  have hSumV : (∑ j, P.mu j * rlInt 1 (P.σ j) u (P.η j))
        + (∑ j, P.mu j * rlInt 1 (P.σ j)
            (fun s => P.k₁ * hadInt 1 u s - hadInt P.α₁ h₁ s) (P.η j)) = cu * P.B := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun j _ => hperV j), ← Finset.mul_sum]
    rfl
  have hbdU : u (Real.exp 1) = ∑ i, P.lam i * rlInt 1 (P.δ i) v (P.θ i) := hsolve.2.2.2.2.1
  have hbdV : v (Real.exp 1) = ∑ j, P.mu j * rlInt 1 (P.σ j) u (P.η j) := hsolve.2.2.2.2.2
  have hcuRel : cu = P.X₁ u v h₁ h₂ + P.A * cv := by
    unfold BVPData.X₁; linear_combination hUe + hbdU + hSumU
  have hcvRel : cv = P.X₂ u v h₁ h₂ + P.B * cu := by
    unfold BVPData.X₂; linear_combination hVe + hbdV + hSumV
  -- solve the 2×2 system (`Δ = 1 − A·B ≠ 0`)
  have hcu : cu = (P.X₁ u v h₁ h₂ + P.A * P.X₂ u v h₁ h₂) / P.Δ := by
    rw [eq_div_iff hΔ, show P.Δ = 1 - P.A * P.B from rfl]
    linear_combination hcuRel + P.A * hcvRel
  have hcv : cv = (P.X₂ u v h₁ h₂ + P.B * P.X₁ u v h₁ h₂) / P.Δ := by
    rw [eq_div_iff hΔ, show P.Δ = 1 - P.A * P.B from rfl]
    linear_combination hcvRel + P.B * hcuRel
  -- conclude `u = Φ₁`, `v = Φ₂` on `Icc`
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rw [shapeU_Icc t ht]; unfold BVPData.Φ₁; rw [hcu]; ring
  · rw [shapeV_Icc t ht]; unfold BVPData.Φ₂; rw [hcv]; ring

end BVPData
end HadamardFc
