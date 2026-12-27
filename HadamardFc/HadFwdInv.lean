import HadamardFc.HadInversionAC
import HadamardFc.RLSemigroupGen
import HadamardFc.HadSemigroup
import HadamardFc.HHDeriv
import HadamardFc.HadShapeC1

/-!
# Forward Hilfer–Hadamard inversion atoms (Lemma 3.1 `⟹`, 5.3c)

Building blocks for `lemma31_mp`: the forward direction recovers the shape of `u` from
`seqD u = h`. The key reduction (with `w = ᴴI^{2-γ}u`, `κ = β(2-α)`, `α+κ = γ`) is

  `ᴴI^α(hhD2 u) = ᴴI^γ(δ²w) = ᴴI^{γ-1}(δw) − (δw)(1)·ᴴI^{γ-1}1 = u − (δw)(1)·(log)^{γ-1}/Γ(γ)`,
  `ᴴI^α(hhD1 u) = ᴴI^γ(δw)  = ᴴI^1 u = ᴴI¹u`,

so `ᴴI^α h = u − (δw)(1)/Γ(γ)·(log)^{γ-1} + k·ᴴI¹u`, i.e. `u` has the Φ-shape. This file collects the
reusable scalar atoms: `ᴴI^ν 1 = (log)^ν/Γ(ν+1)` and the order-1 FTC `ᴴI^1(δ g) = g − g(1)`.
-/

namespace HadamardFc

open scoped Real
open Set MeasureTheory

/-- **One-sided `δ`-absolute-continuity of `w = ᴴI^{(2-α)(1-β)}u`.** There is a `HadamardAC` function
agreeing with `δw = eulerδ w` on the *open* interval `Ioo 1 e`. This is the correct replacement for the
(vacuous) "`δw` is `HadamardAC`": `eulerδ` uses the two-sided `deriv`, which for a genuine solution does
not exist at `t = 1` (`w ≡ 0` below `1`, `w ∼ c·log` above), so `δw` is discontinuous there — yet on the
open interval it coincides with a genuinely `HadamardAC` function (`shape_delta_hadamardAC`). The forward
`hhD2` inversion only ever integrates over the open interval, so this one-sided agreement suffices. -/
def DeltaAC (α β : ℝ) (u : ℝ → ℝ) : Prop :=
  ∃ G : ℝ → ℝ, HadamardAC G ∧
    ∀ t ∈ Set.Ioo 1 (Real.exp 1), eulerδ (hadInt ((2 - α) * (1 - β)) u) t = G t

/-- `ᴴI^ν 1 (t) = (log t)^ν / Γ(ν+1)` for `ν > 0`, `t > 1`. (Power rule at exponent `0`.) -/
lemma hadInt_one_eq {ν t : ℝ} (hν : 0 < ν) (ht : 1 < t) :
    hadInt ν (fun _ => (1 : ℝ)) t = (Real.log t) ^ ν / Real.Gamma (ν + 1) := by
  have hfun : (fun _ : ℝ => (1 : ℝ)) = fun s => (Real.log s) ^ ((1 : ℝ) - 1) := by
    funext s; rw [sub_self, Real.rpow_zero]
  rw [hfun, hadInt_rpow_log hν one_pos ht, Real.Gamma_one, one_div,
    show ν + 1 - 1 = ν by ring]
  rw [div_eq_mul_inv, mul_comm]

/-- **Order-1 Hadamard FTC.** For `g` continuously differentiable on `[1,e]` (given as a within-
derivative on `Ioo` plus continuity), `ᴴI^1(δ g) t = g t − g 1` on `[1,e]`, since
`ᴴI^1(δg)(t) = ∫_1^t (s·g'(s))/s ds = ∫_1^t g'(s) ds = g t − g 1`. -/
lemma hadInt_one_eulerδ_sub {g : ℝ → ℝ} {g' : ℝ → ℝ}
    (hgderiv : ∀ x ∈ Set.Ioo 1 (Real.exp 1), HasDerivAt g (g' x) x)
    (hgcont : ContinuousOn g (Set.Icc 1 (Real.exp 1)))
    (hg'cont : ContinuousOn g' (Set.Icc 1 (Real.exp 1))) :
    ∀ t ∈ Set.Icc 1 (Real.exp 1), hadInt 1 (eulerδ g) t = g t - g 1 := by
  intro t ht
  rw [hadInt_one]
  have hle : (1 : ℝ) ≤ t := ht.1
  have hsub : Set.Icc 1 t ⊆ Set.Icc 1 (Real.exp 1) := Set.Icc_subset_Icc le_rfl ht.2
  have hcontg : ContinuousOn g (Set.Icc 1 t) := hgcont.mono hsub
  -- `(eulerδ g s)/s = deriv g s` for `s ≠ 0` (pure algebra, no differentiability)
  have step1 : ∫ s in (1:ℝ)..t, eulerδ g s / s = ∫ s in (1:ℝ)..t, deriv g s := by
    refine intervalIntegral.integral_congr ?_
    intro s hs
    rw [Set.uIcc_of_le hle] at hs
    have hsne : s ≠ 0 := by have := hs.1; linarith
    show eulerδ g s / s = deriv g s
    rw [eulerδ, mul_comm, mul_div_assoc, div_self hsne, mul_one]
  -- `∫_1^t deriv g = g t − g 1` by the right-derivative FTC
  have hg'int : IntervalIntegrable (deriv g) volume 1 t :=
    ((hg'cont.mono hsub).intervalIntegrable_of_Icc hle).congr_uIoo (by
      intro s hs
      rw [Set.uIoo_of_le hle] at hs
      have hsIoo : s ∈ Set.Ioo 1 (Real.exp 1) := ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
      exact ((hgderiv s hsIoo).deriv).symm)
  have step2 : ∫ s in (1:ℝ)..t, deriv g s = g t - g 1 := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hle hcontg ?_ hg'int
    intro x hx
    have hxmem : x ∈ Set.Ioo 1 (Real.exp 1) := ⟨hx.1, lt_of_lt_of_le hx.2 ht.2⟩
    rw [(hgderiv x hxmem).deriv]
    exact (hgderiv x hxmem).hasDerivWithinAt
  rw [step1, step2]

/-- **Forward inversion of the first-order Hilfer–Hadamard derivative.** For `u` continuous on
`[1,e]` with `w = ᴴI^{(2-α)(1-β)}u ∈ C¹[1,e]` (the `HilferReg` hypothesis), applying `ᴴI^α` inverts
`hhD1`: `ᴴI^α(hhD1 u) = ᴴI¹u` on `Ioo 1 e`. Chain: `ᴴI^α(ᴴI^κ(δw)) = ᴴI^{α+κ}(δw)` (general `L¹`
semigroup, `δw ∼ (log)^{p-1}` is `L¹`), then `= ᴴI^{γ-1}(ᴴI^1(δw)) = ᴴI^{γ-1}(w − w(1)) = ᴴI^{γ-1}w
= ᴴI¹u` (FTC `ᴴI^1(δg)=g−g(1)`, `w(1)=0`, continuity semigroup `(γ-1)+(2-γ)=1`). -/
lemma hadInt_α_hhD1_eq {α β : ℝ} (hα : 1 < α)
    (hκ : 0 < β * (2 - α)) (hp : 0 < (2 - α) * (1 - β)) {u : ℝ → ℝ}
    (hucont : ContinuousOn u (Set.Icc 1 (Real.exp 1)))
    (hw : ContDiffOn ℝ 1 (hadInt ((2 - α) * (1 - β)) u) (Set.Icc 1 (Real.exp 1))) :
    ∀ t ∈ Set.Ioo 1 (Real.exp 1), hadInt α (hhD1 α β u) t = hadInt 1 u t := by
  intro t ht
  have htpos : (0 : ℝ) < t := by linarith [ht.1]
  have hτmem : Real.log t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.log_pos ht.1, by rw [← Real.log_exp 1]; exact Real.log_lt_log htpos ht.2⟩
  have hte : t = Real.exp (Real.log t) := (Real.exp_log htpos).symm
  have hαpos : (0 : ℝ) < α := by linarith
  have hmpos : (0 : ℝ) < α + β * (2 - α) - 1 := by nlinarith [hα, hκ]
  have hab1 : (1 : ℝ) ≤ α + β * (2 - α) := by linarith [hκ]
  have hab2 : (1 : ℝ) ≤ (α + β * (2 - α) - 1) + 1 := by linarith
  have hord1 : α + β * (2 - α) = (α + β * (2 - α) - 1) + 1 := by ring
  have hord2 : (α + β * (2 - α) - 1) + (2 - α) * (1 - β) = 1 := by ring
  -- `W := ᴴI^{(2-α)(1-β)} u`, `C¹`, hence `HadamardAC`
  set W : ℝ → ℝ := hadInt ((2 - α) * (1 - β)) u with hW
  have hwAC : HadamardAC W := HadamardAC.of_contDiffOn hw
  have hWcont : ContinuousOn W (Set.Icc 1 (Real.exp 1)) := hw.continuousOn
  have hW'cont : ContinuousOn (derivWithin W (Set.Icc 1 (Real.exp 1))) (Set.Icc 1 (Real.exp 1)) :=
    hw.continuousOn_derivWithin (uniqueDiffOn_Icc (Real.one_lt_exp_iff.mpr one_pos)) le_rfl
  have hWderiv : ∀ x ∈ Set.Ioo 1 (Real.exp 1),
      HasDerivAt W (derivWithin W (Set.Icc 1 (Real.exp 1)) x) x := by
    intro x hx
    have hd := ((hw.differentiableOn one_ne_zero) x ⟨hx.1.le, hx.2.le⟩).differentiableAt
      (Icc_mem_nhds hx.1 hx.2)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    exact hd.hasDerivAt
  -- `(eulerδ W)∘exp` is `L¹` on `[0, log t]` (`HadamardAC` clause 3)
  have hint_δw : IntervalIntegrable (fun σ => eulerδ W (Real.exp σ)) volume 0 (Real.log t) := by
    have hmono := hwAC.2.2.mono_set (by
      rw [Set.uIcc_of_le hτmem.1.le, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc le_rfl hτmem.2.le)
    refine hmono.congr_uIoo ?_
    rw [Set.uIoo_of_le hτmem.1.le]
    intro σ hσ
    have hlo : (1 : ℝ) < Real.exp σ := Real.one_lt_exp_iff.mpr hσ.1
    have hhi : Real.exp σ < Real.exp 1 := Real.exp_lt_exp.mpr (lt_trans hσ.2 hτmem.2)
    show derivWithin W (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ = eulerδ W (Real.exp σ)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hlo hhi), eulerδ, mul_comm]
  -- the order-1 FTC value `ᴴI^1(δW) = W − W 1 = W` on `Ioo 1 t`
  have hFTC : ∀ s ∈ Set.Ioo 1 t, hadInt 1 (eulerδ W) s = W s := by
    intro s hs
    have hsmem : s ∈ Set.Icc 1 (Real.exp 1) := ⟨hs.1.le, (lt_trans hs.2 ht.2).le⟩
    rw [hadInt_one_eulerδ_sub hWderiv hWcont hW'cont s hsmem, hW, hadInt_self, sub_zero]
  -- assemble
  rw [show hhD1 α β u = hadInt (β * (2 - α)) (eulerδ W) from rfl, hte,
    hadInt_frac_semigroup_gen hαpos hκ hab1 hτmem.1 hint_δw, hord1,
    ← hadInt_frac_semigroup_gen hmpos one_pos hab2 hτmem.1 hint_δw,
    ← hte, hadInt_congr_Ioo ht.1.le hFTC, hte, hW,
    hadInt_semigroup hmpos hp hτmem.1.le (hucont.mono (by
      rw [← hte]; exact Set.Icc_subset_Icc le_rfl ht.2.le)),
    hord2, ← hte]

/-- **AC order-1 Hadamard FTC.** For `G` `HadamardAC` (continuous on `[1,e]`, `C¹` on `Ioc`, `L¹`
`δ`-derivative), `ᴴI^1(δG) t = G t − G 1` on `Ioc 1 e`. Unlike `hadInt_one_eulerδ_sub` (closed `C¹`),
this handles a `δ`-derivative singular at `t=1`. Via the `exp`-transfer and `HadamardAC.comp_exp`:
`ᴴI^1(δG)(e^τ) = ∫_0^τ (δG)(e^σ) dσ = ∫_0^τ (G∘exp)′ = G(e^τ) − G 1`. -/
lemma hadInt_one_eulerδ_sub_ac {G : ℝ → ℝ} (hG : HadamardAC G) :
    ∀ t ∈ Set.Ioc 1 (Real.exp 1), hadInt 1 (eulerδ G) t = G t - G 1 := by
  intro t ht
  obtain ⟨hGcont, hGderiv, _, hG'int⟩ := hG.comp_exp
  have htpos : (0 : ℝ) < t := by linarith [ht.1]
  have hτ : Real.log t ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨Real.log_pos ht.1, by rw [← Real.log_exp 1]; exact Real.log_le_log htpos ht.2⟩
  have hte : t = Real.exp (Real.log t) := (Real.exp_log htpos).symm
  -- integrability of `(δG)∘exp` on `[0, log t]` (from `HadamardAC` clause 3)
  have hint : IntervalIntegrable (fun σ => eulerδ G (Real.exp σ)) volume 0 (Real.log t) := by
    have hmono := hG'int.mono_set (by
      rw [Set.uIcc_of_le hτ.1.le, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc le_rfl hτ.2)
    refine hmono.congr_uIoo ?_
    rw [Set.uIoo_of_le hτ.1.le]
    intro σ hσ
    have hlo : (1 : ℝ) < Real.exp σ := Real.one_lt_exp_iff.mpr hσ.1
    have hhi : Real.exp σ < Real.exp 1 := Real.exp_lt_exp.mpr (lt_of_lt_of_le hσ.2 hτ.2)
    show derivWithin G (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ = eulerδ G (Real.exp σ)
    rw [eulerδ, derivWithin_of_mem_nhds (Icc_mem_nhds hlo hhi), mul_comm]
  rw [hte, hadInt_eq_rlInt 1 (eulerδ G) hτ.1.le, rlInt, Real.Gamma_one, inv_one, one_mul]
  -- `∫_0^τ (τ-σ)^0 · (δG)(e^σ) = ∫_0^τ (δG)(e^σ) = ∫_0^τ (G∘exp)′ = G(e^τ) − G 1`
  have hstep : (∫ σ in (0:ℝ)..Real.log t, (Real.log t - σ) ^ ((1:ℝ) - 1) * eulerδ G (Real.exp σ))
      = ∫ σ in (0:ℝ)..Real.log t, eulerδ G (Real.exp σ) := by
    refine intervalIntegral.integral_congr (fun σ _ => ?_)
    rw [show (1:ℝ) - 1 = 0 by ring, Real.rpow_zero, one_mul]
  rw [hstep]
  have hFTC : ∫ σ in (0:ℝ)..Real.log t, eulerδ G (Real.exp σ)
      = G (Real.exp (Real.log t)) - G (Real.exp 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hτ.1.le
      (hGcont.mono (Set.Icc_subset_Icc le_rfl hτ.2)) ?_ hint
    intro σ hσ
    have hσmem : σ ∈ Set.Ioo (0:ℝ) 1 := ⟨hσ.1, lt_of_lt_of_le hσ.2 hτ.2⟩
    have hlo : (1 : ℝ) < Real.exp σ := Real.one_lt_exp_iff.mpr hσmem.1
    have hhi : Real.exp σ < Real.exp 1 := Real.exp_lt_exp.mpr hσmem.2
    have hd := hGderiv σ hσmem
    have hval : derivWithin G (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ
        = eulerδ G (Real.exp σ) := by
      rw [eulerδ, derivWithin_of_mem_nhds (Icc_mem_nhds hlo hhi), mul_comm]
    rw [← hval]; exact hd.hasDerivWithinAt
  rw [hFTC, Real.exp_zero, ← hte]

set_option maxHeartbeats 800000 in
/-- **Recovery of `u` from `δW` at fractional order `γ-1`.** With `W = ᴴI^{(2-α)(1-β)}u`,
`γ = α+2β-αβ`, and a `HadamardAC` function `G` agreeing with `δW = eulerδ W` on the open interval
(`DeltaAC`, obtained as `⟨G, hG, hGeq⟩`), `ᴴI^{γ-1} G = u` on `Ioo 1 e`. Proof: from
`hadInt_α_hhD1_eq`, the `L¹` semigroup and the open-interval congruence `δW ↦ G`, `ᴴI^γ G = ᴴI¹u` as
functions on the open interval; differentiating (`δ`) both sides via `hadInt_order_hasDerivAt` /
`hadInt_one_hasDerivAt` and uniqueness of derivatives gives `ᴴI^{γ-1} G = u`. -/
lemma hadInt_γm1_eulerδ_eq {α β : ℝ} (hα : 1 < α)
    (hκ : 0 < β * (2 - α)) (hp : 0 < (2 - α) * (1 - β)) (hγ1 : 1 < α + 2 * β - α * β)
    {u G : ℝ → ℝ} (hucont : ContinuousOn u (Set.Icc 1 (Real.exp 1)))
    (hw : ContDiffOn ℝ 1 (hadInt ((2 - α) * (1 - β)) u) (Set.Icc 1 (Real.exp 1)))
    (hG : HadamardAC G)
    (hGeq : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      eulerδ (hadInt ((2 - α) * (1 - β)) u) t = G t) :
    ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      hadInt (α + 2 * β - α * β - 1) G t = u t := by
  intro t ht
  have htpos : (0 : ℝ) < t := by linarith [ht.1]
  have htne : t ≠ 0 := htpos.ne'
  set p := (2 - α) * (1 - β) with hp_def
  set W := hadInt p u with hW_def
  set γ := α + 2 * β - α * β with hγ_def
  have hαpos : (0 : ℝ) < α := by linarith
  have hακγ : α + β * (2 - α) = γ := by rw [hγ_def]; ring
  have hhd1 := hadInt_α_hhD1_eq hα hκ hp hucont hw
  have hγeq : ∀ s ∈ Set.Ioo 1 (Real.exp 1), hadInt γ G s = hadInt 1 u s := by
    intro s hs
    have hspos : (0 : ℝ) < s := by linarith [hs.1]
    have hse : s = Real.exp (Real.log s) := (Real.exp_log hspos).symm
    have hτs : (0 : ℝ) < Real.log s := Real.log_pos hs.1
    have hthis := hhd1 s hs
    rw [show hhD1 α β u = hadInt (β * (2 - α)) (eulerδ W) from rfl,
      show hadInt α (hadInt (β * (2 - α)) (eulerδ W)) s
          = hadInt α (hadInt (β * (2 - α)) G) s from
        hadInt_congr_Ioo hs.1.le (fun s' hs' =>
          hadInt_congr_Ioo hs'.1.le (fun s'' hs'' =>
            hGeq s'' ⟨hs''.1, lt_trans hs''.2 (lt_trans hs'.2 hs.2)⟩))] at hthis
    rw [hse, hadInt_semigroup hαpos hκ hτs.le
          (by rw [← hse]; exact hG.1.mono (Set.Icc_subset_Icc le_rfl hs.2.le)),
        hακγ, ← hse] at hthis
    exact hthis
  have hd_lhs : HasDerivAt (hadInt γ G) (hadInt (γ - 1) G t / t) t :=
    hadInt_order_hasDerivAt hγ1 hG.1 t ht
  have hd_rhs : HasDerivAt (hadInt 1 u) (u t / t) t := hadInt_one_hasDerivAt hucont t ht
  have heq : hadInt 1 u =ᶠ[nhds t] hadInt γ G :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) (fun s hs => (hγeq s hs).symm)
  have huniq : hadInt (γ - 1) G t / t = u t / t :=
    (hd_lhs.congr_of_eventuallyEq heq).unique hd_rhs
  have hkey := congrArg (· * t) huniq
  simp only [div_mul_cancel₀ _ htne] at hkey
  exact hkey

set_option maxHeartbeats 800000 in
/-- **Forward inversion of the second-order Hilfer–Hadamard derivative.** With
`W = ᴴI^{(2-α)(1-β)}u`, `γ = α+2β-αβ`, and a `HadamardAC` function `G` agreeing with `δW = δw` on the
open interval (`DeltaAC`, as `⟨G, hG, hGeq⟩`), applying `ᴴI^α` inverts `hhD2`:
`ᴴI^α(hhD2 u) = u − G(1)/Γ(γ)·(log t)^{γ-1}` on `Ioo 1 e`. Since `δW = G` on the open interval, also
`δ²W = δG` there (equal on an open set ⇒ equal derivatives), so the chain
`ᴴI^α(ᴴI^κ(δG)) = ᴴI^γ(δG) = ᴴI^{γ-1}(ᴴI^1(δG)) = ᴴI^{γ-1}(G − G(1)) = ᴴI^{γ-1}G − G(1)·(log)^{γ-1}/Γγ
= u − …` runs with the `L¹` semigroup, the AC order-1 FTC `ᴴI^1(δG)=G−G(1)`, and
`hadInt_γm1_eulerδ_eq`. -/
lemma hadInt_α_hhD2_eq {α β : ℝ} (hα : 1 < α)
    (hκ : 0 < β * (2 - α)) (hp : 0 < (2 - α) * (1 - β)) (hγ1 : 1 < α + 2 * β - α * β)
    {u G : ℝ → ℝ} (hucont : ContinuousOn u (Set.Icc 1 (Real.exp 1)))
    (hw : ContDiffOn ℝ 1 (hadInt ((2 - α) * (1 - β)) u) (Set.Icc 1 (Real.exp 1)))
    (hG : HadamardAC G)
    (hGeq : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      eulerδ (hadInt ((2 - α) * (1 - β)) u) t = G t) :
    ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      hadInt α (hhD2 α β u) t
        = u t - G 1 / Real.Gamma (α + 2 * β - α * β)
            * (Real.log t) ^ (α + 2 * β - α * β - 1) := by
  intro t ht
  have htpos : (0 : ℝ) < t := by linarith [ht.1]
  have hte : t = Real.exp (Real.log t) := (Real.exp_log htpos).symm
  have hτmem : Real.log t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.log_pos ht.1, by rw [← Real.log_exp 1]; exact Real.log_lt_log htpos ht.2⟩
  set p := (2 - α) * (1 - β) with hp_def
  set W := hadInt p u with hW_def
  set γ := α + 2 * β - α * β with hγ_def
  have hαpos : (0 : ℝ) < α := by linarith
  have hκγ : α + β * (2 - α) = γ := by rw [hγ_def]; ring
  have hγ1' : 0 < γ - 1 := by linarith
  have hab1 : (1 : ℝ) ≤ α + β * (2 - α) := by rw [hκγ]; linarith
  have hab2 : (1 : ℝ) ≤ (γ - 1) + 1 := by linarith
  have hord3 : α + β * (2 - α) = (γ - 1) + 1 := by rw [hγ_def]; ring
  have hsub : Set.Icc 1 t ⊆ Set.Icc 1 (Real.exp 1) := Set.Icc_subset_Icc le_rfl ht.2.le
  -- `δ²W = δG` on the open interval (equal on an open set ⇒ equal derivatives)
  have hδ2eq : ∀ s ∈ Set.Ioo 1 (Real.exp 1), eulerδ (eulerδ W) s = eulerδ G s := by
    intro s hs
    have heqf : eulerδ W =ᶠ[nhds s] G :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) (fun s' hs' => hGeq s' hs')
    show s * deriv (eulerδ W) s = s * deriv G s
    rw [heqf.deriv_eq]
  -- replace `hhD2 u`'s inner `δ²W` by `δG` on `Ioo 1 t`
  have hstepA : hadInt α (hhD2 α β u) t = hadInt α (hadInt (β * (2 - α)) (eulerδ G)) t := by
    rw [show hhD2 α β u = hadInt (β * (2 - α)) (eulerδ (eulerδ W)) from rfl]
    exact hadInt_congr_Ioo ht.1.le (fun s hs =>
      hadInt_congr_Ioo hs.1.le (fun s' hs' =>
        hδ2eq s' ⟨hs'.1, lt_trans hs'.2 (lt_trans hs.2 ht.2)⟩))
  -- `δG = δ²W` is `L¹` on `[0, log t]` (from `HadamardAC G` clause 3)
  have hint_δg : IntervalIntegrable (fun σ => eulerδ G (Real.exp σ)) volume 0 (Real.log t) := by
    have hmono := hG.2.2.mono_set (by
      rw [Set.uIcc_of_le hτmem.1.le, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc le_rfl hτmem.2.le)
    refine hmono.congr_uIoo ?_
    rw [Set.uIoo_of_le hτmem.1.le]
    intro σ hσ
    have hlo : (1 : ℝ) < Real.exp σ := Real.one_lt_exp_iff.mpr hσ.1
    have hhi : Real.exp σ < Real.exp 1 := Real.exp_lt_exp.mpr (lt_trans hσ.2 hτmem.2)
    show derivWithin G (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ = eulerδ G (Real.exp σ)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hlo hhi), eulerδ, mul_comm]
  -- order-1 FTC on `Ioo 1 t`
  have hFTC : ∀ s ∈ Set.Ioo 1 t, hadInt 1 (eulerδ G) s = G s - G 1 := fun s hs =>
    hadInt_one_eulerδ_sub_ac hG s ⟨hs.1, (lt_trans hs.2 ht.2).le⟩
  -- linearity split of `ᴴI^{γ-1}(G − G 1)`
  have hsplit : hadInt (γ - 1) (fun s => G s - G 1) t
      = hadInt (γ - 1) G t - G 1 * hadInt (γ - 1) (fun _ => (1 : ℝ)) t := by
    rw [hadInt_sub hγ1' ht.1.le (hG.1.mono hsub) continuousOn_const]
    congr 1
    rw [← hadInt_const_mul (G 1) (fun _ => (1 : ℝ)) ht.1.le]
    simp only [mul_one]
  -- (II) `ᴴI^{γ-1} G = u`
  have hII := hadInt_γm1_eulerδ_eq hα hκ hp hγ1 hucont hw hG hGeq t ht
  -- main chain
  have hchain : hadInt α (hhD2 α β u) t
      = hadInt (γ - 1) G t - G 1 * hadInt (γ - 1) (fun _ => (1 : ℝ)) t := by
    rw [hstepA, hte,
      hadInt_frac_semigroup_gen hαpos hκ hab1 hτmem.1 hint_δg, hord3,
      ← hadInt_frac_semigroup_gen hγ1' one_pos hab2 hτmem.1 hint_δg,
      ← hte, hadInt_congr_Ioo ht.1.le hFTC, hsplit]
  rw [hchain, hadInt_one_eq hγ1' ht.1, show γ - 1 + 1 = γ by ring, hII]
  ring

end HadamardFc
