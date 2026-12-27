import HadamardFc.HadLemma31

/-!
# Endpoint-aware `C¹`/`C²` regularity atoms (Phase 5.3a, HilferReg support)

`HilferReg α β u` asks for `ᴴI^{2−γ}u ∈ C¹[1,e]` (closed) and `∈ C²(1,e]` (half-open). Our Hadamard
`HasDerivAt` atoms live on the *open* `Ioo 1 e`; promoting them to the closed/half-open intervals
needs the one-sided endpoint-extension theorems `hasDerivWithinAt_Ici/Iic_of_tendsto_deriv`
(a continuous function whose interior derivative has a boundary limit is one-sidedly differentiable
there). The two generic atoms `contDiffOn_one_Icc_of_hasDerivAt` /
`contDiffOn_one_Ioc_of_hasDerivAt` package that once.
-/

namespace HadamardFc

open scoped Real Topology ContDiff
open Set MeasureTheory Filter

/-- **`C¹` on the closed `[1,e]` from an interior `HasDerivAt`.** If `f` and a function `f'` are
continuous on `[1,e]`, and `f` has derivative `f'` on the open `Ioo 1 e`, then `f ∈ C¹[1,e]` and its
`derivWithin` is `f'`. The endpoints use `hasDerivWithinAt_Ici/Iic_of_tendsto_deriv`. -/
lemma contDiffOn_one_Icc_of_hasDerivAt {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 1 (Real.exp 1)))
    (hf' : ContinuousOn f' (Set.Icc 1 (Real.exp 1)))
    (hd : ∀ t ∈ Set.Ioo 1 (Real.exp 1), HasDerivAt f (f' t) t) :
    ContDiffOn ℝ 1 f (Set.Icc 1 (Real.exp 1)) ∧
      ∀ t ∈ Set.Icc 1 (Real.exp 1), derivWithin f (Set.Icc 1 (Real.exp 1)) t = f' t := by
  have h1e : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hud : UniqueDiffOn ℝ (Set.Icc 1 (Real.exp 1)) := uniqueDiffOn_Icc h1e
  have hfdiff : DifferentiableOn ℝ f (Set.Ioo 1 (Real.exp 1)) :=
    fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  -- `deriv f → f' a` as we approach an endpoint through the interior
  have hderiv_eq : ∀ x ∈ Set.Ioo 1 (Real.exp 1), deriv f x = f' x := fun x hx => (hd x hx).deriv
  -- one-sided derivative at `1`
  have hat1 : HasDerivWithinAt f (f' 1) (Set.Icc 1 (Real.exp 1)) 1 := by
    have hlim : Tendsto (fun x => deriv f x) (𝓝[>] 1) (𝓝 (f' 1)) := by
      have hcont : Tendsto f' (𝓝[>] 1) (𝓝 (f' 1)) :=
        (hf'.continuousWithinAt (left_mem_Icc.mpr h1e.le)).mono_left
          (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT h1e) Set.Ioo_subset_Icc_self))
      refine hcont.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT h1e] with x hx using (hderiv_eq x hx).symm
    have := hasDerivWithinAt_Ici_of_tendsto_deriv hfdiff
      ((hf.continuousWithinAt (left_mem_Icc.mpr h1e.le)).mono Set.Ioo_subset_Icc_self)
      (Ioo_mem_nhdsGT h1e) hlim
    exact this.mono Set.Icc_subset_Ici_self
  -- one-sided derivative at `e`
  have hate : HasDerivWithinAt f (f' (Real.exp 1)) (Set.Icc 1 (Real.exp 1)) (Real.exp 1) := by
    have hlim : Tendsto (fun x => deriv f x) (𝓝[<] (Real.exp 1)) (𝓝 (f' (Real.exp 1))) := by
      have hcont : Tendsto f' (𝓝[<] (Real.exp 1)) (𝓝 (f' (Real.exp 1))) :=
        (hf'.continuousWithinAt (right_mem_Icc.mpr h1e.le)).mono_left
          (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT h1e) Set.Ioo_subset_Icc_self))
      refine hcont.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT h1e] with x hx using (hderiv_eq x hx).symm
    have := hasDerivWithinAt_Iic_of_tendsto_deriv hfdiff
      ((hf.continuousWithinAt (right_mem_Icc.mpr h1e.le)).mono Set.Ioo_subset_Icc_self)
      (Ioo_mem_nhdsLT h1e) hlim
    exact this.mono Set.Icc_subset_Iic_self
  -- `HasDerivWithinAt f (f' t)` everywhere on `Icc`
  have hdw : ∀ t ∈ Set.Icc 1 (Real.exp 1),
      HasDerivWithinAt f (f' t) (Set.Icc 1 (Real.exp 1)) t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h1 | h1
    · rw [← h1]; exact hat1
    · rcases eq_or_lt_of_le ht.2 with h2 | h2
      · rw [h2]; exact hate
      · exact (hd t ⟨h1, h2⟩).hasDerivWithinAt
  have hderivWithin : ∀ t ∈ Set.Icc 1 (Real.exp 1), derivWithin f (Set.Icc 1 (Real.exp 1)) t = f' t :=
    fun t ht => (hdw t ht).derivWithin (hud t ht)
  refine ⟨?_, hderivWithin⟩
  rw [contDiffOn_one_iff_derivWithin hud]
  exact ⟨fun t ht => (hdw t ht).differentiableWithinAt, hf'.congr hderivWithin⟩

/-- **`C¹` on the half-open `(1,e]` from an interior `HasDerivAt`.** Like the `Icc` version, but the
singular left endpoint `1 ∉ Ioc` is simply excluded; only the right endpoint `e` needs extension. -/
lemma contDiffOn_one_Ioc_of_hasDerivAt {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioc 1 (Real.exp 1)))
    (hf' : ContinuousOn f' (Set.Ioc 1 (Real.exp 1)))
    (hd : ∀ t ∈ Set.Ioo 1 (Real.exp 1), HasDerivAt f (f' t) t) :
    ContDiffOn ℝ 1 f (Set.Ioc 1 (Real.exp 1)) ∧
      ∀ t ∈ Set.Ioc 1 (Real.exp 1), derivWithin f (Set.Ioc 1 (Real.exp 1)) t = f' t := by
  have h1e : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hud : UniqueDiffOn ℝ (Set.Ioc 1 (Real.exp 1)) := uniqueDiffOn_Ioc 1 (Real.exp 1)
  have hfdiff : DifferentiableOn ℝ f (Set.Ioo 1 (Real.exp 1)) :=
    fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  have hderiv_eq : ∀ x ∈ Set.Ioo 1 (Real.exp 1), deriv f x = f' x := fun x hx => (hd x hx).deriv
  have hate : HasDerivWithinAt f (f' (Real.exp 1)) (Set.Ioc 1 (Real.exp 1)) (Real.exp 1) := by
    have hlim : Tendsto (fun x => deriv f x) (𝓝[<] (Real.exp 1)) (𝓝 (f' (Real.exp 1))) := by
      have hcont : Tendsto f' (𝓝[<] (Real.exp 1)) (𝓝 (f' (Real.exp 1))) :=
        (hf'.continuousWithinAt (right_mem_Ioc.mpr h1e)).mono_left
          (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT h1e) Set.Ioo_subset_Ioc_self))
      refine hcont.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT h1e] with x hx using (hderiv_eq x hx).symm
    have := hasDerivWithinAt_Iic_of_tendsto_deriv hfdiff
      ((hf.continuousWithinAt (right_mem_Ioc.mpr h1e)).mono Set.Ioo_subset_Ioc_self)
      (Ioo_mem_nhdsLT h1e) hlim
    exact this.mono Set.Ioc_subset_Iic_self
  have hdw : ∀ t ∈ Set.Ioc 1 (Real.exp 1),
      HasDerivWithinAt f (f' t) (Set.Ioc 1 (Real.exp 1)) t := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with h2 | h2
    · rw [h2]; exact hate
    · exact (hd t ⟨ht.1, h2⟩).hasDerivWithinAt
  have hderivWithin : ∀ t ∈ Set.Ioc 1 (Real.exp 1),
      derivWithin f (Set.Ioc 1 (Real.exp 1)) t = f' t :=
    fun t ht => (hdw t ht).derivWithin (hud t ht)
  refine ⟨?_, hderivWithin⟩
  rw [contDiffOn_one_iff_derivWithin hud]
  exact ⟨fun t ht => (hdw t ht).differentiableWithinAt, hf'.congr hderivWithin⟩

/-- **`C²` on the half-open `(1,e]` from two interior `HasDerivAt`s.** `f` has interior first and
second derivatives `f', f''`, all continuous on `(1,e]`; the second derivative may blow up only at
the excluded point `1`. -/
lemma contDiffOn_two_Ioc_of_hasDerivAt {f f' f'' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioc 1 (Real.exp 1)))
    (hf' : ContinuousOn f' (Set.Ioc 1 (Real.exp 1)))
    (hf'' : ContinuousOn f'' (Set.Ioc 1 (Real.exp 1)))
    (hd : ∀ t ∈ Set.Ioo 1 (Real.exp 1), HasDerivAt f (f' t) t)
    (hd' : ∀ t ∈ Set.Ioo 1 (Real.exp 1), HasDerivAt f' (f'' t) t) :
    ContDiffOn ℝ 2 f (Set.Ioc 1 (Real.exp 1)) := by
  have hud : UniqueDiffOn ℝ (Set.Ioc 1 (Real.exp 1)) := uniqueDiffOn_Ioc 1 (Real.exp 1)
  obtain ⟨hfC1, hfderiv⟩ := contDiffOn_one_Ioc_of_hasDerivAt hf hf' hd
  obtain ⟨hf'C1, _⟩ := contDiffOn_one_Ioc_of_hasDerivAt hf' hf'' hd'
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_derivWithin hud]
  refine ⟨hfC1.differentiableOn one_ne_zero, by simp, ?_⟩
  exact hf'C1.congr hfderiv

/-- **`HasDerivAt` of `ᴴI^{2−γ}w` for a shape `w`** on `Ioo 1 e`: the derivative is `D1/t` with
`D1 = c·Γγ − k·ᴴI^{2−γ}w + ᴴI^{1−κ}h` (so `δ(ᴴI^{2−γ}w) = D1`, the continuous first derivative).
Same `w₀`-transfer as `eulerδ_hadInt_p_logform`, but exposing the full `HasDerivAt`. -/
lemma hadInt_p_logform_hasDerivAt {α β k c γ : ℝ} (hγeq : γ = α + 2 * β - α * β) (hγ1 : 1 ≤ γ)
    (hα : 1 < α) (hp : 0 < (2 - α) * (1 - β)) {w h : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 1 (Real.exp 1))) (hh : ContinuousOn h (Set.Icc 1 (Real.exp 1)))
    (hform : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      w t = c * (Real.log t) ^ (γ - 1) - k * hadInt 1 w t + hadInt α h t) :
    ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      HasDerivAt (hadInt ((2 - α) * (1 - β)) w)
        ((c * Real.Gamma γ - k * hadInt ((2 - α) * (1 - β)) w t
          + hadInt (1 - β * (2 - α)) h t) / t) t := by
  intro t ht
  have htpos : (0 : ℝ) < t := by linarith [ht.1]
  have htne : t ≠ 0 := htpos.ne'
  set p := (2 - α) * (1 - β) with hpdef
  set κ := β * (2 - α) with hκdef
  have hord : p + α - 1 = 1 - κ := by rw [hpdef, hκdef]; ring
  have hK1 : ∀ s ∈ Set.Ioo 1 (Real.exp 1),
      hadInt p w s
        = c * Real.Gamma γ * Real.log s - k * hadInt (p + 1) w s + hadInt (p + α) h s := by
    intro s hs
    have hcongr : hadInt p w s
        = hadInt p (fun x => c * (Real.log x) ^ (γ - 1) - k * hadInt 1 w x + hadInt α h x) s :=
      hadInt_congr_Ioo hs.1.le (fun x hx => hform x ⟨hx.1, lt_of_lt_of_le hx.2 hs.2.le⟩)
    rw [hcongr, hadInt_p_logform hγeq hγ1 hα hp hw hh s hs]
  set w₀ := fun s => c * Real.Gamma γ * Real.log s - k * hadInt (p + 1) w s + hadInt (p + α) h s
    with hw₀def
  have hμ : 1 < p + α := by linarith
  have hd1 : HasDerivAt (fun s => c * Real.Gamma γ * Real.log s) (c * Real.Gamma γ * t⁻¹) t :=
    (Real.hasDerivAt_log htne).const_mul _
  have hd2 : HasDerivAt (fun s => k * hadInt (p + 1) w s) (k * (hadInt p w t / t)) t :=
    HasDerivAt.const_mul k (hadInt_succ_hasDerivAt hp hw t ht)
  have hd3 : HasDerivAt (fun s => hadInt (p + α) h s) (hadInt (p + α - 1) h t / t) t :=
    hadInt_order_hasDerivAt hμ hh t ht
  have hw₀d : HasDerivAt w₀
      (c * Real.Gamma γ * t⁻¹ - k * (hadInt p w t / t) + hadInt (p + α - 1) h t / t) t :=
    (hd1.sub hd2).add hd3
  have hee : (hadInt p w) =ᶠ[𝓝 t] w₀ :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hK1
  have hDeriv : HasDerivAt (hadInt p w)
      (c * Real.Gamma γ * t⁻¹ - k * (hadInt p w t / t) + hadInt (p + α - 1) h t / t) t :=
    hw₀d.congr_of_eventuallyEq hee
  have htarget : c * Real.Gamma γ * t⁻¹ - k * (hadInt p w t / t) + hadInt (p + α - 1) h t / t
      = (c * Real.Gamma γ - k * hadInt p w t + hadInt (1 - κ) h t) / t := by
    rw [hord]; field_simp
  rw [← htarget]; exact hDeriv

/-- **Continuity of `δ(ᴴI^{1−κ}h)` on the half-open `(1,e]`.** The Caputo derivative
`e₃ = (ᴴrlInt-form(log t) + h(1)(log t)^{−κ}/Γ(1−κ))/t` is continuous away from the singular left
endpoint `1` (where `(log t)^{−κ} → ∞`). This is the `f''`-ingredient that limits `ᴴI^{2−γ}u` to
`C²` on `Ioc` rather than `Icc`. -/
lemma oneSubκ_caputoDeriv_continuousOn_Ioc {κ : ℝ} (hκ1 : κ < 1) {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 1 h (Set.Icc 1 (Real.exp 1))) :
    ContinuousOn (fun t => (rlInt 0 (1 - κ)
        (fun σ => derivWithin h (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ) (Real.log t)
        + h 1 * (Real.log t) ^ (-κ) / Real.Gamma (1 - κ)) / t) (Set.Ioc 1 (Real.exp 1)) := by
  have hβ : (0 : ℝ) < 1 - κ := by linarith
  obtain ⟨_, _, hG'cont⟩ := contDiffOn_one_comp_exp hh
  have hlogne : ∀ t ∈ Set.Ioc 1 (Real.exp 1), Real.log t ≠ 0 :=
    fun t ht => (Real.log_pos ht.1).ne'
  have hlogmaps : Set.MapsTo Real.log (Set.Ioc 1 (Real.exp 1)) (Set.Icc 0 1) :=
    fun t ht => ⟨(Real.log_pos ht.1).le, by
      rw [← Real.log_exp 1]; exact Real.log_le_log (by linarith [ht.1]) ht.2⟩
  have hlogcont : ContinuousOn Real.log (Set.Ioc 1 (Real.exp 1)) :=
    Real.continuousOn_log.mono (fun t ht => (show (0 : ℝ) < t by linarith [ht.1]).ne')
  have hrl : ContinuousOn (fun t => rlInt 0 (1 - κ)
      (fun σ => derivWithin h (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ) (Real.log t))
      (Set.Ioc 1 (Real.exp 1)) :=
    (rlInt_continuousOn hβ hG'cont).comp hlogcont hlogmaps
  have hpow : ContinuousOn (fun t => (Real.log t) ^ (-κ)) (Set.Ioc 1 (Real.exp 1)) :=
    hlogcont.rpow_const (fun t ht => Or.inl (hlogne t ht))
  have hnum : ContinuousOn (fun t => rlInt 0 (1 - κ)
      (fun σ => derivWithin h (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ) (Real.log t)
      + h 1 * (Real.log t) ^ (-κ) / Real.Gamma (1 - κ)) (Set.Ioc 1 (Real.exp 1)) :=
    hrl.add ((hpow.const_mul (h 1)).div_const _)
  exact hnum.div continuousOn_id (fun t ht => by linarith [ht.1])

/-- **(HilferReg, generic `⟸`)** A shape solution `w` has the full Hilfer regularity:
`ᴴI^{2−γ}w ∈ C¹[1,e]` (closed) and `∈ C²(1,e]`. `C¹` holds up to the endpoints because `δ(ᴴI^{2−γ}w)
= D1` extends continuously to `1`; `C²` fails only at `1`, where the forcing's `(log t)^{−κ}` term
makes the second derivative blow up — exactly the paper's `AC²_δ` class. -/
lemma hilferReg_of_logform {α β k c γ : ℝ} (hγeq : γ = α + 2 * β - α * β) (hγ1 : 1 ≤ γ)
    (hα : 1 < α) (hp : 0 < (2 - α) * (1 - β)) (hκ1 : β * (2 - α) < 1)
    {w h : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 1 (Real.exp 1)))
    (hh : ContDiffOn ℝ 1 h (Set.Icc 1 (Real.exp 1)))
    (hform : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      w t = c * (Real.log t) ^ (γ - 1) - k * hadInt 1 w t + hadInt α h t) :
    HilferReg α β w := by
  have h1e : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have h1e' : (1 : ℝ) ≤ Real.exp 1 := h1e.le
  have hβ : (0 : ℝ) < 1 - β * (2 - α) := by linarith
  -- the continuous first derivative `D1` and `f' = D1/t`
  set N := fun t => c * Real.Gamma γ - k * hadInt ((2 - α) * (1 - β)) w t
      + hadInt (1 - β * (2 - α)) h t with hNdef
  set f' := fun t => N t / t with hf'def
  -- the Caputo second-derivative ingredient `e₃`
  set e₃ := fun t => (rlInt 0 (1 - β * (2 - α))
      (fun σ => derivWithin h (Set.Icc 1 (Real.exp 1)) (Real.exp σ) * Real.exp σ) (Real.log t)
      + h 1 * (Real.log t) ^ (-(β * (2 - α))) / Real.Gamma (1 - β * (2 - α))) / t with he₃def
  -- interior derivatives
  have hH1 : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      HasDerivAt (hadInt ((2 - α) * (1 - β)) w) (f' t) t :=
    hadInt_p_logform_hasDerivAt hγeq hγ1 hα hp hw hh.continuousOn hform
  have hDh : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      HasDerivAt (hadInt (1 - β * (2 - α)) h) (e₃ t) t :=
    fun t ht => hadInt_oneSubκ_hasDerivAt hκ1 hh t ht
  -- continuity pieces
  have hpw_Icc : ContinuousOn (hadInt ((2 - α) * (1 - β)) w) (Set.Icc 1 (Real.exp 1)) :=
    hadInt_continuousOn hp h1e' hw
  have hN_Icc : ContinuousOn N (Set.Icc 1 (Real.exp 1)) :=
    (continuousOn_const.sub (hpw_Icc.const_mul k)).add
      (hadInt_continuousOn hβ h1e' hh.continuousOn)
  have hf'_Icc : ContinuousOn f' (Set.Icc 1 (Real.exp 1)) :=
    hN_Icc.div continuousOn_id (fun t ht => by linarith [ht.1])
  have he₃_Ioc : ContinuousOn e₃ (Set.Ioc 1 (Real.exp 1)) :=
    oneSubκ_caputoDeriv_continuousOn_Ioc hκ1 hh
  -- `N'` and `f''`
  have hN' : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      HasDerivAt N (0 - k * f' t + e₃ t) t :=
    fun t ht => ((hasDerivAt_const t (c * Real.Gamma γ)).sub ((hH1 t ht).const_mul k)).add (hDh t ht)
  set f'' := fun t => ((0 - k * f' t + e₃ t) * t - N t * 1) / t ^ 2 with hf''def
  have hf'd : ∀ t ∈ Set.Ioo 1 (Real.exp 1), HasDerivAt f' (f'' t) t :=
    fun t ht => (hN' t ht).div (hasDerivAt_id t) (by linarith [ht.1] : t ≠ 0)
  have hf''_Ioc : ContinuousOn f'' (Set.Ioc 1 (Real.exp 1)) := by
    have hnum : ContinuousOn (fun t => (0 - k * f' t + e₃ t) * t - N t * 1) (Set.Ioc 1 (Real.exp 1)) :=
      (((continuousOn_const.sub ((hf'_Icc.mono Set.Ioc_subset_Icc_self).const_mul k)).add
        he₃_Ioc).mul continuousOn_id).sub ((hN_Icc.mono Set.Ioc_subset_Icc_self).mul continuousOn_const)
    exact hnum.div (continuousOn_id.pow 2) (fun t ht => pow_ne_zero 2 (by linarith [ht.1]))
  refine ⟨(contDiffOn_one_Icc_of_hasDerivAt hpw_Icc hf'_Icc hH1).1,
    contDiffOn_two_Ioc_of_hasDerivAt (hpw_Icc.mono Set.Ioc_subset_Icc_self)
      (hf'_Icc.mono Set.Ioc_subset_Icc_self) hf''_Ioc hH1 hf'd⟩

namespace BVPData

variable (P : BVPData)

/-- **Lemma 3.1, direction `⟸` [MAIN].** If `(u,v)` solves the factored integral equations
`u = Φ₁(u,v,h₁,h₂)`, `v = Φ₂(…)` on `[1,e]` (with `C¹` forcing, `Δ ≠ 0`, and the per-component
non-degeneracy `β_i(2−α_i) > 0`, `(2−α_i)(1−β_i) > 0`), then `(u,v)` solves the sequential
Hilfer–Hadamard BVP (3.1)+(1.2) **and** both components lie in the sharp Hilfer regularity class.

The differential equations are `seqD_Φ₁_eq`/`seqD_Φ₂_eq`, the boundary conditions `boundary_of_phi`
(3.9), and the regularity `hilferReg_of_logform`. -/
theorem lemma31_mpr (hΔ : P.Δ ≠ 0)
    (hκ₁ : 0 < P.β₁ * (2 - P.α₁)) (hγ₁ : 0 < (2 - P.α₁) * (1 - P.β₁))
    (hκ₂ : 0 < P.β₂ * (2 - P.α₂)) (hγ₂ : 0 < (2 - P.α₂) * (1 - P.β₂))
    {h₁ h₂ u v : ℝ → ℝ}
    (hh₁ : ContDiffOn ℝ 1 h₁ (Set.Icc 1 (Real.exp 1)))
    (hh₂ : ContDiffOn ℝ 1 h₂ (Set.Icc 1 (Real.exp 1)))
    (hucont : ContinuousOn u (Set.Icc 1 (Real.exp 1)))
    (hvcont : ContinuousOn v (Set.Icc 1 (Real.exp 1)))
    (hu : ∀ t ∈ Set.Icc 1 (Real.exp 1), u t = P.Φ₁ u v h₁ h₂ t)
    (hv : ∀ t ∈ Set.Icc 1 (Real.exp 1), v t = P.Φ₂ u v h₁ h₂ t) :
    P.SolvesBVP h₁ h₂ u v ∧ HilferReg P.α₁ P.β₁ u ∧ HilferReg P.α₂ P.β₂ v := by
  -- `κ_i < 1`: `β_i(2−α_i) ≤ 2−α_i < 1`
  have hκ1lt : P.β₁ * (2 - P.α₁) < 1 := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 1 - P.β₁ by linarith [P.hβ₁.2])
      (show (0:ℝ) ≤ 2 - P.α₁ by linarith [P.hα₁.2]), P.hα₁.1]
  have hκ2lt : P.β₂ * (2 - P.α₂) < 1 := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 1 - P.β₂ by linarith [P.hβ₂.2])
      (show (0:ℝ) ≤ 2 - P.α₂ by linarith [P.hα₂.2]), P.hα₂.1]
  -- the shape (integral-equation) forms on `Ioo`
  have hformU : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      u t = (P.X₁ u v h₁ h₂ + P.A * P.X₂ u v h₁ h₂) / P.Δ * (Real.log t) ^ (P.γ₁ - 1)
        - P.k₁ * hadInt 1 u t + hadInt P.α₁ h₁ t := by
    intro t ht; rw [hu t ⟨ht.1.le, ht.2.le⟩]; unfold BVPData.Φ₁; ring
  have hformV : ∀ t ∈ Set.Ioo 1 (Real.exp 1),
      v t = (P.X₂ u v h₁ h₂ + P.B * P.X₁ u v h₁ h₂) / P.Δ * (Real.log t) ^ (P.γ₂ - 1)
        - P.k₂ * hadInt 1 v t + hadInt P.α₂ h₂ t := by
    intro t ht; rw [hv t ⟨ht.1.le, ht.2.le⟩]; unfold BVPData.Φ₂; ring
  obtain ⟨hu1, hue, hv1, hve⟩ := P.boundary_of_phi hΔ hucont hvcont hu hv
  refine ⟨⟨P.seqD_Φ₁_eq hγ₁ hκ₁ hκ1lt hucont hh₁ hu,
      P.seqD_Φ₂_eq hγ₂ hκ₂ hκ2lt hvcont hh₂ hv, hu1, hv1, hue, hve⟩, ?_, ?_⟩
  · exact hilferReg_of_logform (rfl : P.γ₁ = P.α₁ + 2 * P.β₁ - P.α₁ * P.β₁)
      P.one_le_γ₁ P.hα₁.1 hγ₁ hκ1lt hucont hh₁ hformU
  · exact hilferReg_of_logform (rfl : P.γ₂ = P.α₂ + 2 * P.β₂ - P.α₂ * P.β₂)
      P.one_le_γ₂ P.hα₂.1 hγ₂ hκ2lt hvcont hh₂ hformV

end BVPData

end HadamardFc
