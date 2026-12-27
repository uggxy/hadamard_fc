import HadamardFc.OpCont
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc

/-!
# `F` as a self-map of the pair space (Phase 3.5–3.6)

We package `F = (F₁, F₂)` as a map `Fop : Pair → Pair`, where
`Pair = WithLp 1 (C(Icc 1 e, ℝ) × C(Icc 1 e, ℝ))` carries the paper's sum norm
`‖(u,v)‖ = ‖u‖∞ + ‖v‖∞` (D4) and is a complete space.

A continuous map `u : C(Icc 1 e, ℝ)` is turned into a total function `ext u : ℝ → ℝ`
via `Set.IccExtend`, which is continuous and agrees with `u` on `[1,e]`.  The nonlinearities
`f, g` satisfy:

* **(H1)** `JointCont f`: `ContinuousOn` of the uncurried `f` on `[1,e] × ℝ × ℝ`
  (`Set.Icc 1 e ×ˢ univ`) — *not* global continuity, so examples with a `log t` factor are allowed.
* **(H2)** (used in Phase 3.7) a Lipschitz bound for `t ∈ [1,e]`.

Continuity of each component of `Fop p` follows from `Φ₁_continuousOn` / `Φ₂_continuousOn`
together with `continuousOn_comp_nonlin` (the composed nonlinearity is continuous on `[1,e]`).
-/

namespace HadamardFc

open scoped Real BigOperators
open intervalIntegral MeasureTheory

/-- `1 ≤ e`. -/
theorem one_le_exp_one : (1:ℝ) ≤ Real.exp 1 := by nlinarith [Real.add_one_le_exp (1:ℝ)]

/-- The continuous-function space on `[1,e]` (sup norm; complete). -/
abbrev Cf := C(Set.Icc (1:ℝ) (Real.exp 1), ℝ)

/-- The pair space with the paper's sum norm `‖u‖∞ + ‖v‖∞` (D4). -/
abbrev Pair := WithLp 1 (Cf × Cf)

/-- Extend `u ∈ C(Icc 1 e, ℝ)` to a total function on `ℝ`. -/
noncomputable def ext (u : Cf) : ℝ → ℝ := Set.IccExtend one_le_exp_one u

lemma continuousOn_ext (u : Cf) : ContinuousOn (ext u) (Set.Icc 1 (Real.exp 1)) :=
  ((map_continuous u).Icc_extend' (h := one_le_exp_one)).continuousOn

lemma ext_of_mem (u : Cf) {x : ℝ} (hx : x ∈ Set.Icc 1 (Real.exp 1)) : ext u x = u ⟨x, hx⟩ :=
  Set.IccExtend_of_mem (h := one_le_exp_one) _ hx

/-- Hypothesis (H1): joint continuity of `f` on `[1,e] × ℝ × ℝ`. -/
def JointCont (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun q : ℝ × ℝ × ℝ => f q.1 q.2.1 q.2.2)
    (Set.Icc 1 (Real.exp 1) ×ˢ (Set.univ : Set (ℝ × ℝ)))

/-- Under (H1), the composed nonlinearity `s ↦ f s (u s) (v s)` is continuous on `[1,e]`. -/
lemma continuousOn_comp_nonlin {f : ℝ → ℝ → ℝ → ℝ} {u v : ℝ → ℝ} (hf : JointCont f)
    (hu : ContinuousOn u (Set.Icc 1 (Real.exp 1))) (hv : ContinuousOn v (Set.Icc 1 (Real.exp 1))) :
    ContinuousOn (fun s => f s (u s) (v s)) (Set.Icc 1 (Real.exp 1)) :=
  hf.comp (continuousOn_id.prodMk (hu.prodMk hv)) (fun _ hs => ⟨hs, Set.mem_univ _⟩)

namespace BVPData
variable (P : BVPData)

/-- The first component of `F p` as a continuous map on `[1,e]`. -/
noncomputable def F₁cm (f g : ℝ → ℝ → ℝ → ℝ) (hf : JointCont f) (u v : Cf) : Cf :=
  ⟨fun t => P.F₁ f g (ext u) (ext v) ↑t, by
    apply continuousOn_iff_continuous_domRestrict.mp
    exact P.Φ₁_continuousOn (continuousOn_ext u)
      (continuousOn_comp_nonlin hf (continuousOn_ext u) (continuousOn_ext v))⟩

/-- The second component of `F p` as a continuous map on `[1,e]`. -/
noncomputable def F₂cm (f g : ℝ → ℝ → ℝ → ℝ) (hg : JointCont g) (u v : Cf) : Cf :=
  ⟨fun t => P.F₂ f g (ext u) (ext v) ↑t, by
    apply continuousOn_iff_continuous_domRestrict.mp
    exact P.Φ₂_continuousOn (continuousOn_ext v)
      (continuousOn_comp_nonlin hg (continuousOn_ext u) (continuousOn_ext v))⟩

/-- The fixed-point operator `F = (F₁, F₂)` as a self-map of `Pair` (3.13)–(3.14). -/
noncomputable def Fop (f g : ℝ → ℝ → ℝ → ℝ) (hf : JointCont f) (hg : JointCont g) :
    Pair → Pair :=
  fun p => WithLp.toLp 1 (P.F₁cm f g hf p.fst p.snd, P.F₂cm f g hg p.fst p.snd)

/-- The underlying function of `(Fop p).fst` on `[1,e]` is `F₁`. -/
@[simp] lemma Fop_fst_apply (f g : ℝ → ℝ → ℝ → ℝ) (hf : JointCont f) (hg : JointCont g)
    (p : Pair) (t : Set.Icc (1:ℝ) (Real.exp 1)) :
    (P.Fop f g hf hg p).fst t = P.F₁ f g (ext p.fst) (ext p.snd) ↑t := rfl

@[simp] lemma Fop_snd_apply (f g : ℝ → ℝ → ℝ → ℝ) (hf : JointCont f) (hg : JointCont g)
    (p : Pair) (t : Set.Icc (1:ℝ) (Real.exp 1)) :
    (P.Fop f g hf hg p).snd t = P.F₂ f g (ext p.fst) (ext p.snd) ↑t := rfl

end BVPData
end HadamardFc
