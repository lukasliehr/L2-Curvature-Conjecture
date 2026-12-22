import Curvature.Measure.CompactIntegrals
import Curvature.Measure.ProductDivergence.Normal
import Curvature.Optical.Lapse.Interval
import Mathlib.Analysis.Convex.Measure

/-!
# Integrals of coordinate derivatives on a product

For `st:fm109-2:divergence-curvature`, on `B × ℝᵈ` with a closed interval
or half-line `B`. The field is C¹ up to the faces and vanishes off a
compact set. Fubini, in the order of the coordinate, removes the planar
derivatives and evaluates the normal derivative at the finite faces.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.ProductDivergence

open Sobolev (axis)

variable {d : ℕ} {B : Set ℝ} {K : Set (Base d)} {u : Base d → ℝ} {a b : ℝ}

/-- The product of a time set with the whole plane. -/
abbrev domain (d : ℕ) (B : Set ℝ) : Set (Base d) := B ×ˢ (univ : Set (Plane d))

theorem unique (hB : UniqueDiffOn ℝ B) : UniqueDiffOn ℝ (domain d B) := hB.prod uniqueDiffOn_univ

theorem restrict_domain : (volume.restrict B).prod (volume : Measure (Plane d)) =
    (volume : Measure (Base d)).restrict (domain d B) := by
  conv_lhs => rw [← Measure.restrict_univ (μ := (volume : Measure (Plane d)))]
  exact Measure.prod_restrict _ _

/-- A C¹ scalar up to the faces with compact support in the closed product. -/
structure Compact (B : Set ℝ) (K : Set (Base d)) (u : Base d → ℝ) : Prop where
  closed : IsClosed B
  unique : UniqueDiffOn ℝ B
  compact : IsCompact K
  smooth : ContDiffOn ℝ 1 u (domain d B)
  zero : ∀ z ∈ domain d B, z ∉ K → u z = 0

namespace Compact

variable (h : Compact B K u)
include h

theorem deriv_zero {z : Base d} (hz : z ∈ domain d B) (hk : z ∉ K) :
    fderivWithin ℝ u (domain d B) z = 0 := by
  have he : u =ᶠ[𝓝[domain d B] z] fun _ => (0:ℝ) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (h.compact.isClosed.isOpen_compl.mem_nhds hk)] with y hy hn using h.zero y hy hn
  rw [he.fderivWithin_eq (h.zero z hz hk),fderivWithin_fun_const]
  rfl

theorem deriv_continuous (v : Base d) :
    ContinuousOn (fun z => fderivWithin ℝ u (domain d B) z v) (domain d B) :=
  (h.smooth.continuousOn_fderivWithin (ProductDivergence.unique h.unique) le_rfl).clm_apply
    continuousOn_const

theorem integrable (v : Base d) :
    IntegrableOn (fun z => fderivWithin ℝ u (domain d B) z v) (domain d B) := by
  have hd : IsClosed (domain d B) := h.closed.prod isClosed_univ
  have hi : IntegrableOn (fun z => fderivWithin ℝ u (domain d B) z v) (domain d B ∩ K) :=
    ((h.deriv_continuous v).mono inter_subset_left).integrableOn_compact
      (h.compact.inter_left hd)
  refine hi.of_forall_sdiff_eq_zero hd.measurableSet fun z hz => ?_
  rw [h.deriv_zero hz.1 fun hk => hz.2 ⟨hz.1,hk⟩]
  rfl

theorem slice {w : ℝ} (hw : w ∈ B) (y : Plane d) :
    HasFDerivAt (fun x => u (w,x)) ((fderivWithin ℝ u (domain d B) (w,y)).comp
      (ContinuousLinearMap.inr ℝ ℝ (Plane d))) y := by
  have hd := ((h.smooth (w,y) ⟨hw,mem_univ _⟩).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  have he : HasFDerivAt (fun x : Plane d => (w,x)) (ContinuousLinearMap.inr ℝ ℝ (Plane d)) y :=
    (hasFDerivAt_const w y).prodMk (hasFDerivAt_id _)
  have hm : MapsTo (fun x : Plane d => (w,x)) univ (domain d B) := fun _ _ => ⟨hw,mem_univ _⟩
  exact (hd.comp y he.hasFDerivWithinAt hm).hasFDerivAt univ_mem

theorem line {w : ℝ} (hw : w ∈ B) (y : Plane d) :
    HasDerivWithinAt (fun r => u (r,y)) (fderivWithin ℝ u (domain d B) (w,y) (1,0)) B w := by
  have hd := ((h.smooth (w,y) ⟨hw,mem_univ _⟩).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  have he : HasDerivAt (fun r : ℝ => (r,y)) (1,0) w :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have hm : MapsTo (fun r : ℝ => (r,y)) B (domain d B) := fun _ hr => ⟨hr,mem_univ _⟩
  exact hd.comp_hasDerivWithinAt w he.hasDerivWithinAt hm

/-- The planar derivatives integrate to zero, on every slice. -/
theorem tangential (i : Fin d) :
    ∫ z in domain d B, fderivWithin ℝ u (domain d B) z (0,axis i) = 0 := by
  have hi := h.integrable (0,axis i)
  rw [IntegrableOn,← restrict_domain] at hi
  rw [← restrict_domain,integral_prod _ hi]
  refine (setIntegral_congr_fun h.closed.measurableSet fun w hw => ?_).trans
    (integral_zero _ _)
  have hs : ContDiff ℝ 1 fun x => u (w,x) := contDiffOn_univ.mp
    (h.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ => ⟨hw,mem_univ _⟩)
  have hk : IsCompact (Prod.snd '' K) := h.compact.image continuous_snd
  have ha : ‖(axis i : Plane d)‖ = 1 := by simp [axis]
  have hz := (compact_partial_open isOpen_univ hk (subset_univ _) hs.contDiffOn
    (fun x hx => h.zero (w,x) ⟨hw,mem_univ _⟩ fun hm => hx.2 ⟨(w,x),hm,rfl⟩) ha).2
  rw [setIntegral_univ] at hz
  refine Eq.trans (integral_congr_ae (.of_forall fun y => ?_)) hz
  exact (DFunLike.congr_fun (h.slice hw y).fderiv (axis i)).symm

/-- Integrate the normal derivative on each line first. -/
theorem normal_first :
    ∫ z in domain d B, fderivWithin ℝ u (domain d B) z (1,0) =
      ∫ y, ∫ w in B, fderivWithin ℝ u (domain d B) (w,y) (1,0) := by
  have hi := h.integrable (1,0)
  rw [IntegrableOn,← restrict_domain] at hi
  rw [← restrict_domain,integral_prod_symm _ hi]

end Compact

theorem line_interval (hab : a < b) (h : Compact (Icc a b) K u) (y : Plane d) :
    ∫ w in Icc a b, fderivWithin ℝ u (domain d (Icc a b)) (w,y) (1,0) = u (b,y) - u (a,y) :=
  (Optical.Lapse.interval_ftc (fun _ hw => (h.line hw y).continuousWithinAt)
    ((h.deriv_continuous (1,0)).comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hw => ⟨hw,mem_univ y⟩)
    (fun _ hw => (h.line (Ioo_subset_Icc_self hw) y).hasDerivAt (Icc_mem_nhds hw.1 hw.2))
    le_rfl hab.le le_rfl).2.symm

/-- The support is bounded below, so the artificial lower face contributes zero. -/
theorem line_half (h : Compact (Iic b) K u) (y : Plane d) :
    ∫ w in Iic b, fderivWithin ℝ u (domain d (Iic b)) (w,y) (1,0) = u (b,y) := by
  obtain ⟨m,hm⟩ := (h.compact.image continuous_fst).bddBelow
  let a := min (m-1) (b-1)
  have hab : a < b := (min_le_right _ _).trans_lt (sub_one_lt b)
  have hout : ∀ w ≤ a, ∀ x : Plane d, (w,x) ∉ K := fun w hw x hk =>
    (hw.trans_lt ((min_le_left _ _).trans_lt (sub_one_lt m))).not_ge (hm ⟨(w,x),hk,rfl⟩)
  have hs : Icc a b ⊆ Iic b := fun _ h => h.2
  have hz : ∀ w ∈ Iic b \ Icc a b, fderivWithin ℝ u (domain d (Iic b)) (w,y) (1,0) = 0 :=
    fun w hw => by
      have hl : w ≤ a := not_lt.mp fun hn => hw.2 ⟨hn.le,hw.1⟩
      rw [h.deriv_zero ⟨hw.1,mem_univ _⟩ (hout w hl y)]
      rfl
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic hs hz]
  have he := (Optical.Lapse.interval_ftc (a := a) (b := b) (f := fun r => u (r,y))
    (fun _ hw => ((h.line (hs hw) y).continuousWithinAt).mono hs)
    ((h.deriv_continuous (1,0)).comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hw => ⟨hs hw,mem_univ y⟩)
    (fun _ hw => (h.line hw.2.le y).hasDerivAt (Iic_mem_nhds hw.2))
    le_rfl hab.le le_rfl).2.symm
  refine he.trans ?_
  rw [h.zero (a,y) ⟨hab.le,mem_univ _⟩ (hout a le_rfl y),sub_zero]

end Curvature.ProductDivergence
