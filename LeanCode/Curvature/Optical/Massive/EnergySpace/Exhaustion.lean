import Curvature.Optical.Massive.EnergySpace.Cutoff

/-!
# Global recovery from the covariant weak equations

For `st:fm110-2:energy-space`, a compact cutoff makes the
coordinate derivative square integrable. Pass its uniform bound
to the whole plane, then remove the cutoff cost by using the
global absorption estimate.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real ContDiff
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace.Shift

open Sharp (X time slab openSlab)
open Sharp.Euclidean (SliceGradient)
open Sobolev (L2Class Hs Gradient axis HasWeakDeriv HasWeakGradient)

variable {s M : ℝ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (A : Shift s M V)
    {v : Base → V} {w : Base → Gradient 2 V}

def truncated (η : Bump) (v : Base → V) (w : Base → Gradient 2 V) :=
  η.cut w + η.row v + A.apply (η.cut v)

theorem truncate (η : Bump) (hv : MemLp v 2 (slab s)) (hw : MemLp w 2 (slab s))
    (h : A.Weak v w) : MemLp (A.truncated η v w) 2 (slab s) ∧
    eLpNorm (A.truncated η v w) 2 (slab s) ≤
      2 * (eLpNorm w 2 (slab s) + 2 * eLpNorm v 2 (slab s)) +
      factor M * eLpNorm v 2 (slab s) := by
  obtain ⟨hm,hb⟩ := η.cut_mem hv
  obtain ⟨hm',hb'⟩ := η.cut_mem hw
  obtain ⟨hr,he⟩ := η.row_mem hv
  have hc := hm'.add hr
  have ht := hc.add (η.shift_mem A hv)
  refine ⟨ht,(A.reverse hm hc ((slice_iff hm ht).mpr (η.localized A h))).trans ?_⟩
  exact add_le_add (mul_le_mul_right ((eLpNorm_add_le hm'.1 hr.1 (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
    (add_le_add hb' he)) _) (mul_le_mul_right hb _)

theorem recover (hv : MemLp v 2 (slab s)) (hw : MemLp w 2 (slab s))
    (h : A.Weak v w) : SliceGradient s v (w + A.apply v) := by
  choose η hη using Bump.exists_radius
  have ht : ∀ᵐ z ∂slab s,
      Tendsto (fun n => A.truncated (η n) v w z) atTop (𝓝 ((w + A.apply v) z)) := by
    refine .of_forall fun z => tendsto_const_nhds.congr' ?_
    have hi : ∀ᶠ n : ℕ in atTop, ‖z.2‖ < (n:ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
    filter_upwards [hi] with n hn
    have hh := hη n z.2 hn
    have hr : (η n).row v z = 0 := by
      apply PiLp.ext
      intro i
      change fderiv ℝ (η n).φ z.2 (axis i) • v z = 0
      rw [hh.fderiv_eq,fderiv_const_apply,zero_apply,zero_smul]
    simp [truncated,apply,Bump.cut,hh.eq_of_nhds,hr]
  have hi := Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := fun n => A.truncated (η n) v w)
    (.of_forall fun n => (A.truncate (η n) hv hw h).2)
    (fun n => (A.truncate (η n) hv hw h).1.1) ht
  have hm : MemLp (w + A.apply v) 2 (slab s) := by
    refine ⟨hw.1.add (A.measurable hv.1),hi.trans_lt ?_⟩
    have := hv.2
    have := hw.2
    have := factor_lt M
    finiteness
  exact (slice_iff hv hm).mpr h

theorem recover_bound (hv : MemLp v 2 (slab s)) (hw : MemLp w 2 (slab s))
    (h : A.Weak v w) : eLpNorm (w + A.apply v) 2 (slab s) ≤
      2 * eLpNorm w 2 (slab s) + factor M * eLpNorm v 2 (slab s) :=
  A.reverse hv hw (A.recover hv hw h)

theorem iff_spatial (hv : MemLp v 2 (slab s)) :
    (∃ w, MemLp w 2 (slab s) ∧ A.Weak v w) ↔
      ∃ U : ℝ → Hs.realSpace 1 2 V, Spatial s v U := by
  constructor
  · rintro ⟨w,hw,h⟩
    exact spatial_of_gradient hv (A.recover hv hw h)
  rintro ⟨U,hU⟩
  obtain ⟨g,hg,_⟩ := hU.gradient
  exact ⟨A.covariant v g,(A.forward hv hg).1,(A.forward hv hg).2.1⟩

theorem unique (hv : MemLp v 2 (slab s)) {w' : Base → Gradient 2 V}
    (hw : MemLp w 2 (slab s)) (hw' : MemLp w' 2 (slab s))
    (h : A.Weak v w) (h' : A.Weak v w') : w =ᵐ[slab s] w' := by
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  have he := (A.recover hv hw h).unique (A.recover hv hw' h')
  filter_upwards [he] with z hz using add_right_cancel hz

end Curvature.Optical.Massive.EnergySpace.Shift
