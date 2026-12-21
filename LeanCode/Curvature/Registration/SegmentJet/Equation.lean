import Curvature.Registration.SegmentJet.Basic
import Curvature.Geometry.ChartChange
import Curvature.Optical.Flow.Smooth

/-!
# First-jet equation on a coordinate segment

For `st:registration:common-vacuum:segment-jet`, compare the two
first jets along the same straight coordinate segment. The field below
is smooth on an open Euclidean domain even when the segment lies on
a face. Its differential equation uses metric transport on the side
where the given maps are defined.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Registration.SegmentJet

open Chart Optical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev State (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := F × (E →L[ℝ] F)

def line (x v : E) (s : ℝ) : E := x + s • v

def domain (x v : E) (U : Set E) (V : Set F) : Set (ℝ × State E F) :=
  {z | line x v z.1 ∈ U ∧ z.2.1 ∈ V}

def equation (x v : E) (G : E → Form E) (H : F → Form F)
    (z : ℝ × State E F) : State E F :=
  (z.2.2 v,z.2.2.comp (christoffel G (line x v z.1) v) -
    (christoffel H z.2.1 (z.2.2 v)).comp z.2.2)

def jet (x v : E) (f : E → F) (s : ℝ) : State E F :=
  (f (line x v s), fderiv ℝ f (line x v s))

variable {G : E → Form E} {H : F → Form F} {U U' W : Set E} {V : Set F}
    {x v : E} {f f' : E → F}

theorem line_smooth (x v : E) : ContDiff ℝ ∞ (line x v) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

theorem open_domain (x v : E) (hu : IsOpen U) (hv : IsOpen V) :
    IsOpen (domain x v U V) :=
  (hu.preimage ((line_smooth x v).continuous.comp continuous_fst)).inter
    (hv.preimage (continuous_fst.comp continuous_snd))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem smooth_equation (x v : E) (hg : IsMetricOn G U) (hh : IsMetricOn H V) :
    ContDiffOn ℝ ∞ (equation x v G H) (domain x v U V) := by
  letI := FiniteDimensional.complete ℝ E
  letI := FiniteDimensional.complete ℝ F
  have ha : ContDiffOn ℝ ∞ (fun z : ℝ × State E F => z.2.2) (domain x v U V) :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have hb := ha.clm_apply (contDiffOn_const (c := v))
  have hs : ContDiffOn ℝ ∞ (fun z : ℝ × State E F => christoffel G (line x v z.1))
      (domain x v U V) :=
    hg.smooth_christoffel.comp ((line_smooth x v).comp contDiff_fst).contDiffOn (fun _ hz => hz.1)
  have ht : ContDiffOn ℝ ∞ (fun z : ℝ × State E F => christoffel H z.2.1)
      (domain x v U V) :=
    hh.smooth_christoffel.comp (contDiff_fst.comp contDiff_snd).contDiffOn (fun _ hz => hz.2)
  exact hb.prodMk ((ha.clm_comp (hs.clm_apply contDiffOn_const)).sub
    ((ht.clm_apply hb).clm_comp ha))

theorem jet_derivative (hf : MetricPullbackOn f G H W U V) {s : ℝ}
    (hs : line x v s ∈ W) :
    HasDerivAt (jet x v f) (equation x v G H (s,jet x v f s)) s := by
  have hc : HasDerivAt (line x v) v s := by
    simpa only [one_smul] using! (((hasDerivAt_id' s).smul_const v).const_add x)
  have hy := ((hf.contDiffAt hs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hc
  have hb := ((hf.contDiffAt_fderiv hs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hc
  have he : fderiv ℝ (fderiv ℝ f) (line x v s) v =
      (fderiv ℝ f (line x v s)).comp (christoffel G (line x v s) v) -
        (christoffel H (f (line x v s)) (fderiv ℝ f (line x v s) v)).comp
          (fderiv ℝ f (line x v s)) := by
    ext w
    rw [sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      hf.christoffel_map hs,add_sub_cancel_right]
  rw [he] at hb
  exact hy.prodMk hb

theorem solution (hf : MetricPullbackOn f G H W U V) (hg : W ⊆ U')
    (hs : ∀ s ∈ Icc (0:ℝ) 1, line x v s ∈ W) :
    Solution (domain x v U' V) (equation x v G H) (Icc 0 1) (jet x v f) := by
  refine ⟨nonempty_Icc.mpr zero_le_one,ordConnected_Icc,fun s h =>
    (jet_derivative hf (hs s h)).continuousAt.continuousWithinAt,fun s h =>
      ⟨hg (hs s h),hf.mapsTo (hs s h)⟩,fun _ s h =>
    (jet_derivative hf (hs s h)).hasDerivWithinAt⟩

/-- Both pullbacks can be restricted to different neighbourhoods.
The segment need only lie in their common part. -/
theorem equal_on_segment {W₁ W₂ U₁ U₂ : Set E} (hg : IsMetricOn G U)
    (hf : MetricPullbackOn f G H W₁ U₁ V) (hf' : MetricPullbackOn f' G H W₂ U₂ V)
    (hu : W₁ ⊆ U) (hu' : W₂ ⊆ U)
    (hs : ∀ s ∈ Icc (0:ℝ) 1, line x v s ∈ W₁ ∩ W₂)
    (he : f x = f' x) (hd : fderiv ℝ f x = fderiv ℝ f' x) :
    f (x+v) = f' (x+v) ∧ fderiv ℝ f (x+v) = fderiv ℝ f' (x+v) := by
  have hc := solution hf hu (fun s h => (hs s h).1)
  have hc' := solution hf' hu' (fun s h => (hs s h).2)
  have ho := open_domain x v hg.isOpen hf.target.isOpen
  have hi : jet x v f 0 = jet x v f' 0 := by simp [jet,line,he,hd]
  have h := hc.unique hc' ho (spatialRegular_of_smooth ho (smooth_equation x v hg hf.target))
    le_top (left_mem_Icc.mpr zero_le_one) hi (right_mem_Icc.mpr zero_le_one)
  simpa only [jet,line,one_smul,Prod.mk.injEq] using h

end Curvature.Registration.SegmentJet
