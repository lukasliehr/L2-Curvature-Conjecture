import Curvature.Initial.Strip.Charts.Inverse
import Curvature.Initial.Continuity.Parameters

/-!
# Moving Cartesian axes and heights

The coordinates of a fixed physical point are computed using
the transpose of the parameter-dependent orthogonal matrix. A
single common-extension interval provides a smooth equation even
near the terminal graph.
-/

open Filter Metric Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Initial.Strip.Charts
open Parabolic
open Parabolic.Graph (Field Plane Ambient Label Φ speed slope strip vertical horizontal point)
open Continuity (Incoming region times)
open Continuity.Parameters (Family)
open GraphExtension (U plus Phi_at)
open Sobolev (axis)

abbrev Site := Ambient × Plane

variable (F : Family) {l : Plane}

def height (l : Plane) (w : Label) := w.1 + F.value (l,w)

theorem height_eq (hl : l ∈ F.Λ) : height F l = (F.u l hl).solution.f :=
  funext fun w => congrArg (w.1 + ·) (F.value_eq hl w)

def coordinates (p : Site) := euclideanOperator (F.Q p.2)ᵀ p.1
def y (p : Site) := horizontal (coordinates F p)
def z (p : Site) := vertical (coordinates F p)

def inverse (p : Site) := phase (F.S p.2) (height F p.2) (coordinates F p)
def top (p : Site) := height F p.2 (2,y F p)

def strict (F : Family) : Set Site :=
  {p | p.2 ∈ F.Λ ∧ -2 < z F p ∧ z F p < top F p}

def closed (F : Family) : Set Site :=
  {p | p.2 ∈ F.Λ ∧ -2 ≤ z F p ∧ z F p ≤ top F p}

theorem smooth_coordinates : ContDiffOn ℝ ∞ (coordinates F) (univ ×ˢ F.Λ) := by
  apply (contDiffOn_piLp 2).mpr
  intro i
  simp only [coordinates,Continuity.Transport.transpose_apply]
  have hQ : ContDiffOn ℝ ∞ (fun w : Site => F.Q w.2) (univ ×ˢ F.Λ) :=
    F.smooth.comp contDiffOn_snd fun _ hp => hp.2
  exact ContDiffOn.sum fun j _ =>
    ((RicciCoordinates.coord j i).contDiff.comp_contDiffOn hQ).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn contDiffOn_fst)

theorem smooth_y : ContDiffOn ℝ ∞ (y F) (univ ×ˢ F.Λ) :=
  horizontal.contDiff.comp_contDiffOn (smooth_coordinates F)

theorem smooth_z : ContDiffOn ℝ ∞ (z F) (univ ×ˢ F.Λ) :=
  vertical.contDiff.comp_contDiffOn (smooth_coordinates F)

theorem smooth_top : ContDiffOn ℝ ∞ (top F) (univ ×ˢ F.Λ) :=
  contDiffOn_const.add (F.regularity.1.comp
    (contDiffOn_snd.prodMk (contDiffOn_const.prodMk (smooth_y F)))
      fun _ hp => ⟨hp.2,right_mem_Icc.mpr (by norm_num),trivial⟩)

theorem open_strict : IsOpen (strict F) := by
  let W := (univ : Set Ambient) ×ˢ F.Λ
  have hw : IsOpen W := isOpen_univ.prod F.isOpen
  have h₁ := (smooth_z F).continuousOn.isOpen_inter_preimage hw (isOpen_Ioi (a := (-2:ℝ)))
  have h₂ := ((smooth_top F).continuousOn.sub (smooth_z F).continuousOn).isOpen_inter_preimage
    hw (isOpen_Ioi (a := (0:ℝ)))
  refine (show _ = strict F from ?_) ▸ h₁.inter h₂
  ext p
  simp only [strict,mem_setOf,mem_inter_iff,mem_prod,mem_univ,true_and,mem_preimage,mem_Ioi,
    Pi.sub_apply,sub_pos]
  tauto

theorem flat (hl : l ∈ F.Λ) (s : ℝ) (hs : s ∈ times (-1)) (v : Plane) :
    height F l (s,v) = s := by
  have hh : ((-1:ℝ):WithTop ℝ) < F.S l :=
    (WithTop.coe_lt_coe.mpr (by norm_num : (-1:ℝ) < 2)).trans (F.last l hl)
  rw [height_eq F hl]
  exact (Continuity.Flat.collar (F.u l hl) (F.prepared hl) hh).height s hs v

def extendedHeight (w : Pointwise.Point Plane) := plus (height F w.1) w.2

theorem extended_smooth {V : Set Plane} {B : ℝ} (ho : IsOpen V) (hs : V ⊆ F.Λ)
    (hc : ContDiffOn ℝ ∞ F.value (Pointwise.strip (-2) B V)) :
    ContDiffOn ℝ ∞ (extendedHeight F) (V ×ˢ strip (Iio B)) := by
  intro w hw
  by_cases h : w.2.1 < -1
  · have hh : extendedHeight F =ᶠ[𝓝 w] fun q => q.2.1 := by
      filter_upwards [continuous_fst.continuousAt.eventually (ho.mem_nhds hw.1),
        (continuous_fst.comp continuous_snd).continuousAt.eventually (gt_mem_nhds h)] with q hq hq'
      change q.2.1 < -1 at hq'
      rcases lt_or_ge q.2.1 (-2) with ht|ht
      · exact GraphExtension.below ht _
      exact (GraphExtension.plus_at ht q.2.2).trans (flat F (hs hq) _ ⟨ht,hq'.le⟩ _)
    exact (contDiffAt_snd.fst.congr_of_eventuallyEq hh).contDiffWithinAt
  have ht : -2 < w.2.1 := by linarith
  have hm : Pointwise.strip (-2) B V ∈ 𝓝 w :=
    mem_of_superset ((ho.prod (isOpen_Ioo.prod isOpen_univ)).mem_nhds
      (show w ∈ V ×ˢ strip (Ioo (-2) B) from ⟨hw.1,⟨ht,hw.2.1⟩,trivial⟩))
      fun _ hq => ⟨hq.1,Ioo_subset_Icc_self hq.2.1,trivial⟩
  refine ((contDiffAt_snd.fst.add (hc.contDiffAt hm)).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(continuous_fst.comp continuous_snd).continuousAt.eventually
    (lt_mem_nhds ht)] with q hq
  exact GraphExtension.plus_at (show -2 ≤ q.2.1 from le_of_lt hq) q.2.2

end Curvature.Initial.Strip.Charts
