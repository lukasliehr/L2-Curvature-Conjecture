import Curvature.Optical.Potential.Entries

/-!
# Regular terms of the potential equation

Use local ambient extensions to check the frame entries of the
one-forms as well as the coefficient d. All products involving
a raised slot are finite sums in the given moving basis.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Potential

open NormalFoliation OrientedVolume Atlas ClosedData
open Sharp (X)
open Sharp.Frame (Basis₂)
open Bel.Null (Index)
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s Λ : ℝ} {H : BroadFace.Chart s Λ E M}
    {χ : OpenPartialHomeomorph M E} {z : Base}

local notation "S" => 𝓘(ℝ,E)
local notation "D" => cylinder 0 s X
local notation "W" => cylinder 0 s E

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

theorem inside {z : Base} (hz : z ∈ region s) : z ∈ D :=
  ClosedData.mem (Ioo_subset_Icc_self hz.1)

theorem defect_continuous (H : BroadFace.Chart s Λ E M) :
    ContinuousOn (fun z => H.d.defect (H.Φ z)) D := by
  intro z hz
  obtain ⟨ρ,hρ,hx,_⟩ := positive_chart H hz
  have hh := H.d.dIn_ext hρ (H.mem hz) hx
  have he := (hh.comp (f := H.transport.ΦIn ρ) (x := z) (H.transport.smooth_ΦIn hρ (H.on_face hz) hx) hz
    (H.transport.maps ρ)).regular hz
  refine he.continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ hz
  filter_upwards [H.transport.near (H.on_face hz) hx] with y hy
  exact H.d.d_coordinates hρ (H.mem hy.1.1) hy.2

namespace Frame
variable (f : Frame H)

theorem K_smooth (i j : Index) : ContDiffOn ℝ ∞ (f.K i j) D :=
  H.kP_list_smooth f.e f.smooth i j

theorem B_smooth (i j : Index) : ContDiffOn ℝ ∞ (f.B i j) D :=
  H.chi_list_smooth f.e f.smooth i j

theorem F_smooth (i : Index) : ContDiffOn ℝ ∞ (f.F i) D := by
  intro z hz
  obtain ⟨ρ,hρ,hx,_⟩ := positive_chart H hz
  have hh := H.d.kappaBarIn_ext hρ (H.mem hz) hx
  have he := (hh.comp (f := H.transport.ΦIn ρ) (x := z) (H.transport.smooth_ΦIn hρ (H.on_face hz) hx) hz
    (H.transport.maps ρ)).regular hz
  refine (he.clm_apply (H.smooth_columnIn f.e f.smooth hρ hz hx i)).congr_of_eventuallyEq_of_mem ?_ hz
  filter_upwards [H.transport.near (H.on_face hz) hx] with y hy
  exact H.kappaBar_chart hρ hy.1.1 hy.2 _

theorem dn_smooth (i : Index) : ContDiffOn ℝ ∞ (f.dn i) D := by
  intro z hz
  obtain ⟨ρ,hρ,hx,_⟩ := positive_chart H hz
  have hh := (H.d.lapse_ext ρ hρ _ (H.mem hz).1 hx).derivative (unique H.d.lt)
  have he := (hh.comp (f := H.transport.ΦIn ρ) (x := z) (H.transport.smooth_ΦIn hρ (H.on_face hz) hx) hz
    (H.transport.maps ρ)).regular hz
  refine (he.clm_apply (H.smooth_columnIn f.e f.smooth hρ hz hx i)).congr_of_eventuallyEq_of_mem ?_ hz
  filter_upwards [H.transport.near (H.on_face hz) hx] with y hy
  exact H.dn_chart hρ hy.1.1 hy.2 _

theorem lower_continuous (i j : Index) : ContinuousOn (f.lower i j) D := by
  have hb (i j) := (f.B_smooth i j).continuousOn
  have hk (i j) := (f.K_smooth i j).continuousOn
  have hf i := (f.F_smooth i).continuousOn
  have hd := defect_continuous H
  have hu : ContinuousOn (fun z => ∑ l, f.B i l z * f.K l j z) D :=
    continuousOn_finsetSum _ fun l _ => (hb i l).mul (hk l j)
  have hv : ContinuousOn (fun z => ∑ l, f.B i l z * f.B l j z) D :=
    continuousOn_finsetSum _ fun l _ => (hb i l).mul (hb l j)
  have hc : ContinuousOn (fun _ : Base => (1/2 : ℝ)) D := continuousOn_const
  exact ((f.dn_smooth i).continuousOn.mul (hf j)).add
    (H.n_smooth.continuousOn.mul (((((hf i).mul (hf j)).add hu).sub
      (hd.mul ((hb i j).add (hk i j))) |>.add (hc.mul hv)).add ((hc.mul hd).mul (hb i j))))

theorem K_one (i j : Index) : ContDiffOn ℝ 1 (f.K i j) (region s) :=
  ((f.K_smooth i j).mono (fun _ hz => inside hz)).of_le (by simp)

theorem B_one (i j : Index) : ContDiffOn ℝ 1 (f.B i j) (region s) :=
  ((f.B_smooth i j).mono (fun _ hz => inside hz)).of_le (by simp)

end Frame
end Curvature.Optical.Potential
