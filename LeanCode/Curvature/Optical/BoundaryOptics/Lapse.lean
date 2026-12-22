import Curvature.Optical.BoundaryOptics.Connection

/-!
# The incoming optical lapse derivative at both caps

For `st:fd096-3:boundary-optics` the derivatives at the caps are the
derivatives of the local representatives from the interior. No field
equation is required of any extension off the slab.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.BoundaryOptics.Input

open NormalFoliation Coarea ClosedData

variable {c : ℝ} (d : Input c) {p : Interior c} {z : Z}

local notation "ι" => ClosedData.includeInterior

theorem extend_eq {E : Type*} [TopologicalSpace E] [T2Space E] {F G : Z → E}
    (hz : z ∈ slab c) (hr : d.regular z) (hf : ContinuousWithinAt F (slab c) z)
    (hg : ContinuousWithinAt G (slab c) z)
    (he : ∀ q ∈ d.region, F (ι q) = G (ι q)) : F z = G z := by
  let W := Ioo 0 c ×ˢ (univ : Set X)
  have hc : z ∈ closure W := by
    rw [show W = _ from rfl, closure_prod_eq, closure_Ioo d.pos.ne, closure_univ]
    exact hz
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hc
  have hs : W ⊆ slab c := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  refine tendsto_nhds_unique_of_eventuallyEq (hf.mono hs) (hg.mono hs) ?_
  filter_upwards [self_mem_nhdsWithin, (d.regular_near hz hr).filter_mono
    (nhdsWithin_mono z hs)] with y hy h
  exact he (⟨y.1,hy.1⟩,y.2) h

def delta (z : Z) := d.k z (d.N z) (d.N z)
def q (z : Z) := diff c (Real.log ∘ d.a.n) z (space (d.N z))
def defect := d.delta - d.q
def nu := d.delta + d.q

theorem spatial_diff {F : Z → ℝ} (hz : z ∈ slab c) (hf : ExtendsAt ∞ (slab c) z F) :
    diff c F z (space (d.N z)) = fderiv ℝ (slice F z.1) z.2 (d.N z) := by
  have hh := slice_fderiv (z := z) hz.1 ((hf.regular hz).differentiableWithinAt (by simp))
  unfold slice
  rw [hh.fderiv]
  rfl

theorem q_spatial (hz : z ∈ slab c) :
    d.q z = fderiv ℝ (slice (Real.log ∘ d.a.n) z.1) z.2 (d.N z) :=
  d.spatial_diff hz ((d.n_ext z hz).log hz (d.positive z hz))

theorem defect_ext (hz : z ∈ slab c) (hr : d.regular z) :
    ExtendsAt ∞ (slab c) z d.defect := by
  have hN := d.N_ext hz hr
  have hk := ((d.k_ext hz).clm_apply hN hz).clm_apply hN hz
  have hn := ((d.n_ext z hz).log hz (d.positive z hz)).derivative (unique d.pos)
  exact hk.sub (hn.clm_apply (d.spaceN_ext hz hr) hz) hz

theorem defect_interior (p : Interior c) : d.phase.d p = d.defect (ι p) := by
  have hn := (d.n_ext _ (included p)).log (included p) (d.positive _ (included p))
  rw [Phase.d, Phase.kappa, act, interior_diff (f := Real.log ∘ d.a.lapseValue) hn
    Filter.EventuallyEq.rfl, d.N_interior,
    defect, Pi.sub_apply, delta, d.k_interior]
  rfl

theorem outgoing_b (hz : z ∈ slab c) (hr : d.regular z) :
    diff c d.b z (d.L z) = -d.b z * d.defect z := by
  have hb := d.b_ext hz hr
  have hf := (hb.derivative (unique d.pos)).clm_apply (d.L_ext hz hr) hz
  refine d.extend_eq (F := fun y => diff c d.b y (d.L y))
    (G := fun y => -d.b y * d.defect y) hz hr (hf.regular hz).continuousWithinAt
    ((hb.regular hz).continuousWithinAt.neg.mul
      ((d.defect_ext hz hr).regular hz).continuousWithinAt) ?_
  intro p hp
  have he : d.phase.b =ᶠ[𝓝 p] d.b ∘ ι := .of_forall d.b_interior
  have hh := d.phase.generator_b hp
  rw [act, interior_diff (d.b_ext (included p) hp) he, d.L_interior, d.b_interior,
    d.defect_interior] at hh
  exact hh

theorem incoming_diff {F : Z → ℝ} (hz : z ∈ slab c) (hf : ExtendsAt ∞ (slab c) z F) :
    diff c F z (d.B z) = diff c F z (d.L z) -
      2 * fderiv ℝ (slice F z.1) z.2 (d.N z) := by
  rw [← d.spatial_diff hz hf, B, L, map_sub, map_add]
  ring

theorem incoming_b (hz : z ∈ slab c) (hr : d.regular z) :
    diff c d.b z (d.B z) =
      -d.b z * d.defect z - 2 * fderiv ℝ (slice d.b z.1) z.2 (d.N z) := by
  rw [d.incoming_diff hz (d.b_ext hz hr), d.outgoing_b hz hr]

end Curvature.Optical.BoundaryOptics.Input
