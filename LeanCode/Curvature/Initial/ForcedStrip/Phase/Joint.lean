import Curvature.Initial.ForcedStrip.Phase.Derivative
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Smoothness in the original axes and the direction together

Definition 49.5 (`st:initial-angular:setting`), part (S2). A local
extension in any hemisphere chart pulls back to an ambient smooth
extension by the two coordinate projections. Conversely the given
extensions restrict to smooth functions in the sphere atlas.
-/

open Filter Set Manifold
open scoped Matrix.Norms.Frobenius ContDiff Topology Manifold
noncomputable section

namespace Curvature.Initial.ForcedStrip
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane Label)
open Local.Rotation (Index patch open_patch project project_smooth)

namespace Phase

variable (F : Phase) {w : Sphere} {x : Ambient}

def LocalAt (w : Sphere) (x : Ambient) : Prop :=
  ∃ (O : Set (Ambient × Ambient)) (v : Ambient × Ambient → ℝ),
    IsOpen O ∧ (x,w.val) ∈ O ∧ ContDiffOn ℝ ∞ v O ∧
    ∀ p ∈ F.joint, (p.1,p.2.val) ∈ O → F.u p = v (p.1,p.2.val)

theorem local_of_chart {c : Index} {U : Set Sphere} (hu : IsOpen U) (hw : w ∈ U)
    {O : Set (Ambient × Plane)} (ho : IsOpen O) (hx : (x,project c w.val) ∈ O)
    {v : Ambient × Plane → ℝ} (hv : ContDiffOn ℝ ∞ v O)
    (he : ∀ p ∈ F.joint, p.2 ∈ U → (p.1,project c p.2.val) ∈ O →
      F.u p = v (p.1,project c p.2.val)) : F.LocalAt w x := by
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hu
  let L : Ambient × Ambient → Ambient × Plane := fun z => (z.1,project c z.2)
  have hc : ContDiff ℝ ∞ L := contDiff_fst.prodMk ((project_smooth c).comp contDiff_snd)
  refine ⟨(Prod.snd ⁻¹' V) ∩ L ⁻¹' O,v ∘ L,
    (hV.preimage continuous_snd).inter (ho.preimage hc.continuous),⟨hw,hx⟩,
    hv.comp hc.contDiffOn (fun _ hz => hz.2),fun p hp hz => he p hp hz.1 hz.2⟩

theorem interior_iff (p : Ambient × Sphere) :
    p ∈ F.interiorSet ↔
      -2 < inner ℝ p.1 p.2.val ∧ inner ℝ p.1 p.2.val < F.f p.2 (2,F.foot p.2 p.1) :=
  F.inside_iff _ _

theorem open_inside (w : Sphere) : IsOpen (F.inside w) := by
  have hc : Continuous (fun x : Ambient => inner ℝ x w.val) := continuous_id.inner continuous_const
  have ht := (F.slice w (show (2:ℝ) ∈ Continuity.times 2 from
    right_mem_Icc.mpr (by norm_num))).continuous.comp (EntireGraph.foot_smooth (F.Q w)).continuous
  rw [show F.inside w = _ from Set.ext (F.inside_iff w)]
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc ht)

end Phase

namespace S2

variable {F : Phase} (h : S2 F)
include h

theorem smooth_joint :
    ContMDiffOn (𝓘(ℝ,Ambient).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ F.u F.interiorSet := by
  intro p hp
  have hx : p.1 ∈ F.S p.2 := hp.1
  obtain ⟨O,v,ho,hpO,hv,he⟩ := h.local_u p.2 p.1 hx
  let L : Ambient × Sphere → Ambient × Ambient := fun z => (z.1,z.2.val)
  letI : Fact (Module.finrank ℝ Ambient = 2+1) := ⟨finrank_euclideanSpace_fin⟩
  have hc : ContMDiff (𝓘(ℝ,Ambient).prod (𝓡 2)) 𝓘(ℝ,Ambient × Ambient) ∞ L :=
    contMDiff_fst.prodMk_space ((contMDiff_coe_sphere (E := Ambient) (n := 2)).comp contMDiff_snd)
  have hh := ((hv.contDiffAt (ho.mem_nhds hpO)).contMDiffAt).comp p (hc p)
  apply ContMDiffAt.contMDiffWithinAt
  refine hh.congr_of_eventuallyEq ?_
  filter_upwards [h.open_interior.mem_nhds hp,
    hc.continuous.continuousAt.preimage_mem_nhds (ho.mem_nhds hpO)] with y hy hy'
  exact he y hy.1 hy'

theorem smooth_inverse (w : Sphere) :
    ContDiffOn ℝ ∞ (F.labels w) (F.inside w) :=
  (h.smooth_labels w).mono (fun _ hx => hx.1)

end S2
end Curvature.Initial.ForcedStrip
