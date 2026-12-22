import Curvature.Einstein.BottomConstraints.Regularity
import Curvature.Einstein.Spacetime

/-!
# A positive normal extension and its Ricci tensor

In `st:fd029-7:bottom-constraints` the local extensions can be chosen
on a common open neighbourhood, with positive lapse and spatial metric.
The ambient Ricci tensor of any metric representative vanishes on the
original slab up to its two faces.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.BottomConstraints

structure NormalExtension (s : ℝ) (U : Set SpatialVector) (n : X → ℝ) (g : X → Sym 3) where
  V : Set X
  openSet : IsOpen V
  N : X → ℝ
  G : X → Sym 3
  lapse : ContDiffOn ℝ ∞ N V
  spatial : ContDiffOn ℝ ∞ G V
  positive : ∀ z ∈ V, 0 < N z
  definite : ∀ z ∈ V, (G z).val.PosDef
  lapse_eq : EqOn N n (domain s U ∩ V)
  spatial_eq : EqOn G g (domain s U ∩ V)

variable {s : ℝ} {U : Set SpatialVector} {n : X → ℝ} {g : X → Sym 3} {z : X}

theorem domain_closure (hs : 0 < s) : domain s U ⊆ closure (inside s U) := by
  intro y hy
  have hm : MapsTo (fun t => point t (spacePart y)) (Ioo 0 s) (inside s U) :=
    fun _ ht => mem_inside.mpr ⟨ht,hy.2⟩
  have hc : Continuous (fun t => point t (spacePart y)) :=
    spacetime.continuous.comp (continuous_id.prodMk continuous_const)
  have h := hm.closure hc
  rw [closure_Ioo hs.ne] at h
  simpa only [point_spacePart] using h hy.1

namespace Data

variable (d : Data s U n g)
include d

theorem extension (hz : z ∈ domain s U) : ∃ A : NormalExtension s U n g, z ∈ A.V := by
  obtain ⟨N,V,ho,hv,hn,hen⟩ := d.lapse z hz
  obtain ⟨G,W,ho',hw,hg,heg⟩ := d.spatial z hz
  have hpos : IsOpen {a : Sym 3 | a.val.PosDef} :=
    (Symmetric.isOpen_posDef (Fin 3)).preimage
      (continuous_subtype_val.subtype_mk (fun a : Sym 3 => symm a))
  have hl := hn.continuousOn.isOpen_inter_preimage ho (isOpen_Ioi (a := (0:ℝ)))
  have hq := hg.continuousOn.isOpen_inter_preimage ho' hpos
  have hN : 0 < N z := by rw [hen ⟨hz,hv⟩]; exact d.positive _ hz
  have hG : (G z).val.PosDef := by rw [heg ⟨hz,hw⟩]; exact d.definite _ hz
  exact ⟨⟨_,hl.inter hq,N,G,hn.mono (fun _ h => h.1.1),hg.mono (fun _ h => h.2.1),
    fun _ h => h.1.2,fun _ h => h.2.2,fun _ h => hen ⟨h.1,h.2.1.1⟩,
    fun _ h => heg ⟨h.1,h.2.2.1⟩⟩,⟨hv,hN⟩,hw,hG⟩

theorem ricci_on_extension {V : Set X} {m : X → Chart.Form X} (hm : Chart.IsMetricOn m V)
    (he : EqOn m (ambient n g) (domain s U ∩ V)) (hz : z ∈ domain s U ∩ V) :
    Chart.ricci m z = 0 := by
  have hi := d.metric_inside
  have hu : UniqueDiffOn ℝ (inside s U ∩ V) := (hi.isOpen.inter hm.isOpen).uniqueDiffOn
  have hΓ := hm.christoffel_eqOn hi hu inter_subset_right inter_subset_left
    (he.mono (inter_subset_inter_left _ inside_subset))
  have hd := Chart.fderiv_eqOn hu hm.isOpen hi.isOpen inter_subset_right inter_subset_left
    hm.smooth_christoffel hi.smooth_christoffel hΓ
  have hc : z ∈ closure (inside s U ∩ V) :=
    hm.isOpen.closure_inter ⟨domain_closure d.duration hz.1,hz.2⟩
  refine ((hm.smooth_ricci.continuousOn z hz.2).mono inter_subset_right).eq_const_of_mem_closure
    hc (fun y hy => ?_)
  rw [← d.vacuum y hy.1,Chart.ricci,Chart.ricci,Chart.ricciEnd,Chart.ricciEnd,
    Chart.curvatureOp,Chart.curvatureOp,hΓ hy,hd hy]

end Data

namespace NormalExtension

variable (A : NormalExtension s U n g)

theorem metric : Chart.IsMetricOn (ambient A.N A.G) A.V :=
  ambient_metric A.openSet A.lapse A.spatial A.positive A.definite

theorem agree : EqOn (ambient A.N A.G) (ambient n g) (domain s U ∩ A.V) := by
  intro y hy
  have he : coefficients A.N A.G y = coefficients n g y := by
    apply Subtype.ext
    change block (-(A.N y)^2) 0 0 (A.G y).val = _
    rw [A.lapse_eq hy,A.spatial_eq hy]
    rfl
  exact congrArg (fun a : Sym 4 => RicciCoordinates.form a.val) he

theorem ricci (d : Data s U n g) (hz : z ∈ domain s U ∩ A.V) :
    Chart.ricci (ambient A.N A.G) z = 0 :=
  d.ricci_on_extension A.metric A.agree hz

theorem derivative (d : Data s U n g) (hz : z ∈ domain s U ∩ A.V) :
    fderivWithin ℝ g (domain s U) z = fderiv ℝ A.G z := by
  have he : A.G =ᶠ[𝓝[domain s U] z] g := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (A.openSet.mem_nhds hz.2)] with y hy hv using A.spatial_eq ⟨hy,hv⟩
  rw [← he.fderivWithin_eq_of_mem hz.1]
  exact fderivWithin_eq_fderiv (d.unique z hz.1)
    ((A.spatial.contDiffAt (A.openSet.mem_nhds hz.2)).differentiableAt (by simp))

end NormalExtension
end Curvature.Einstein.BottomConstraints
