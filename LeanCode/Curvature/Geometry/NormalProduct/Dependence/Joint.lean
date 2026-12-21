import Curvature.Geometry.NormalProduct.Orbit
import Mathlib.Topology.Connected.Clopen

/-!
# Smooth dependence of orbits in two variables

For `st:main:normal-product`, represent the final state in a full open
neighbourhood in the product of real time and the ambient initial chart.
A fixed intermediate time gives another such representative by composition.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

structure OrbitRep (I : ModelWithCorners ℝ E H) (J : Time.Domain)
    (Γ : M → ℝ → M) (a b : M) where
  D : Set (ℝ × E)
  f : ℝ × E → E
  isOpen : IsOpen D
  smooth : ContDiffOn ℝ ∞ f D
  maps : ∀ s ∈ J.carrier, ∀ q ∈ (extChartAt I a).source, (s,extChartAt I a q) ∈ D →
    Γ q s ∈ (extChartAt I b).source
  agrees : ∀ s ∈ J.carrier, ∀ q ∈ (extChartAt I a).source, (s,extChartAt I a q) ∈ D →
    f (s,extChartAt I a q) = extChartAt I b (Γ q s)

def JointAt (I : ModelWithCorners ℝ E H) (J : Time.Domain) (Γ : M → ℝ → M)
    (p : M) (s : ℝ) : Prop :=
  ∀ a b, p ∈ (extChartAt I a).source → Γ p s ∈ (extChartAt I b).source →
    ∃ R : OrbitRep I J Γ a b, (s,extChartAt I a p) ∈ R.D

variable {I : ModelWithCorners ℝ E H} {J : Time.Domain} {Γ : M → ℝ → M}
    {p a b : M} {s r : ℝ}

theorem OrbitRep.fixed (R : OrbitRep I J Γ a b) (hs : s ∈ J.carrier)
    (hm : (s,extChartAt I a p) ∈ R.D) :
    ChartRepresentative I I (fun q => Γ q s) a b p (fun y => R.f (s,y))
      ((fun y => (s,y)) ⁻¹' R.D) :=
  ⟨R.isOpen.preimage (continuous_const.prodMk continuous_id),hm,
    R.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) (mapsTo_preimage _ _),
    R.maps s hs,R.agrees s hs⟩

namespace JointAt

theorem extensions (hs : s ∈ J.carrier) (h : ∀ p, JointAt I J Γ p s) :
    HasChartExtensions I I (fun q => Γ q s) := by
  intro p a b ha hb
  obtain ⟨R,hm⟩ := h p a b ha hb
  exact ⟨_,_,R.fixed hs hm⟩

theorem continuous {u : J} (h : JointAt I J Γ p u.val) :
    ContinuousAt (fun z : J × M => Γ z.2 z.1.val) (u,p) := by
  let b := Γ p u.val
  obtain ⟨R,hm⟩ := h p b (mem_extChartAt_source p) (mem_extChartAt_source b)
  let Y := fun z : J × M => (z.1.val,extChartAt I p z.2)
  let Z := fun z : J × M => Γ z.2 z.1.val
  have hc : ContinuousAt Y (u,p) := (continuous_subtype_val.comp continuous_fst).continuousAt.prodMk
    ((continuousAt_extChartAt (I := I) p).comp (f := Prod.snd) continuous_snd.continuousAt)
  have he : ∀ᶠ z in 𝓝 (u,p), Z z ∈ (extChartAt I b).source ∧
      R.f (Y z) = extChartAt I b (Z z) := by
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (extChartAt_source_mem_nhds (I := I) p),
      hc.preimage_mem_nhds (R.isOpen.mem_nhds hm)] with z hz hd
    exact ⟨R.maps _ z.1.property _ hz hd,R.agrees _ z.1.property _ hz hd⟩
  have ht : Tendsto (extChartAt I b ∘ Z) (𝓝 (u,p)) (𝓝[(extChartAt I b).target] (extChartAt I b b)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,he.mono fun _ hz => (extChartAt I b).map_source hz.1⟩
    exact (((R.smooth.continuousOn.continuousAt (R.isOpen.mem_nhds hm)).comp
      (f := Y) hc).congr (he.mono fun _ hz => hz.2)).tendsto
  have hd := ((continuousOn_extChartAt_symm (I := I) b) _
    ((extChartAt I b).map_source (mem_extChartAt_source b))).tendsto.comp ht
  rw [(extChartAt I b).left_inv (mem_extChartAt_source b)] at hd
  exact hd.congr' (he.mono fun _ hz => (extChartAt I b).left_inv hz.1)

theorem fixed {u : J} (h : JointAt I J Γ p u.val) :
    ContMDiffAt I I ∞ (fun q => Γ q u.val) p := by
  let b := Γ p u.val
  obtain ⟨R,hm⟩ := h p b (mem_extChartAt_source p) (mem_extChartAt_source b)
  have A := R.fixed u.property hm
  rw [contMDiffAt_iff_target]
  refine ⟨h.continuous.comp (f := fun q => (u,q)) (continuous_const.prodMk continuous_id).continuousAt,?_⟩
  apply ((A.smooth.contDiffAt (A.isOpen.mem_nhds A.mem)).comp_contMDiffAt
    contMDiffAt_extChartAt).congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := I) p,
    (continuousAt_extChartAt (I := I) p).preimage_mem_nhds (A.isOpen.mem_nhds A.mem)] with y hy hu
  exact (A.agrees y hy hu).symm

/-- Compose two open representatives through the fixed time `r`. -/
theorem step (hu : JointAt I J Γ p r) (hv : JointAt I J Γ (Γ p r) s)
    (hr : r ∈ J.carrier) (he : ∀ q v, v ∈ J.carrier → Γ (Γ q r) v = Γ q v)
    (hs : s ∈ J.carrier) : JointAt I J Γ p s := by
  intro a b ha hb
  let m := Γ p r
  have hm := mem_extChartAt_source (I := I) m
  obtain ⟨R,hR⟩ := hu a m ha hm
  obtain ⟨Q,hQ⟩ := hv m b hm (by rwa [he _ _ hs])
  let D := (fun z : ℝ × E => (r,z.2)) ⁻¹' R.D
  let Y := fun z : ℝ × E => (z.1,R.f (r,z.2))
  have ho : IsOpen D := R.isOpen.preimage (continuous_const.prodMk continuous_snd)
  have hd : ContDiffOn ℝ ∞ Y D :=
    contDiffOn_fst.prodMk (R.smooth.comp (contDiffOn_const.prodMk contDiffOn_snd)
      (mapsTo_preimage _ _))
  have hv' (v : ℝ) (q : M) (hq : q ∈ (extChartAt I a).source)
      (hz : (v,extChartAt I a q) ∈ D ∩ Y ⁻¹' Q.D) :
      (v,extChartAt I m (Γ q r)) ∈ Q.D := by
    rw [← R.agrees r hr q hq hz.1]
    exact hz.2
  refine ⟨⟨D ∩ Y ⁻¹' Q.D,Q.f ∘ Y,hd.continuousOn.isOpen_inter_preimage ho Q.isOpen,
    Q.smooth.comp (hd.mono inter_subset_left) inter_subset_right,?_,?_⟩,hR,?_⟩
  · intro v hvs q hq hz
    rw [← he q v hvs]
    exact Q.maps _ hvs _ (R.maps _ hr _ hq hz.1) (hv' _ _ hq hz)
  · intro v hvs q hq hz
    change Q.f (v,R.f (r,extChartAt I a q)) = _
    rw [R.agrees _ hr _ hq hz.1,Q.agrees _ hvs _ (R.maps _ hr _ hq hz.1) (hv' _ _ hq hz),he q v hvs]
  · change (s,R.f (r,extChartAt I a p)) ∈ Q.D
    rw [R.agrees _ hr _ ha hR]
    exact hQ

end JointAt
end Curvature.Temporal
