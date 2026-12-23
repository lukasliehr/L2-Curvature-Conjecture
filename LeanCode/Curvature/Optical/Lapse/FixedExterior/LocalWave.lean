import Curvature.Optical.Lapse.FixedExterior.Joint
import Curvature.Optical.PhaseSlab.Calculus.Normal
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# The wave operator of a function given in one chart

Input for `st:lapse:fixed-exterior:bound`. The phase is given only in the exterior chart. The wave
operator at a point depends on the germ of the function there, so a cutoff supported in the chart
reduces the coordinate formula to globally regular functions. For a phase which is jointly smooth
in the angle the wave operator is jointly smooth too, up to both time faces.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Optical.Lapse.FixedExterior
open AngularGeometry
open AngularGeometry.NormalSlab hiding region
open SlabCalculus hiding first
open Angular (Sphere)
open ClosedData (coords)
open NormalFoliation.OrientedVolume (timeFirst)
open Slab (side coord)

variable {J : Time.Domain} {E M F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {χ ξ : OpenPartialHomeomorph M E} {v w : ℝ × M → F} {p : ℝ × M}
    {z : ℝ × E}

omit [FiniteDimensional ℝ E] [ChartedSpace E M] in
/-- The first two derivatives within the slab depend on the germ of the function. -/
theorem jets_germ (h : coord χ v =ᶠ[𝓝 z] coord χ w) :
    SlabCalculus.first J χ v z = SlabCalculus.first J χ w z ∧ second J χ v z = second J χ w z := by
  have h1 : SlabCalculus.first J χ v =ᶠ[𝓝 z] SlabCalculus.first J χ w := by
    filter_upwards [h.eventually_nhds] with y hy
    exact EventuallyEq.fderivWithin_eq_of_nhds (𝕜 := ℝ) hy
  exact ⟨h1.eq_of_nhds,EventuallyEq.fderivWithin_eq_of_nhds (𝕜 := ℝ) h1⟩

omit [FiniteDimensional ℝ E] in
theorem waveIn_germ (g : SlabMetric J E M) (b : Basis (Fin 3) ℝ E)
    (h : coord χ v =ᶠ[𝓝 z] coord χ w) : g.waveIn b χ v z = g.waveIn b χ w z := by
  obtain ⟨h1,h2⟩ := jets_germ (J := J) h
  simp only [SlabMetric.waveIn,h1,h2]

omit [FiniteDimensional ℝ E] [ChartedSpace E M] [InnerProductSpace ℝ E] [NormedSpace ℝ F]
  [NormedAddCommGroup F] in
theorem coord_germ {W : Set M} (hW : IsOpen W) (h : ∀ t, ∀ x ∈ W, v (t,x) = w (t,x))
    (hp : p.2 ∈ W) (hx : p.2 ∈ χ.source) : coord χ v =ᶠ[𝓝 (coords χ p)] coord χ w := by
  have hU : IsOpen (univ ×ˢ (χ.target ∩ χ.symm ⁻¹' W) : Set (ℝ × E)) :=
    isOpen_univ.prod (χ.isOpen_inter_preimage_symm hW)
  have hz : coords χ p ∈ (univ ×ˢ (χ.target ∩ χ.symm ⁻¹' W) : Set (ℝ × E)) := by
    refine ⟨mem_univ _,χ.map_source hx,?_⟩
    change χ.symm (χ p.2) ∈ W
    rwa [χ.left_inv hx]
  filter_upwards [hU.mem_nhds hz] with y hy
  exact h y.1 _ hy.2.2

variable [IsManifold 𝓘(ℝ,E) ∞ M]

omit [FiniteDimensional ℝ E] in
/-- The product with a cutoff supported in the chart is regular on the whole slab. -/
theorem cutoff_regular (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hv : ContDiffOn ℝ (2:ℕ) (coord χ v) (region J χ)) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) (hs : tsupport f ⊆ χ.source) :
    Regular E J 2 fun q => f q.2 • v q := by
  refine regular_iff.mpr fun t ht x => ?_
  by_cases hx : x ∈ χ.source
  · refine ⟨χ,hχ,hx,?_⟩
    have h1 : ContDiffWithinAt ℝ (2:ℕ) (coord χ v) (side J.carrier E) (t,χ x) := by
      have hc := hv (t,χ x) ⟨ht,χ.map_source hx⟩
      rw [region_eq] at hc
      exact (contDiffWithinAt_inter ((isOpen_univ.prod χ.open_target).mem_nhds
        ⟨mem_univ _,χ.map_source hx⟩)).mp hc
    have h2 : ContDiffOn ℝ ∞ (f ∘ χ.symm) χ.target :=
      contMDiffOn_iff_contDiffOn.mp
        (hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hχ))
    have h3 : ContDiffAt ℝ (2:ℕ) (fun z : ℝ × E => (f ∘ χ.symm) z.2) (t,χ x) :=
      ContDiffAt.comp (g := f ∘ χ.symm) (f := fun z : ℝ × E => z.2) (t,χ x)
        ((contDiffOn_infty.mp h2 2).contDiffAt (χ.open_target.mem_nhds (χ.map_source hx)))
        contDiffAt_snd
    exact h3.contDiffWithinAt.smul h1
  · refine ⟨chartAt E x,chart_mem_maximalAtlas x,mem_chart_source E x,?_⟩
    have hW : IsOpen (tsupport f)ᶜ := (isClosed_tsupport f).isOpen_compl
    have h := coord_germ (v := fun q => f q.2 • v q) (w := fun _ => (0:F)) (p := (t,x)) hW
      (fun s y hy => by rw [image_eq_zero_of_notMem_tsupport hy,zero_smul]) (fun h => hx (hs h))
      (mem_chart_source E x)
    exact ((contDiffAt_const (c := (0:F))).congr_of_eventuallyEq h).contDiffWithinAt

variable [T2Space M] (D : NormalSlab J E M)

/-- The coordinate formula for the wave operator of a function which is regular in one chart. -/
theorem box_local (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hv : ContDiffOn ℝ (2:ℕ) (coord χ v) (region J χ)) (b : Basis (Fin 3) ℝ E)
    (hp : p.1 ∈ J.carrier) (hx : p.2 ∈ χ.source) :
    box D v p = (ofNormal D).waveIn b χ v (coords χ p) := by
  obtain ⟨f,-,hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ,E)) p.2).mem_iff.mp
    (χ.open_source.mem_nhds hx)
  let v' : ℝ × M → F := fun q => f q.2 • v q
  have hv' : Regular E J 2 v' := cutoff_regular hχ hv f.contMDiff hf
  obtain ⟨W,hW,ho,hpW⟩ := mem_nhds_iff.mp f.eventuallyEq_one
  have he : ∀ t, ∀ x ∈ W, v (t,x) = v' (t,x) := fun t x hx => by
    change _ = f x • v (t,x)
    rw [show f x = 1 from hW hx,one_smul]
  have h1 : box D v p = box D v' p :=
    waveIn_germ _ _ (coord_germ ho he hpW (mem_chart_source E p.2))
  rw [h1,box_chart D hv' b hχ hp hx]
  exact (waveIn_germ _ _ (coord_germ ho he hpW hx)).symm

/-- The wave operator of a jointly smooth family is jointly smooth in the chart. -/
theorem box_joint {u : ℝ × M × Sphere → F} (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hu : JointOn (region J χ) fun z : (ℝ × E) × Sphere => u (z.1.1,χ.symm z.1.2,z.2)) :
    JointOn (region J χ) fun z : (ℝ × E) × Sphere =>
      box D (fun q => u (q.1,q.2,z.2)) (z.1.1,χ.symm z.1.2) := by
  let g := ofNormal D
  let b := timeFirst (finBasisOfFinrankEq ℝ E D.dimension)
  have h₁ := hu.within region_unique
  have h₂ := hu.within_twice region_unique
  have hK : (g.chart hχ).toPatch.K = region J χ := Set.ext fun z => mem_patchK
  have hΓ : ContDiffOn ℝ ∞ (g.connection χ) (region J χ) := hK ▸ (g.chart hχ).smooth_Γ
  have hi : ContDiffOn ℝ ∞ (fun z => (g.inChart χ z).inverse) (region J χ) :=
    hK ▸ (g.chart hχ).smooth_inverse
  have hr (a) : ContDiffOn ℝ ∞ (fun z => (g.inChart χ z).inverse
      (b.coord a).toContinuousLinearMap) (region J χ) := hi.clm_apply contDiffOn_const
  have hc (a) : ContDiffOn ℝ ∞ (fun z => g.connection χ z (b a) ((g.inChart χ z).inverse
      (b.coord a).toContinuousLinearMap)) (region J χ) :=
    (hΓ.clm_apply contDiffOn_const).clm_apply (hr a)
  have hs : JointOn (region J χ) fun z : (ℝ × E) × Sphere => ∑ a,
      (second J χ (fun q => u (q.1,q.2,z.2)) z.1 (b a) ((g.inChart χ z.1).inverse
          (b.coord a).toContinuousLinearMap) -
        SlabCalculus.first J χ (fun q => u (q.1,q.2,z.2)) z.1 (g.connection χ z.1 (b a)
          ((g.inChart χ z.1).inverse (b.coord a).toContinuousLinearMap))) := by
    refine JointOn.sum fun a _ => ?_
    exact ((h₂.apply (jointOn_base contDiffOn_const)).apply (jointOn_base (hr a))).sub
      (h₁.apply (jointOn_base (hc a)))
  refine hs.congr fun z hz θ => ?_
  have hx := χ.map_target hz.2
  have hc : coords χ (z.1,χ.symm z.2) = z := Prod.ext rfl (χ.right_inv hz.2)
  have hw := box_local (p := (z.1,χ.symm z.2)) (v := fun q => u (q.1,q.2,θ)) D hχ
    (contDiffOn_infty.mp (hu.at_angle θ) 2) (finBasisOfFinrankEq ℝ E D.dimension) hz.1 hx
  rw [hc,g.waveIn_eq _ hχ hz,
    metricTrace_eq (g.inChart_invertible hχ hz) (g.inChart_symm hχ hz)] at hw
  exact hw

end Curvature.Optical.Lapse.FixedExterior
