import Curvature.Aggregation.AssembledError.Product
import Curvature.Exterior.ScaledPhase.Germs

/-!
# The wave operator of a family of functions

For `st:fm147-1:classical-moment`. The coefficients of the wave operator of a normal product
extend smoothly through the caps, since matrix inversion is smooth near an invertible metric.
Hence the wave operator of a family which is jointly smooth in the event and the angle, by local
extension through both caps, is jointly smooth in the same sense.
-/

open Filter Manifold Module Set IsManifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology
noncomputable section

namespace Curvature.Aggregation.AssembledError

open Angular (ChartPlane Sphere)
open Chart (Form Lin)
open Exterior.ScaledPhase (germ_pair)
open NormalFoliation.OrientedVolume (timeFirst)
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab (side_unique)
open Optical.ClosedData (coords productForm productForm_smooth)
open Optical.Slab (Germ SmoothParam coord germ_iff side)
open Optical.SlabCalculus (Regular box box_chart fderivWithin_region first formIn_normal
  metricTrace_eq ofNormal ofNormal_connection region region_unique second)

section Germs

variable {E Y F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {I : Set ℝ}

/-- The derivatives in time and space at a fixed parameter extend smoothly through the caps. -/
theorem germ_slab_deriv (hI : UniqueDiffOn ℝ (side I E)) {f : ℝ × E × Y → F} {z : ℝ × E × Y}
    (hf : Germ I f z) : Germ I (fun q => fderivWithin ℝ (fun w : ℝ × E => f (w.1,w.2,q.2.2))
      (side I E) (q.1,q.2.1)) z := by
  obtain ⟨U,g,ho,hz,hg,he⟩ := hf.open_extension
  let A : ℝ × E →L[ℝ] ℝ × E × Y :=
    (ContinuousLinearMap.fst ℝ ℝ E).prod ((ContinuousLinearMap.snd ℝ ℝ E).prod 0)
  refine germ_iff.mpr ⟨U,fun q => (fderiv ℝ g q).comp A,ho,hz,
    (hg.fderiv_of_isOpen ho (by simp)).clm_comp contDiffOn_const,fun q hq => ?_⟩
  have hs : (q.1,q.2.1) ∈ side I E := ⟨hq.1.1,mem_univ _⟩
  have ha : HasFDerivAt (fun w : ℝ × E => (w.1,w.2,q.2.2)) A (q.1,q.2.1) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const _ _))
  have hd : HasFDerivAt (fun w : ℝ × E => g (w.1,w.2,q.2.2)) ((fderiv ℝ g q).comp A)
      (q.1,q.2.1) :=
    ((hg.contDiffAt (ho.mem_nhds hq.2)).differentiableAt (by simp)).hasFDerivAt.comp
      (q.1,q.2.1) ha
  have hn : (fun w : ℝ × E => f (w.1,w.2,q.2.2)) =ᶠ[𝓝[side I E] (q.1,q.2.1)]
      fun w => g (w.1,w.2,q.2.2) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ha.continuousAt (ho.mem_nhds hq.2))] with w hw hw'
    exact (he ⟨⟨hw.1,mem_univ _⟩,hw'⟩).symm
  exact ((hd.hasFDerivWithinAt.congr_of_eventuallyEq hn (hn.eq_of_nhdsWithin hs)).fderivWithin
    (hI _ hs)).symm

/-- The derivatives of a function of time and space extend smoothly through the caps. -/
theorem germ_deriv (hI : UniqueDiffOn ℝ (side I E)) {f : ℝ × E → F} {z : ℝ × E}
    (hf : Germ I f z) : Germ I (fderivWithin ℝ f (side I E)) z := by
  obtain ⟨U,g,ho,hz,hg,he⟩ := hf.open_extension
  refine germ_iff.mpr ⟨U,fderiv ℝ g,ho,hz,hg.fderiv_of_isOpen ho (by simp),fun q hq => ?_⟩
  have hn : f =ᶠ[𝓝[side I E] q] g := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hq.2)] with w hw hw'
    exact (he ⟨hw,hw'⟩).symm
  rw [hn.fderivWithin_eq (hn.eq_of_nhdsWithin hq.1)]
  exact (((hg.contDiffAt (ho.mem_nhds hq.2)).differentiableAt (by simp)).fderivWithin
    (hI _ hq.1)).symm

/-- A function of time and space as a function with a parameter. -/
theorem germ_base {f : ℝ × E → F} {z : ℝ × E × Y} (hf : Germ I f (z.1,z.2.1)) :
    Germ I (fun q : ℝ × E × Y => f (q.1,q.2.1)) z :=
  hf.precomp (a := fun q : ℝ × E × Y => (q.1,q.2.1)) isOpen_univ (mem_univ _)
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
    fun _ hq => ⟨hq.1,mem_univ _⟩

theorem germ_map {a : F → G} (ha : ContDiff ℝ ∞ a) {f : ℝ × E → F} {z : ℝ × E}
    (hz : z ∈ side I E) (hf : Germ I f z) : Germ I (fun q => a (f q)) z :=
  hf.postcomp hz isOpen_univ (mem_univ _) ha.contDiffOn

theorem germ_apply {L : ℝ × E → F →L[ℝ] G} {f : ℝ × E → F} {z : ℝ × E} (hz : z ∈ side I E)
    (hL : Germ I L z) (hf : Germ I f z) : Germ I (fun q => L q (f q)) z :=
  germ_map (a := fun p : (F →L[ℝ] G) × F => p.1 p.2) isBoundedBilinearMap_apply.contDiff hz
    (germ_pair hL hf)

theorem germ_sub {f g : ℝ × E → F} {z : ℝ × E} (hz : z ∈ side I E)
    (hf : Germ I f z) (hg : Germ I g z) : Germ I (fun q => f q - g q) z :=
  germ_map (a := fun p : F × F => p.1 - p.2) (contDiff_fst.sub contDiff_snd) hz (germ_pair hf hg)

theorem germ_comp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {L : ℝ × E → F →L[ℝ] G}
    {K : ℝ × E → H →L[ℝ] F} {z : ℝ × E} (hz : z ∈ side I E) (hL : Germ I L z)
    (hK : Germ I K z) : Germ I (fun q => (L q).comp (K q)) z :=
  germ_map (a := fun p : (F →L[ℝ] G) × (H →L[ℝ] F) => p.1.comp p.2)
    (contDiff_fst.clm_comp contDiff_snd) hz (germ_pair hL hK)

theorem germ_const (c : F) (z : ℝ × E) : Germ I (fun _ : ℝ × E => c) z :=
  ⟨univ,fun _ => c,isOpen_univ,mem_univ _,contDiffOn_const,.rfl⟩

theorem germ_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ × E → F} {z : ℝ × E}
    (hz : z ∈ side I E) (hf : ∀ i ∈ s, Germ I (f i) z) : Germ I (fun q => ∑ i ∈ s, f i q) z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (germ_const 0 z).congr (.of_forall fun _ => Finset.sum_empty.symm)
  | insert i s hi ih =>
    have h := germ_map (a := fun p : F × F => p.1 + p.2) (contDiff_fst.add contDiff_snd) hz
      (germ_pair (hf i (Finset.mem_insert_self i s))
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))
    exact h.congr (.of_forall fun q => by
      dsimp only
      rw [Finset.sum_insert hi])

end Germs

section Coefficients

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] (D : NormalSlab J E M)
    {χ : OpenPartialHomeomorph M E} (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) {z : ℝ × E}
    (hz : z ∈ region J χ)
include hχ hz

/-- The metric in a product chart extends smoothly through the caps. -/
theorem germ_metricIn : Germ J.carrier (D.metricIn χ) z := by
  have h₁ := D.smooth_n χ hχ z.1 hz.1 _ (χ.map_target hz.2)
  have h₂ := D.smooth_h χ hχ z.1 hz.1 _ (χ.map_target hz.2)
  rw [χ.right_inv hz.2] at h₁ h₂
  obtain ⟨U,n,hU,hzU,hn,he⟩ := h₁.open_extension
  obtain ⟨V,h,hV,hzV,hh,he'⟩ := h₂.open_extension
  exact germ_iff.mpr ⟨U ∩ V,fun w => productForm (n w) (h w),hU.inter hV,⟨hzU,hzV⟩,
    productForm_smooth (hn.mono inter_subset_left) (hh.mono inter_subset_right),fun w hw =>
      congrArg₂ productForm (he ⟨hw.1,hw.2.1⟩) (he' ⟨hw.1,hw.2.2⟩)⟩

/-- The inverse metric in a product chart extends smoothly through the caps. -/
theorem germ_inverse : Germ J.carrier (fun w => (D.metricIn χ w).inverse) z := by
  letI := FiniteDimensional.complete ℝ (ℝ × E)
  refine (germ_metricIn D hχ hz).postcomp ⟨hz.1,mem_univ _⟩
    (D := range fun e : (ℝ × E) ≃L[ℝ] (ℝ × E) →L[ℝ] ℝ => (e : (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ))
    (a := ContinuousLinearMap.inverse) ContinuousLinearEquiv.isOpen
    (D.metricIn_invertible ⟨hz.1,hz.2⟩ hχ) ?_
  rintro _ ⟨e,rfl⟩
  exact (contDiffAt_map_inverse e).contDiffWithinAt

omit hχ hz [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] in
/-- The Koszul combination is a smooth function of the derivative of the metric. -/
theorem koszul_smooth (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ContDiff ℝ ∞ fun d : Lin V (Form V) => Chart.koszul d := by
  let L' : Lin (Lin V (Lin V (Lin V ℝ))) (Lin V (Lin V (Lin V ℝ))) :=
    (ContinuousLinearMap.flipₗᵢ ℝ V V (Lin V ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  let L : Lin (Lin V (Lin V ℝ)) (Lin V (Lin V ℝ)) :=
    (ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  exact ((contDiff_id.add L'.contDiff).sub
    ((contDiff_const (c := L)).clm_comp L'.contDiff)).const_smul (1 / 2 : ℝ)

/-- The connection coefficients in a product chart extend smoothly through the caps. -/
theorem germ_ΓIn (X : ℝ × E) : Germ J.carrier (fun w => D.ΓIn χ w X) z := by
  have hs : z ∈ side J.carrier E := ⟨hz.1,mem_univ _⟩
  have h₁ := germ_map (koszul_smooth (ℝ × E)) hs
    (germ_deriv (side_unique J E) (germ_metricIn D hχ hz))
  exact germ_comp hs (germ_inverse D hχ hz) (germ_apply hs h₁ (germ_const X z))

end Coefficients

section Family

variable {J : Time.Domain} {E M F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] in
/-- A jointly smooth function is smooth through the caps at every fixed angle. -/
theorem param_angle {u : ℝ × M × Sphere → F} (hu : SmoothParam (E × ChartPlane) J.carrier u)
    (θ : Sphere) : SmoothParam E J.carrier fun p : ℝ × M => u (p.1,p.2,θ) := by
  intro χ hχ t ht x hx
  let ξ := chartAt ChartPlane θ
  have hθ : θ ∈ ξ.source := mem_chart_source _ θ
  have h := Optical.Slab.product_iff.mp hu χ hχ ξ (chart_mem_maximalAtlas θ) t ht x hx θ hθ
  have h' := Germ.precomp (I := J.carrier) (a := fun w : ℝ × E => (w.1,w.2,ξ θ)) (p := (t,χ x)) h
    isOpen_univ (mem_univ _) (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
    fun _ hq => ⟨hq.1,mem_univ _⟩
  refine h'.congr (.of_forall fun w => ?_)
  change u (w.1,χ.symm w.2,ξ.symm (ξ θ)) = u (w.1,χ.symm w.2,θ)
  rw [ξ.left_inv hθ]

variable (D : NormalSlab J E M)

/-- The wave operator in a chart through derivatives within the slab. -/
theorem box_side {v : ℝ × M → F} (hv : Regular E J 2 v) {χ : OpenPartialHomeomorph M E}
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) {z : ℝ × E} (hz : z ∈ region J χ) :
    box D v (z.1,χ.symm z.2) = ∑ a,
      (fderivWithin ℝ (fderivWithin ℝ (coord χ v) (side J.carrier E)) (side J.carrier E) z
          (timeFirst (finBasisOfFinrankEq ℝ E D.dimension) a) ((D.metricIn χ z).inverse
            ((timeFirst (finBasisOfFinrankEq ℝ E D.dimension)).coord a).toContinuousLinearMap) -
        fderivWithin ℝ (coord χ v) (side J.carrier E) z (D.ΓIn χ z
          (timeFirst (finBasisOfFinrankEq ℝ E D.dimension) a) ((D.metricIn χ z).inverse
            ((timeFirst (finBasisOfFinrankEq ℝ E
              D.dimension)).coord a).toContinuousLinearMap))) := by
  have hc : coords χ (z.1,χ.symm z.2) = z := Prod.ext rfl (χ.right_inv hz.2)
  have h₁ : first J χ v z = fderivWithin ℝ (coord χ v) (side J.carrier E) z :=
    fderivWithin_region hz
  have h₂ : second J χ v z =
      fderivWithin ℝ (fderivWithin ℝ (coord χ v) (side J.carrier E)) (side J.carrier E) z := by
    have h₃ : EqOn (first J χ v) (fderivWithin ℝ (coord χ v) (side J.carrier E)) (region J χ) :=
      fun w hw => fderivWithin_region hw
    rw [second,fderivWithin_congr h₃ (h₃ hz)]
    exact fderivWithin_region (F := ℝ × E →L[ℝ] F) hz
  rw [box_chart D hv (finBasisOfFinrankEq ℝ E D.dimension) hχ hz.1 (χ.map_target hz.2),hc,
    (ofNormal D).waveIn_eq _ hχ hz,metricTrace_eq ((ofNormal D).inChart_invertible hχ hz)
      ((ofNormal D).inChart_symm hχ hz)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Optical.SlabCalculus.SlabMetric.hessian_apply,ofNormal_connection D hχ hz,h₁,h₂]
  have hf : (ofNormal D).inChart χ z = D.metricIn χ z := formIn_normal D hχ hz
  rw [hf]

/-- The wave operator of a jointly smooth family is jointly smooth through the caps. -/
theorem box_param {u : ℝ × M × Sphere → F} (hu : SmoothParam (E × ChartPlane) J.carrier u) :
    SmoothParam (E × ChartPlane) J.carrier
      fun q : ℝ × M × Sphere => box D (fun p => u (p.1,p.2,q.2.2)) (q.1,q.2.1) := by
  refine Optical.Slab.product_iff.mpr fun χ hχ ξ hξ t ht x hx θ hθ => ?_
  let U : ℝ × E × ChartPlane → F := fun z => u (z.1,χ.symm z.2.1,ξ.symm z.2.2)
  have hU : Germ J.carrier U (t,χ x,ξ θ) :=
    Optical.Slab.product_iff.mp hu χ hχ ξ hξ t ht x hx θ hθ
  have h₁ := germ_slab_deriv (side_unique J E) hU
  have h₂ := germ_slab_deriv (side_unique J E) h₁
  have hz : ((t,χ x) : ℝ × E) ∈ region J χ := ⟨ht,χ.map_source hx⟩
  have hs : ((t,χ x,ξ θ) : ℝ × E × ChartPlane) ∈ side J.carrier (E × ChartPlane) :=
    ⟨ht,mem_univ _⟩
  let b := timeFirst (finBasisOfFinrankEq ℝ E D.dimension)
  have hr (a) : Germ J.carrier (fun q : ℝ × E × ChartPlane => (D.metricIn χ (q.1,q.2.1)).inverse
      (b.coord a).toContinuousLinearMap) (t,χ x,ξ θ) :=
    germ_apply hs (germ_base (z := (t,χ x,ξ θ)) (germ_inverse D hχ hz)) (germ_const _ _)
  have hΓ (a) : Germ J.carrier (fun q : ℝ × E × ChartPlane => D.ΓIn χ (q.1,q.2.1) (b a)
      ((D.metricIn χ (q.1,q.2.1)).inverse (b.coord a).toContinuousLinearMap)) (t,χ x,ξ θ) :=
    germ_apply hs (germ_base (z := (t,χ x,ξ θ)) (germ_ΓIn D hχ hz (b a))) (hr a)
  have h := germ_sum hs fun a (_ : a ∈ Finset.univ) =>
    germ_sub hs (germ_apply hs (germ_apply hs h₂ (germ_const (b a) _)) (hr a))
      (germ_apply hs h₁ (hΓ a))
  refine h.congr ?_
  have hn : {q : ℝ × E × ChartPlane | q.2.1 ∈ χ.target} ∈ 𝓝 ((t,χ x,ξ θ) : ℝ × E × ChartPlane) :=
    (χ.open_target.preimage (continuous_fst.comp continuous_snd)).mem_nhds (χ.map_source hx)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hn] with q hq hq'
  exact (box_side D (.of_smooth (param_angle hu (ξ.symm q.2.2)) 2) hχ
    (z := (q.1,q.2.1)) ⟨hq.1,hq'⟩).symm

end Family
end Curvature.Aggregation.AssembledError
