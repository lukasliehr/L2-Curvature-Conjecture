import Curvature.Geometry.Time.Coordinate
import Curvature.Measure.Substitution
import Curvature.Geometry.Atlas

/-!
# Product coordinates at a regular point

In `st:fm021-2:level-coordinate` the replacement map is triangular in
a chosen linear splitting. Restrict its image to an open interval
times an open spatial set. The spatial space may have dimension zero.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel.LevelCoordinate

local notation "R" => 𝓘(ℝ,ℝ)

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ V H}

structure Chart (I : ModelWithCorners ℝ V H) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p : M) (U : Set M) (f : M → ℝ) where
  e : OpenPartialHomeomorph M (ℝ × E)
  a : ℝ
  b : ℝ
  Y : Set E
  openY : IsOpen Y
  mem : p ∈ e.source
  sub : e.source ⊆ U
  target : e.target = Ioo a b ×ˢ Y
  smooth : ContMDiffOn I 𝓘(ℝ,ℝ × E) ∞ e e.source
  inverse : ContMDiffOn 𝓘(ℝ,ℝ × E) I ∞ e.symm e.target
  first : ∀ q ∈ e.source, (e q).1 = f q

namespace Chart

variable {p : M} {U : Set M} {f : M → ℝ} (C : Chart I E p U f)
    {t : ℝ} {y : E}

def param (t : ℝ) (y : E) := C.e.symm (t,y)

theorem mem_target (ht : t ∈ Ioo C.a C.b) (hy : y ∈ C.Y) : (t,y) ∈ C.e.target :=
  C.target.ge ⟨ht,hy⟩

theorem time_mem : f p ∈ Ioo C.a C.b := by
  rw [← C.first _ C.mem]
  exact (C.target.le (C.e.map_source C.mem)).1

theorem level (ht : t ∈ Ioo C.a C.b) (hy : y ∈ C.Y) : f (C.param t y) = t := by
  have h := C.mem_target ht hy
  rw [param,← C.first _ (C.e.map_target h),C.e.right_inv h]

theorem image_level (ht : t ∈ Ioo C.a C.b) :
    C.param t '' C.Y = {q ∈ C.e.source | f q = t} := by
  ext q
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨C.e.map_target (C.mem_target ht hy),C.level ht hy⟩
  · rintro ⟨hq,hf⟩
    refine ⟨(C.e q).2,(C.target.le (C.e.map_source hq)).2,?_⟩
    rw [param,← hf,← C.first q hq,Prod.mk.eta,C.e.left_inv hq]

theorem param_smooth (ht : t ∈ Ioo C.a C.b) :
    ContMDiffOn 𝓘(ℝ,E) I ∞ (C.param t) C.Y :=
  C.inverse.comp (contMDiffOn_iff_contDiffOn.mpr
    (contDiffOn_const.prodMk contDiffOn_id)) (fun _ hy => C.mem_target ht hy)

theorem embedding (ht : t ∈ Ioo C.a C.b) : Topology.IsEmbedding (C.Y.restrict (C.param t)) := by
  let m : C.Y → C.e.target := fun y => ⟨(t,y.val),C.mem_target ht y.property⟩
  have hc : Continuous m :=
    continuous_induced_rng.mpr (continuous_const.prodMk continuous_subtype_val)
  have he : Topology.IsEmbedding m :=
    Topology.IsEmbedding.of_comp hc
      (continuous_subtype_val.snd : Continuous (fun z : C.e.target => z.val.2))
      Topology.IsEmbedding.subtypeVal
  exact Topology.IsEmbedding.subtypeVal.comp (C.e.symm.toHomeomorphSourceTarget.isEmbedding.comp he)

theorem param_injective (ht : t ∈ Ioo C.a C.b) (hy : y ∈ C.Y) :
    Function.Injective (mfderiv 𝓘(ℝ,E) I (C.param t) y) := by
  let F : M → E := fun q => (C.e q).2
  have he : F ∘ C.param t =ᶠ[𝓝 y] id := by
    filter_upwards [C.openY.mem_nhds hy] with z hz
    exact congrArg Prod.snd (C.e.right_inv (C.mem_target ht hz))
  have hd : MDifferentiableAt I 𝓘(ℝ,E) F (C.param t y) :=
    ((ContinuousLinearMap.snd ℝ ℝ E).differentiableAt.mdifferentiableAt).comp _
      ((C.smooth.contMDiffAt (C.e.open_source.mem_nhds
        (C.e.map_target (C.mem_target ht hy)))).mdifferentiableAt (by simp))
  have hh := he.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,E))
  rw [mfderiv_comp _ hd (((C.param_smooth ht).contMDiffAt (C.openY.mem_nhds hy)).mdifferentiableAt
    (by simp)),mfderiv_id] at hh
  exact (ContinuousLinearMap.leftInverse_of_comp hh).injective

end Chart

variable [FiniteDimensional ℝ E] {p : V} {U : Set V} {f : V → ℝ}

theorem split (L : (ℝ × E) ≃L[ℝ] V) (ho : IsOpen U) (hp : p ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hn : fderiv ℝ f p (L (1,0)) ≠ 0) :
    ∃ C : Chart 𝓘(ℝ,V) E p U f, ∀ z ∈ C.e.source, (C.e z).2 = (L.symm z).2 := by
  let q := L.symm p
  let F := f ∘ L
  have hq : q ∈ L ⁻¹' U := by simpa [q] using hp
  have hF : ContDiffOn ℝ ∞ F (L ⁻¹' U) :=
    hf.comp L.contDiff.contDiffOn (mapsTo_preimage _ _)
  have h₀ : fderiv ℝ F q (1,0) ≠ 0 := by
    have hh := (hf.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)
    have he : L q = p := L.apply_symm_apply _
    unfold F
    rw [fderiv_comp _ (he.symm ▸ hh) L.differentiableAt,
      L.hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply,he]
    exact hn
  obtain ⟨e,_,he,hp',hs,hd,hi,_⟩ := Time.time_coordinate (ho.preimage L.continuous) hq hF h₀
  obtain ⟨A,Y,hA,ht,hY,hy,hsub⟩ := mem_nhds_prod_iff'.mp (e.open_target.mem_nhds (e.map_source hp'))
  obtain ⟨a,b,hm,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hA.mem_nhds ht)
  let W := Ioo a b ×ˢ Y
  have hw : IsOpen W := isOpen_Ioo.prod hY
  have hw' : W ⊆ e.target := (prod_mono hu Subset.rfl).trans hsub
  let c := L.symm.toHomeomorph.toOpenPartialHomeomorph.trans e
  let z := (c.symm.restrOpen W hw).symm
  have hzt : z.target = W := inter_eq_right.mpr fun _ hy => ⟨hw' hy,trivial⟩
  have hzs : MapsTo L.symm z.source e.source := fun _ hz => hz.1.2
  refine ⟨⟨z,a,b,Y,hY,⟨⟨trivial,hp'⟩,hm,hy⟩,?_,hzt,?_,?_,?_⟩,?_⟩
  · intro x hx
    have hh : L (L.symm x) ∈ U := hs (hzs hx)
    rwa [L.apply_symm_apply] at hh
  · exact contMDiffOn_iff_contDiffOn.mpr (hd.comp L.symm.contDiff.contDiffOn hzs)
  · exact contMDiffOn_iff_contDiffOn.mpr
      (L.contDiff.comp_contDiffOn (hi.mono fun _ hy => hy.1.1))
  · intro x _
    change (e (L.symm x)).1 = _
    rw [he]
    exact congrArg f (L.apply_symm_apply _)
  · intro x _
    change (e (L.symm x)).2 = _
    rw [he]

omit [FiniteDimensional ℝ E] in
/-- Every level of the local scalar coordinate is null in the ambient
Haar measure. Translate to the zero slice and pull it back using the
smooth inverse on its actual domain. -/
theorem level_null [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (L : (ℝ × E) ≃L[ℝ] V)
    (C : Chart 𝓘(ℝ,V) E p U f) (t : ℝ) :
    μ {q ∈ C.e.source | f q = t} = 0 := by
  let A := (ContinuousLinearMap.fst ℝ ℝ E).comp L.symm.toContinuousLinearMap
  have hk : LinearMap.ker A.toLinearMap ≠ ⊤ := by
    intro h
    have he : L (1,0) ∈ LinearMap.ker A.toLinearMap := by rw [h]; exact Submodule.mem_top
    have hz : A (L (1,0)) = 0 := he
    simp [A] at hz
  let S := (LinearMap.ker A.toLinearMap : Set V)
  have hs : μ S = 0 := Measure.addHaar_submodule μ _ hk
  let T := fun x => L.symm x + (t,0)
  let W := S ∩ T ⁻¹' C.e.target
  have hd : DifferentiableOn ℝ (C.e.symm ∘ T) W :=
    ((contMDiffOn_iff_contDiffOn.mp C.inverse).differentiableOn (by simp)).comp
      (L.symm.differentiable.add_const _).differentiableOn inter_subset_right
  apply measure_mono_null _
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ hd
      (measure_mono_null inter_subset_left hs))
  rintro x ⟨hx,hf⟩
  let z := L (C.e x - (t,0))
  have he : T z = C.e x := by simp [T,z]
  refine ⟨z,⟨?_,by rw [mem_preimage,he]; exact C.e.map_source hx⟩,?_⟩
  · change A z = 0
    simp [A,z,C.first _ hx,hf]
  · rw [Function.comp_apply,he,C.e.left_inv hx]

end Curvature.Bel.LevelCoordinate
