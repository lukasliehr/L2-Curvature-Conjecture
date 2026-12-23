import Curvature.Fourier.ProductL2
import Curvature.ProductSlab.Completed.ForcingCurves
import Curvature.ProductSlab.Impulse.CutPath
import Curvature.ProductSlab.Impulse.Slab

/-!
# Restriction of graph paths and sources to a cylinder

The bounded maps of `st:fd161-1:cylinder`. A graph path is mapped to one of the fields `v`, `w`,
`∂_iv`, `∂_i∂_kv` on each slice, viewed as an element of `L²(I;L²(Q))` and realized on `D = I × Q`
by the product isometry. The change to `dℳ` costs the root of the maximum of the density.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Matrix.Norms.L2Operator

noncomputable section

namespace Curvature.ProductSlab.Impulse

open Angular (Space)
open Fourier
open Restart.Completed (HomOne Graph entry entry_ae gradientL gradientL_apply)

section Change

variable {Y F : Type*} [MeasurableSpace Y] {μ μ' : Measure Y} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {C : ℝ}

omit [NormedSpace ℂ F] in
theorem change_mem (h : μ' ≤ ENNReal.ofReal C • μ) (f : Lp F 2 μ) : MemLp f 2 μ' :=
  (Lp.memLp f).of_measure_le_smul ENNReal.ofReal_ne_top h

omit [NormedSpace ℂ F] in
theorem change_bound (h : μ' ≤ ENNReal.ofReal C • μ) (hC : 0 ≤ C) (f : Lp F 2 μ) :
    ‖(change_mem h f).toLp f‖ ≤ √C * ‖f‖ := by
  have hr : √C = ((ENNReal.ofReal C) ^ (1/2:ℝ)).toReal := by
    rw [← ENNReal.toReal_rpow,ENNReal.toReal_ofReal hC,Real.sqrt_eq_rpow]
  rw [Lp.norm_toLp,Lp.norm_def,hr,← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
    ENNReal.ofReal_ne_top) (Lp.eLpNorm_ne_top f)) ?_
  simpa using eLpNorm_le_of_measure_le_smul (p := 2) h (f := f)

/-- The inclusion of `L²(μ)` in `L²(μ')` for measures with `μ' ≤ Cμ`. -/
def changeL (h : μ' ≤ ENNReal.ofReal C • μ) (hC : 0 ≤ C) : Lp F 2 μ →L[ℂ] Lp F 2 μ' :=
  LinearMap.mkContinuous
    { toFun := fun f => (change_mem h f).toLp f
      map_add' := fun f g => Lp.ext (by
        filter_upwards [(change_mem h (f + g)).coeFn_toLp,(change_mem h f).coeFn_toLp,
          (change_mem h g).coeFn_toLp,Lp.coeFn_add ((change_mem h f).toLp f)
            ((change_mem h g).toLp g),(Measure.absolutelyContinuous_of_le_smul h).ae_le
              (Lp.coeFn_add f g)] with x h₁ h₂ h₃ h₄ h₅
        rw [h₁,h₄,h₅,Pi.add_apply,Pi.add_apply,h₂,h₃])
      map_smul' := fun c f => Lp.ext (by
        filter_upwards [(change_mem h (c • f)).coeFn_toLp,(change_mem h f).coeFn_toLp,
          Lp.coeFn_smul c ((change_mem h f).toLp f),
          (Measure.absolutelyContinuous_of_le_smul h).ae_le (Lp.coeFn_smul c f)]
          with x h₁ h₂ h₃ h₄
        rw [RingHom.id_apply,h₁,h₃,h₄,Pi.smul_apply,Pi.smul_apply,h₂]) }
    (√C) (change_bound h hC)

theorem changeL_ae (h : μ' ≤ ENNReal.ofReal C • μ) (hC : 0 ≤ C) (f : Lp F 2 μ) :
    changeL h hC f =ᵐ[μ'] f := (change_mem h f).coeFn_toLp

theorem changeL_norm (h : μ' ≤ ENNReal.ofReal C • μ) (hC : 0 ≤ C) :
    ‖(changeL h hC : Lp F 2 μ →L[ℂ] Lp F 2 μ')‖ ≤ √C :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- The inverse of the product isometry has the given sections. -/
theorem product_slices {X : Type*} [MeasurableSpace X] {κ : Measure X} {ν : Measure Y}
    [SFinite ν] [SeparableSpace (Lp ℝ 2 ν)] [SeparableSpace F] [CompleteSpace F]
    (g : Lp (Lp F 2 ν) 2 κ) :
    ∀ᵐ x ∂κ, (fun y => (ProductL2.equiv ℂ κ ν).symm g (x,y)) =ᵐ[ν] g x := by
  have h := ProductL2.represents ((ProductL2.equiv ℂ κ ν).symm g)
  have he : ProductL2.toSlices ((ProductL2.equiv ℂ κ ν).symm g) = g :=
    (ProductL2.equiv ℂ κ ν).apply_symm_apply g
  rwa [he] at h

end Change

section Cube

/-- The cube `Q = [-L,L]³`. -/
def cube (L : ℝ) : Set Space := {x | ∀ i, |x i| ≤ L}

theorem cube_compact (L : ℝ) : IsCompact (cube L) := by
  have h : cube L = (EuclideanSpace.equiv (Fin 3) ℝ).symm '' Set.pi univ fun _ => Icc (-L) L := by
    ext x
    refine ⟨fun hx => ⟨EuclideanSpace.equiv (Fin 3) ℝ x,fun i _ => abs_le.mp (hx i),
      ContinuousLinearEquiv.symm_apply_apply _ x⟩,?_⟩
    rintro ⟨y,hy,rfl⟩ i
    exact abs_le.mpr (hy i trivial)
  rw [h]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image (ContinuousLinearEquiv.continuous _)

theorem cube_measurable (L : ℝ) : MeasurableSet (cube L) := (cube_compact L).measurableSet

instance cubeFinite (L : ℝ) : IsFiniteMeasure ((volume : Measure Space).restrict (cube L)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (cube_compact L).measure_lt_top⟩

instance cubeSeparable (L : ℝ) :
    SeparableSpace (Lp ℝ 2 ((volume : Measure Space).restrict (cube L))) :=
  (separable_square_classes _ ℝ).1

/-- The cylinder `D = I × Q`. -/
def cylinder (S L : ℝ) : Set (ℝ × Space) := Icc 0 S ×ˢ cube L

theorem cylinder_compact (S L : ℝ) : IsCompact (cylinder S L) :=
  isCompact_Icc.prod (cube_compact L)

theorem cylinder_measurable (S L : ℝ) : MeasurableSet (cylinder S L) :=
  (cylinder_compact S L).measurableSet

theorem cylinder_measure (S L : ℝ) : (volume : Measure (ℝ × Space)).restrict (cylinder S L) =
    (stripTime 0 S).prod (volume.restrict (cube L)) := strip_measure _

end Cube

section Fields

variable {η : Ioc (0:ℝ) 1}

/-- Labels of the fields `v`, `w`, `∂_iv` and `∂_i∂_kv` of a graph path. -/
inductive PathField
  | position
  | velocity
  | first (i : Fin 3)
  | second (i k : Fin 3)
  deriving DecidableEq, Fintype

/-- The fields of an element of the graph space. -/
def PathField.value : PathField → Graph η → Space → ℂ
  | .position, u => (Graph.position u).value
  | .velocity, u => (Graph.velocity u).value
  | .first i, u => fun x => (Graph.position u).gradient x i
  | .second i k, u => fun x => Graph.hessian u x i k

/-- The bounds of the fields on the cube. -/
def PathField.bound (η L : ℝ) : PathField → ℝ
  | .position => 4 * (volume (cube L)).toReal ^ (1/3:ℝ) * η⁻¹
  | .velocity => 4 * (volume (cube L)).toReal ^ (1/3:ℝ)
  | .first _ => η⁻¹
  | .second _ _ => 1

/-- The common bound of the fields. -/
def pathBound (η L : ℝ) : ℝ := max (max (4 * (volume (cube L)).toReal ^ (1/3:ℝ) * η⁻¹)
  (4 * (volume (cube L)).toReal ^ (1/3:ℝ))) (max η⁻¹ 1)

theorem PathField.bound_le (η L : ℝ) (F : PathField) : F.bound η L ≤ pathBound η L := by
  cases F
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- The bounded maps of the graph space into `L²(Q)` that give the fields. -/
def sliceField (L : ℝ) : PathField → Graph η →L[ℂ] Lp ℂ 2 (volume.restrict (cube L))
  | .position => (homLocal (cube L)).comp Graph.position
  | .velocity => (homLocal (cube L)).comp Graph.velocity
  | .first i => (squareLocal (cube L)).comp ((entry ℂ i).comp
      (gradientL.toContinuousLinearMap.comp Graph.position))
  | .second i k => (squareLocal (cube L)).comp ((entry ℂ k).comp ((entry _ i).comp Graph.hessian))

theorem sliceField_ae (L : ℝ) (F : PathField) (u : Graph η) :
    sliceField L F u =ᵐ[volume.restrict (cube L)] F.value u := by
  cases F with
  | position => exact homLocal_ae _
  | velocity => exact homLocal_ae _
  | first i =>
    refine (squareLocal_ae _).trans (ae_restrict_of_ae ?_)
    filter_upwards [entry_ae i (gradientL (Graph.position u))] with x hx
    exact hx
  | second i k =>
    refine (squareLocal_ae _).trans (ae_restrict_of_ae ?_)
    filter_upwards [entry_ae i (Graph.hessian u),entry_ae k (entry _ i (Graph.hessian u))]
      with x h₁ h₂
    exact h₂.trans (congrArg (fun g => g k) h₁)

theorem entry_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (i : Fin 3) :
    ‖entry F i‖ ≤ 1 := by
  refine (ContinuousLinearMap.norm_compLpL_le _).trans
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_)
  rw [one_mul]
  exact PiLp.norm_apply_le x i

theorem homLocal_cube (L : ℝ) : ‖homLocal (cube L)‖ ≤ 4 * (volume (cube L)).toReal ^ (1/3:ℝ) := by
  refine homLocal_norm.trans ?_
  rw [mul_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_left (div_le_self (by norm_num) (Real.one_le_sqrt.mpr (by norm_num)))
    (by positivity)

theorem graph_bounds (u : Graph η) : ‖Graph.position u‖ ≤ (η:ℝ)⁻¹ * ‖u‖ ∧
    ‖Graph.velocity u‖ ≤ ‖u‖ ∧ ‖Graph.hessian u‖ ≤ ‖u‖ := by
  have h := Graph.norm_eq u
  have h₁ : ‖(Graph.position u).gradient‖ = ‖Graph.position u‖ := rfl
  have h₂ : ‖(Graph.velocity u).gradient‖ = ‖Graph.velocity u‖ := rfl
  rw [h₁,h₂] at h
  have h₃ := norm_nonneg (Graph.hessian u)
  have h₄ := norm_nonneg (Graph.velocity u)
  have h₅ := mul_nonneg η.2.1.le (norm_nonneg (Graph.position u))
  refine ⟨?_,by linarith,by linarith⟩
  rw [inv_mul_eq_div,le_div_iff₀ η.2.1]
  linarith [mul_comm ‖Graph.position u‖ (η:ℝ)]

/-- The Hölder and graph norm bounds of the four kinds of fields. -/
theorem sliceField_norm (L : ℝ) (F : PathField) :
    ‖(sliceField L F : Graph η →L[ℂ] _)‖ ≤ F.bound η L := by
  have hη : 0 ≤ (η:ℝ)⁻¹ := inv_nonneg.mpr η.2.1.le
  have hs (u : Restart.Completed.Square ℂ) : ‖squareLocal (cube L) u‖ ≤ ‖u‖ :=
    (ContinuousLinearMap.le_of_opNorm_le _ squareLocal_norm u).trans_eq (one_mul _)
  have he {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (i : Fin 3)
      (u : Restart.Completed.Square (_root_.Curvature.Sobolev.Gradient 3 F)) :
      ‖entry F i u‖ ≤ ‖u‖ :=
    (ContinuousLinearMap.le_of_opNorm_le _ (entry_norm_le i) u).trans_eq (one_mul _)
  cases F with
  | position =>
    refine ContinuousLinearMap.opNorm_le_bound _ (by unfold PathField.bound; positivity) fun u => ?_
    refine (ContinuousLinearMap.le_of_opNorm_le _ (homLocal_cube L) _).trans ?_
    refine (mul_le_mul_of_nonneg_left (graph_bounds u).1 (by positivity)).trans_eq ?_
    rw [PathField.bound]
    ring
  | velocity =>
    refine ContinuousLinearMap.opNorm_le_bound _ (by unfold PathField.bound; positivity) fun u => ?_
    refine (ContinuousLinearMap.le_of_opNorm_le _ (homLocal_cube L) _).trans ?_
    exact mul_le_mul_of_nonneg_left (graph_bounds u).2.1 (by positivity)
  | first i =>
    refine ContinuousLinearMap.opNorm_le_bound _ hη fun u => ?_
    exact (hs _).trans ((he i _).trans ((gradientL.norm_map _).le.trans (graph_bounds u).1))
  | second i k =>
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
    exact (hs _).trans ((he k _).trans ((he i _).trans
      ((graph_bounds u).2.2.trans_eq (one_mul _).symm)))

end Fields

namespace Slab

variable {S Λ : ℝ} (G : Slab S Λ) (L : ℝ)

/-- The maximum `ρ_D` of the density `ρ = n√det g` on the cylinder. -/
def densityMax : ℝ := sSup (G.ρ '' cylinder S L)

theorem density_continuous : ContinuousOn G.ρ (cylinder S L) :=
  G.smooth_ρ.continuousOn.mono (prod_mono Subset.rfl (subset_univ _))

theorem density_le {p : ℝ × Space} (hp : p ∈ cylinder S L) : G.ρ p ≤ G.densityMax L :=
  le_csSup ((cylinder_compact S L).bddAbove_image (G.density_continuous L)) (mem_image_of_mem _ hp)

/-- The density attains its maximum. -/
theorem density_attained (hL : 0 ≤ L) : ∃ p ∈ cylinder S L, G.ρ p = G.densityMax L :=
  have hz : ((0:ℝ),(0 : Space)) ∈ cylinder S L :=
    ⟨⟨le_rfl,G.lt.le⟩,fun i => by simpa using hL⟩
  let ⟨p,hp,h⟩ := (cylinder_compact S L).exists_sSup_image_eq ⟨_,hz⟩ (G.density_continuous L)
  ⟨p,hp,h.symm⟩

theorem densityMax_nonneg : 0 ≤ G.densityMax L :=
  Real.sSup_nonneg fun _ ⟨p,hp,h⟩ => h ▸ (G.ρ_pos (p := p) ⟨hp.1,trivial⟩).le

theorem volumeOn_le : G.volumeOn (cylinder S L) ≤
    ENNReal.ofReal (G.densityMax L) • (stripTime 0 S).prod (volume.restrict (cube L)) := by
  rw [← cylinder_measure,← withDensity_const]
  exact withDensity_mono (ae_restrict_of_forall_mem (cylinder_measurable S L) fun p hp =>
    ENNReal.ofReal_le_ofReal (G.density_le L hp))

/-- The volume `dℳ` and the product measure have the same null sets in the cylinder. -/
theorem volumeOn_ac : (stripTime 0 S).prod (volume.restrict (cube L)) ≪
    G.volumeOn (cylinder S L) := by
  rw [← cylinder_measure]
  refine withDensity_absolutelyContinuous' ?_ ?_
  · exact ((G.density_continuous L).aemeasurable (cylinder_measurable S L)).ennreal_ofReal
  · exact ae_restrict_of_forall_mem (cylinder_measurable S L) fun p hp =>
      (ENNReal.ofReal_pos.mpr (G.ρ_pos (p := p) ⟨hp.1,trivial⟩)).ne'

theorem volumeOn_ac' : G.volumeOn (cylinder S L) ≪
    (stripTime 0 S).prod (volume.restrict (cube L)) :=
  Measure.absolutelyContinuous_of_le_smul (G.volumeOn_le L)

/-- The realization in `L²(D,dℳ)` of the paths in `L²(I;L²(Q))`. -/
def realize : Lp (Lp ℂ 2 (volume.restrict (cube L))) 2 (stripTime 0 S) →L[ℂ]
    Lp ℂ 2 (G.volumeOn (cylinder S L)) :=
  (changeL (G.volumeOn_le L) (G.densityMax_nonneg L)).comp (ProductL2.equiv ℂ (stripTime 0 S)
    (volume.restrict (cube L))).symm.toLinearIsometry.toContinuousLinearMap

theorem realize_ae (g : Lp (Lp ℂ 2 (volume.restrict (cube L))) 2 (stripTime 0 S)) :
    G.realize L g =ᵐ[G.volumeOn (cylinder S L)]
      (ProductL2.equiv ℂ (stripTime 0 S) (volume.restrict (cube L))).symm g :=
  changeL_ae (G.volumeOn_le L) (G.densityMax_nonneg L) _

theorem realize_norm : ‖G.realize L‖ ≤ √(G.densityMax L) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun g => ?_
  refine (ContinuousLinearMap.le_of_opNorm_le _
    (changeL_norm (G.volumeOn_le L) (G.densityMax_nonneg L)) _).trans_eq ?_
  exact congrArg _ (LinearIsometry.norm_map _ g)

/-- Classes on the cylinder with the same time slices agree. -/
theorem ext_slices {u v : ℝ × Space → ℂ} (hu : AEStronglyMeasurable u (G.volumeOn (cylinder S L)))
    (hv : AEStronglyMeasurable v (G.volumeOn (cylinder S L)))
    (h : ∀ᵐ t ∂stripTime 0 S, (fun x => u (t,x)) =ᵐ[volume.restrict (cube L)] fun x => v (t,x)) :
    u =ᵐ[G.volumeOn (cylinder S L)] v := by
  have hu' := hu.mono_ac (G.volumeOn_ac L)
  have hv' := hv.mono_ac (G.volumeOn_ac L)
  have hp : hu'.mk u =ᵐ[(stripTime 0 S).prod (volume.restrict (cube L))] hv'.mk v := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hu'.stronglyMeasurable_mk.measurable
      hv'.stronglyMeasurable_mk.measurable)).mpr ?_
    filter_upwards [h,Measure.ae_ae_of_ae_prod hu'.ae_eq_mk,Measure.ae_ae_of_ae_prod hv'.ae_eq_mk]
      with t h₁ h₂ h₃
    filter_upwards [h₁,h₂,h₃] with x k₁ k₂ k₃
    exact k₂.symm.trans (k₁.trans k₃)
  exact (G.volumeOn_ac' L).ae_eq (hu'.ae_eq_mk.trans (hp.trans hv'.ae_eq_mk.symm))

theorem slices_of_ae {p : ℝ × Space → Prop} (h : ∀ᵐ z ∂G.volumeOn (cylinder S L), p z) :
    ∀ᵐ t ∂stripTime 0 S, ∀ᵐ x ∂volume.restrict (cube L), p (t,x) :=
  Measure.ae_ae_of_ae_prod ((G.volumeOn_ac L).ae_le h)

/-- The realization has the given time slices. -/
theorem realize_slices (g : Lp (Lp ℂ 2 (volume.restrict (cube L))) 2 (stripTime 0 S)) :
    ∀ᵐ t ∂stripTime 0 S, (fun x => G.realize L g (t,x)) =ᵐ[volume.restrict (cube L)] g t := by
  filter_upwards [G.slices_of_ae L (G.realize_ae L g),product_slices g] with t h₁ h₂
  exact EventuallyEq.trans h₁ h₂

/-- The realization commutes with the birth cuts. -/
theorem realize_masked (s : ℝ)
    (g : Lp (Lp ℂ 2 (volume.restrict (cube L))) 2 (stripTime 0 S)) :
    G.realize L (masked ℂ id s g) = masked ℂ Prod.fst s (G.realize L g) := by
  have h₁ := G.realize_slices L (masked ℂ id s g)
  have h₂ := G.realize_slices L g
  have h₃ := masked_ae (𝕜 := ℂ) measurable_id s g
  have h₄ := G.slices_of_ae L (masked_ae (𝕜 := ℂ) measurable_fst s (G.realize L g))
  refine Lp.ext (G.ext_slices L (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_)
  filter_upwards [h₁,h₂,h₃,h₄] with t k₁ k₂ k₃ k₄
  have k₅ : (g t : Space → ℂ) =ᵐ[volume.restrict (cube L)] fun x => G.realize L g (t,x) := k₂.symm
  have k₆ : (masked ℂ id s g t : Space → ℂ) =ᵐ[volume.restrict (cube L)]
      fun x => mask ℂ s t • g t x := by
    rw [k₃]
    exact Lp.coeFn_smul _ _
  filter_upwards [k₁,k₄,k₅,k₆] with x m₁ m₂ m₃ m₄
  exact m₁.trans (m₄.trans ((congrArg (fun c : ℂ => mask ℂ s t • c) m₃).trans m₂.symm))

variable {η : Ioc (0:ℝ) 1}

/-- Restriction of a field of a graph path to the cylinder. -/
def restriction (F : PathField) : C(Icc 0 S, Graph η) →L[ℂ] Lp ℂ 2 (G.volumeOn (cylinder S L)) :=
  (G.realize L).comp (traceL G.lt (sliceField L F))

/-- The restriction has the fields of the path as its time slices. -/
theorem restriction_slices (F : PathField) (z : C(Icc 0 S, Graph η)) :
    ∀ᵐ t ∂stripTime 0 S, (fun x => G.restriction L F z (t,x)) =ᵐ[volume.restrict (cube L)]
      F.value (z (clamp G.lt t)) := by
  filter_upwards [G.realize_slices L (traceL G.lt (sliceField L F) z),
    traceL_ae G.lt (sliceField L F) z] with t h₁ h₂
  refine EventuallyEq.trans h₁ ?_
  rw [h₂]
  exact sliceField_ae L F _

theorem restriction_norm (F : PathField) :
    ‖(G.restriction L F : C(Icc 0 S, Graph η) →L[ℂ] _)‖ ≤
      √(S * G.densityMax L) * pathBound η L := by
  have h₁ := G.realize_norm L
  have h₂ := traceL_norm G.lt (sliceField L F : Graph η →L[ℂ] _)
  have h₃ := mul_le_mul_of_nonneg_left
    ((sliceField_norm (η := η) L F).trans (F.bound_le η L)) (Real.sqrt_nonneg S)
  rw [Real.sqrt_mul G.lt.le,mul_comm (√S),mul_assoc]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul h₁ (h₂.trans h₃) (norm_nonneg _) (Real.sqrt_nonneg _))

/-- Restriction of a forcing class to the cylinder. -/
def sourceRestriction : HomForcing 0 S →L[ℂ] Lp ℂ 2 (G.volumeOn (cylinder S L)) :=
  (G.realize L).comp ((homLocal (cube L)).compLpL 2 (stripTime 0 S))

theorem sourceRestriction_slices (F : HomForcing 0 S) : ∀ᵐ t ∂stripTime 0 S,
    (fun x => G.sourceRestriction L F (t,x)) =ᵐ[volume.restrict (cube L)] (F t).value := by
  filter_upwards [G.realize_slices L ((homLocal (cube L)).compLpL 2 (stripTime 0 S) F),
    ContinuousLinearMap.coeFn_compLpL (homLocal (cube L)) F] with t h₁ h₂
  refine EventuallyEq.trans h₁ ?_
  rw [h₂]
  exact homLocal_ae _

theorem sourceRestriction_norm : ‖G.sourceRestriction L‖ ≤
    4 * (volume (cube L)).toReal ^ (1/3:ℝ) * √(G.densityMax L) := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [mul_comm (4 * _)]
  exact mul_le_mul (G.realize_norm L) ((ContinuousLinearMap.norm_compLpL_le _).trans
    (homLocal_cube L)) (norm_nonneg _) (Real.sqrt_nonneg _)

end Slab

end Curvature.ProductSlab.Impulse
