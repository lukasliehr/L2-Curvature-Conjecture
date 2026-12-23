import Curvature.ProductSlab.Impulse.Operators
import Curvature.ProductSlab.Impulse.Restriction

/-!
# Cylinder restrictions of graph paths

`st:fd161-1:cylinder`. The restricted fields have the slice fields as sections, so Fubini turns the
weak identities of the slices into weak bulk derivatives. The projected trace identity of the cut
path passes through the realization, bounded coefficients and finite sums.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Distributions Matrix.Norms.L2Operator

noncomputable section

namespace Curvature.ProductSlab.Impulse

open Angular (Space)
open _root_.Curvature.Sobolev (HasWeakDeriv testD axis)
open Restart.Completed (HomOne Graph)

section Weak

variable {S L : ℝ}

/-- The interior of the cylinder. -/
def openCylinder (S L : ℝ) : Opens (ℝ × Space) where
  carrier := Ioo 0 S ×ˢ {x : Space | ∀ i, |x i| < L}
  is_open' := isOpen_Ioo.prod (by
    rw [setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const)

theorem openCylinder_subset : (openCylinder S L : Set (ℝ × Space)) ⊆ cylinder S L :=
  prod_mono Ioo_subset_Icc_self fun _ hx i => (hx i).le

instance cylinderFinite : IsFiniteMeasure
    ((volume : Measure (ℝ × Space)).restrict (cylinder S L)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (cylinder_compact S L).measure_lt_top⟩

theorem test_zero (φ : 𝓓(openCylinder S L, ℝ)) {z : ℝ × Space} (hz : z ∉ cylinder S L) : φ z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hz (openCylinder_subset (φ.tsupport_subset h))

theorem test_integrable (φ : 𝓓(openCylinder S L, ℝ)) {y : ℝ × Space → ℂ}
    (hy : MemLp y 2 (volume.restrict (cylinder S L))) :
    Integrable (fun z => φ z • y z) (volume.restrict (cylinder S L)) :=
  let ⟨C,hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  (hy.integrable one_le_two).bdd_smul C φ.continuous.aestronglyMeasurable (.of_forall hC)

/-- Fubini for a square integrable function with given time slices. -/
theorem cylinder_fubini (φ : 𝓓(openCylinder S L, ℝ)) {y : ℝ × Space → ℂ} {k : ℝ → Space → ℂ}
    (hy : MemLp y 2 (volume.restrict (cylinder S L)))
    (hk : ∀ᵐ t ∂stripTime 0 S, (fun x => y (t,x)) =ᵐ[volume.restrict (cube L)] k t) :
    ∫ z, φ z • y z = ∫ t, (∫ x, φ (t,x) • k t x) ∂stripTime 0 S := by
  have hi := test_integrable φ hy
  have hz : ∀ z, z ∉ cylinder S L → φ z • y z = 0 := fun z hz => by
    rw [test_zero φ hz,zero_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  rw [cylinder_measure] at hi ⊢
  rw [integral_prod _ hi]
  refine integral_congr_ae ?_
  filter_upwards [hk,ae_restrict_mem measurableSet_Icc] with t ht htI
  have hx : ∀ x, x ∉ cube L → φ (t,x) • k t x = 0 := fun x hx => by
    rw [test_zero φ fun h => hx h.2,zero_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hx]
  refine integral_congr_ae ?_
  filter_upwards [ht] with x hx
  exact congrArg (φ (t,x) • ·) hx

theorem sliceTest_derivatives {O : Opens (ℝ × Space)} (φ : 𝓓(O, ℝ)) (t : ℝ) (vs : List Space) :
    testD vs (sliceTest φ t) = sliceTest (testD (vs.map fun v => ((0:ℝ),v)) φ) t := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    ext x
    change testD [v] (testD vs (sliceTest φ t)) x = _
    rw [ih]
    exact sliceTest_deriv _ t v x

/-- Weak derivatives on almost every slice give a weak spatial derivative on the cylinder. -/
theorem cylinder_weak {u w : ℝ × Space → ℂ} {f g : ℝ → Space → ℂ} {vs : List Space}
    (hu : MemLp u 2 (volume.restrict (cylinder S L)))
    (hw : MemLp w 2 (volume.restrict (cylinder S L)))
    (hf : ∀ᵐ t ∂stripTime 0 S, (fun x => u (t,x)) =ᵐ[volume.restrict (cube L)] f t)
    (hg : ∀ᵐ t ∂stripTime 0 S, (fun x => w (t,x)) =ᵐ[volume.restrict (cube L)] g t)
    (h : ∀ t, HasWeakDeriv volume ⊤ vs (f t) (g t)) :
    HasWeakDeriv volume (openCylinder S L) (vs.map fun v => ((0:ℝ),v)) u w := by
  have h₁ : IntegrableOn u (cylinder S L) volume := hu.integrable one_le_two
  have h₂ : IntegrableOn w (cylinder S L) volume := hw.integrable one_le_two
  refine ⟨h₁.locallyIntegrableOn.mono_set openCylinder_subset,
    h₂.locallyIntegrableOn.mono_set openCylinder_subset,fun φ => ?_⟩
  rw [cylinder_fubini φ hw hg,cylinder_fubini _ hu hf,← integral_smul,List.length_map]
  refine integral_congr_ae (.of_forall fun t => ?_)
  refine ((h t).equation (sliceTest φ t)).trans ?_
  rw [sliceTest_derivatives]
  rfl

end Weak

section Coefficients

variable {Y F 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace Y] {μ : Measure Y} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {p : ℝ≥0∞} [Fact (1 ≤ p)] {τ : Y → ℝ}

/-- Bounded coefficients commute with the birth cuts. -/
theorem coeffL_masked (c : Y → 𝕜) (hτ : Measurable τ) (s : ℝ) (g : Lp F p μ) :
    coeffL c (masked 𝕜 τ s g) = masked 𝕜 τ s (coeffL c g) := by
  by_cases hc : MemLp c ⊤ μ
  · refine Lp.ext ?_
    filter_upwards [coeffL_ae hc (masked 𝕜 τ s g),masked_ae (𝕜 := 𝕜) hτ s g,
      masked_ae (𝕜 := 𝕜) hτ s (coeffL c g),coeffL_ae hc g] with y h₁ h₂ h₃ h₄
    rw [h₁,h₂,h₃,h₄,smul_comm]
  · have h : (coeffL c : Lp F p μ →L[𝕜] Lp F p μ) = 0 := dif_neg hc
    rw [h]
    exact (map_zero (masked 𝕜 τ s)).symm

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (T : ι → E →L[𝕜] Lp F p μ) (c : ι → Y → 𝕜)

/-- A finite combination of bounded maps with coefficients that depend on the point. -/
def combination : E →L[𝕜] Lp F p μ := ∑ i, (coeffL (c i)).comp (T i)

theorem combination_apply (z : E) : combination T c z = ∑ i, coeffL (c i) (T i z) := by
  rw [combination,_root_.sum_apply]
  rfl

variable {c} in
theorem combination_ae (hc : ∀ i, MemLp (c i) ⊤ μ) (z : E) :
    combination T c z =ᵐ[μ] fun y => ∑ i, c i y • T i z y := by
  rw [combination_apply]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr fun i => coeffL_ae (hc i) (T i z)] with y hy
  exact Finset.sum_congr rfl fun i _ => hy i

/-- The cut identity passes to finite combinations. -/
theorem combination_cut [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] [CompleteSpace F]
    (hτ : Measurable τ) {ν : Measure ℝ} {g : ℝ → E} {z : E}
    (hi : ∀ i, Integrable (fun s => masked 𝕜 τ s (T i (g s))) ν ∧
      T i z = ∫ s, masked 𝕜 τ s (T i (g s)) ∂ν) :
    Integrable (fun s => masked 𝕜 τ s (combination T c (g s))) ν ∧
      combination T c z = ∫ s, masked 𝕜 τ s (combination T c (g s)) ∂ν := by
  have he (s : ℝ) : ∑ i, coeffL (c i) (masked 𝕜 τ s (T i (g s))) =
      masked 𝕜 τ s (combination T c (g s)) := by
    rw [combination_apply,map_sum]
    exact Finset.sum_congr rfl fun i _ => coeffL_masked (c i) hτ s _
  have hs (i : ι) : Integrable (fun s => coeffL (c i) (masked 𝕜 τ s (T i (g s)))) ν :=
    (coeffL (c i)).integrable_comp (hi i).1
  refine ⟨(integrable_finsetSum Finset.univ fun i _ => hs i).congr (.of_forall he),?_⟩
  rw [← integral_congr_ae (.of_forall he),integral_finsetSum _ fun i _ => hs i,combination_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hi i).2]
  exact ((coeffL (c i)).integral_comp_comm (hi i).1).symm

end Coefficients

namespace Slab

variable {S Λ : ℝ} (G : Slab S Λ) (L : ℝ) {η : Ioc (0:ℝ) 1}

/-- Classes in `L²(D,dℳ)` are square integrable for the coordinate measure. -/
theorem square_coordinate (hL : 0 ≤ L) {u : ℝ × Space → ℂ}
    (hu : MemLp u 2 (G.volumeOn (cylinder S L))) :
    MemLp u 2 (volume.restrict (cylinder S L)) := by
  obtain ⟨p,hp,hm⟩ := (cylinder_compact S L).exists_isMinOn
    ⟨((0:ℝ),(0 : Space)),⟨le_rfl,G.lt.le⟩,fun i => by simpa using hL⟩ (G.density_continuous L)
  have hρ : 0 < G.ρ p := G.ρ_pos (p := p) ⟨hp.1,trivial⟩
  have hle : (volume : Measure (ℝ × Space)).restrict (cylinder S L) ≤
      (ENNReal.ofReal (G.ρ p))⁻¹ • G.volumeOn (cylinder S L) := by
    have h₁ : ENNReal.ofReal (G.ρ p) • (volume : Measure (ℝ × Space)).restrict (cylinder S L) ≤
        G.volumeOn (cylinder S L) := by
      rw [← withDensity_const]
      exact withDensity_mono (ae_restrict_of_forall_mem (cylinder_measurable S L) fun q hq =>
        ENNReal.ofReal_le_ofReal (hm hq))
    refine Measure.le_iff.mpr fun s hs => ?_
    have h₂ := Measure.le_iff.mp h₁ s hs
    rw [Measure.smul_apply,smul_eq_mul] at h₂ ⊢
    rw [← ENNReal.div_eq_inv_mul,ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr hρ).ne')
      (.inl ENNReal.ofReal_ne_top),mul_comm]
    exact h₂
  exact hu.of_measure_le_smul (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hρ).ne') hle

/-- The first and second spatial partials are weak derivatives on the open cylinder. -/
theorem restriction_weak (hL : 0 ≤ L) (z : C(Icc 0 S, Graph η)) (i k : Fin 3) :
    HasWeakDeriv volume (openCylinder S L) [((0:ℝ),axis i)] (G.restriction L .position z)
        (G.restriction L (.first i) z) ∧
      HasWeakDeriv volume (openCylinder S L) [((0:ℝ),axis i)] (G.restriction L (.first k) z)
        (G.restriction L (.second i k) z) ∧
      HasWeakDeriv volume (openCylinder S L) [((0:ℝ),axis i),((0:ℝ),axis k)]
        (G.restriction L .position z) (G.restriction L (.second i k) z) :=
  have hm (F : PathField) := G.square_coordinate L hL (Lp.memLp (G.restriction L F z))
  have hs (F : PathField) := G.restriction_slices L F z
  ⟨cylinder_weak (vs := [axis i]) (hm _) (hm _) (hs _) (hs _)
      fun t => (Graph.position (z (clamp G.lt t))).weak.2 i,
    cylinder_weak (vs := [axis i]) (hm _) (hm _) (hs _) (hs _)
      fun t => Graph.isHessian (z (clamp G.lt t)) i k,
    cylinder_weak (vs := [axis i,axis k]) (hm _) (hm _) (hs _) (hs _)
      fun t => Restart.Completed.isHessian_iff.mp (Graph.isHessian (z (clamp G.lt t))) i k⟩

section Combination

variable {ι : Type*} [Fintype ι] (F : ι → PathField) (c : ι → ℝ × Space → ℂ)

/-- Finite combinations of the fields with coefficients on the cylinder. -/
def combine : C(Icc 0 S, Graph η) →L[ℂ] Lp ℂ 2 (G.volumeOn (cylinder S L)) :=
  combination (fun i => G.restriction L (F i)) c

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {A : Icc 0 S → X →L[ℂ] Graph η}
    {C : ℝ} (hA : Orbits A C) {h : ℝ → X} (hh : Integrable h (stripTime 0 S))
include hh

/-- The cut identity for a restricted field. -/
theorem restriction_cut (F : PathField) : Integrable (fun s => masked ℂ Prod.fst s
      (G.restriction L F (hA.orbit G.lt (h s)))) (stripTime 0 S) ∧
    G.restriction L F (cutPath A h) = ∫ s, masked ℂ Prod.fst s
      (G.restriction L F (hA.orbit G.lt (h s))) ∂stripTime 0 S := by
  have hi := masked_integrable hA hh (sliceField L F) G.lt
  have he (s : ℝ) : G.realize L (masked ℂ id s (traceL G.lt (sliceField L F)
      (hA.orbit G.lt (h s)))) = masked ℂ Prod.fst s (G.restriction L F (hA.orbit G.lt (h s))) :=
    G.realize_masked L s _
  constructor
  · exact ((G.realize L).integrable_comp hi).congr (.of_forall he)
  · have h₁ := congrArg (G.realize L) (cutPath_projection hA hh (sliceField L F) G.lt)
    refine h₁.trans (((G.realize L).integral_comp_comm hi).symm.trans ?_)
    exact integral_congr_ae (.of_forall he)

/-- The cut identity for finite combinations of the fields. -/
theorem combine_cut : Integrable (fun s => masked ℂ Prod.fst s
      (G.combine L F c (hA.orbit G.lt (h s)))) (stripTime 0 S) ∧
    G.combine L F c (cutPath A h) = ∫ s, masked ℂ Prod.fst s
      (G.combine L F c (hA.orbit G.lt (h s))) ∂stripTime 0 S :=
  combination_cut _ c measurable_fst fun i => G.restriction_cut L hA hh (F i)

end Combination

end Slab

/-- `st:fd161-1:cylinder`. The maximum of the density, the bounds and slices of the restricted
fields, their weak derivatives, the source restriction and the cut identities. -/
theorem cylinder_restrictions {S Λ : ℝ} {G : Slab S Λ} {η : Ioc (0:ℝ) 1} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [SeparableSpace X]
    (D : Data G η X) {L : ℝ} (hL : 0 < L) :
    ((∃ p ∈ cylinder S L, G.ρ p = G.densityMax L) ∧ ∀ p ∈ cylinder S L, G.ρ p ≤ G.densityMax L) ∧
    (∀ F : PathField, ‖(G.restriction L F : C(Icc 0 S, Graph η) →L[ℂ] _)‖ ≤
        √(S * G.densityMax L) * max (max (4 * (volume (cube L)).toReal ^ (1/3:ℝ) * (η:ℝ)⁻¹)
          (4 * (volume (cube L)).toReal ^ (1/3:ℝ))) (max (η:ℝ)⁻¹ 1) ∧
      ∀ z : C(Icc 0 S, Graph η), ∀ᵐ t ∂stripTime 0 S, (fun x => G.restriction L F z (t,x))
        =ᵐ[volume.restrict (cube L)] F.value (z (clamp G.lt t))) ∧
    (∀ (z : C(Icc 0 S, Graph η)) (i k : Fin 3),
      HasWeakDeriv volume (openCylinder S L) [((0:ℝ),axis i)] (G.restriction L .position z)
        (G.restriction L (.first i) z) ∧
      HasWeakDeriv volume (openCylinder S L) [((0:ℝ),axis i),((0:ℝ),axis k)]
        (G.restriction L .position z) (G.restriction L (.second i k) z)) ∧
    (‖G.sourceRestriction L‖ ≤ 4 * (volume (cube L)).toReal ^ (1/3:ℝ) * √(G.densityMax L) ∧
      ∀ F : HomForcing 0 S, ∀ᵐ t ∂stripTime 0 S, (fun x => G.sourceRestriction L F (t,x))
        =ᵐ[volume.restrict (cube L)] (F t).value) ∧
    ∀ h : ℝ → X, Integrable h (stripTime 0 S) →
      (∀ F : PathField, Integrable (fun s => masked ℂ Prod.fst s
          (G.restriction L F (D.path (h s)))) (stripTime 0 S) ∧
        G.restriction L F (cutPath D.A h) = ∫ s, masked ℂ Prod.fst s
          (G.restriction L F (D.path (h s))) ∂stripTime 0 S) ∧
      ∀ (ι : Type) [Fintype ι] (F : ι → PathField) (c : ι → ℝ × Space → ℂ),
        (∀ i, MemLp (c i) ⊤ (G.volumeOn (cylinder S L))) →
        (∀ z : C(Icc 0 S, Graph η), G.combine L F c z =ᵐ[G.volumeOn (cylinder S L)]
          fun p => ∑ i, c i p • G.restriction L (F i) z p) ∧
        Integrable (fun s => masked ℂ Prod.fst s (G.combine L F c (D.path (h s))))
          (stripTime 0 S) ∧
        G.combine L F c (cutPath D.A h) = ∫ s, masked ℂ Prod.fst s
          (G.combine L F c (D.path (h s))) ∂stripTime 0 S :=
  ⟨⟨G.density_attained L hL.le,fun _ => G.density_le L⟩,
    fun F => ⟨G.restriction_norm L F,G.restriction_slices L F⟩,
    fun z i k => ⟨(G.restriction_weak L hL.le z i k).1,(G.restriction_weak L hL.le z i k).2.2⟩,
    ⟨G.sourceRestriction_norm L,G.sourceRestriction_slices L⟩,
    fun _ hh => ⟨G.restriction_cut L D.orbits hh,fun _ _ F c hc =>
      ⟨combination_ae _ hc,G.combine_cut L F c D.orbits hh⟩⟩⟩

end Curvature.ProductSlab.Impulse
