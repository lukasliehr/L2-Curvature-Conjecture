import Curvature.Aggregation.AssembledError.Input
import Curvature.Optical.PhaseSlab.CapOperator

/-!
# The amplitudes of the error assembly

For `st:fm147-1:assembly-input`. For a jointly smooth scalar a the differentials `da` at a fixed
angle, and for a positive phase the symbols `cβ^m N^{⊗r}`, are continuous sections over the slab
times the sphere in every product chart. They are therefore admissible amplitudes of the coarea
lemma. Since `|N| = 1`, the length of `cβ^m N^{⊗r}` is `|c||β|^m`.
-/

open Filter Manifold MeasureTheory Set IsManifold Module
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation.AssembledError

open Angular (ChartPlane Space Sphere)
open Observer (OrthoFrame)
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab (diff diff_chart frame frame_injective frame_inverse
  SmoothFunction)
open Optical.ClosedData (coords)
open Optical.Lapse.FixedExterior (operator power power_apply power_continuous scalarSymbol symbol)
open Optical.PhaseSlab (adapted_frame du_slice exists_slice_frame joint_b joint_continuousOn
  metric_slice normal_pair size size_continuous size_sq space)
open Optical.Slab (SmoothParam coord side)
open Optical.SlabCalculus (Regular box first region region_unique fderivWithin_region)
open TensorCoarea (TensorSection)

/-- The covariant tensor of rank one of a complex covector. -/
def covTensor {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (Z : V →L[ℝ] ℂ) :
    V [×1]→L[ℝ] ℂ := (continuousMultilinearCurryFin1 ℝ V ℂ).symm Z

theorem covTensor_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (Z : V →L[ℝ] ℂ)
    (v : Fin 1 → V) : covTensor Z v = Z (v 0) := rfl

theorem covTensor_continuous {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Continuous (covTensor (V := V)) := (continuousMultilinearCurryFin1 ℝ V ℂ).symm.continuous

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {χ : OpenPartialHomeomorph M E} {p : ℝ × M}

section Param

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a : ℝ × M × Sphere → F}
    (ha : SmoothParam (E × ChartPlane) J.carrier a)
include ha

/-- Jointly smooth functions are continuous over the slab times the sphere in every chart. -/
theorem param_chart_continuous (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) :
    Continuous fun z : ↥(J.carrier ×ˢ χ.source) × Sphere => a (z.1.1.1,z.1.1.2,z.2) := by
  have h₁ := (param_jointOn ha hχ).continuousOn
  have h₂ : Continuous fun z : ↥(J.carrier ×ˢ χ.source) × Sphere =>
      (((z.1.1.1,χ z.1.1.2),z.2) : (ℝ × E) × Sphere) := by
    have h₃ : Continuous fun z : ↥(J.carrier ×ˢ χ.source) => χ z.1.2 :=
      χ.continuousOn.comp_continuous (continuous_snd.comp continuous_subtype_val) fun z => z.2.2
    exact ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      (h₃.comp continuous_fst)).prodMk continuous_snd
  refine (h₁.comp_continuous h₂ fun z =>
    ⟨⟨z.1.2.1,χ.map_source z.1.2.2⟩,mem_univ _⟩).congr fun z => ?_
  change a (z.1.1.1,χ.symm (χ z.1.1.2),z.2) = _
  rw [χ.left_inv z.1.2.2]

omit [FiniteDimensional ℝ E] in
theorem param_function (θ : Sphere) :
    SmoothFunction J E fun q : ℝ × M => a (q.1,q.2,θ) := fun _ hχ =>
  ((param_angle ha θ).chart hχ).mono fun _ hz => ⟨hz.1.1,hz.2.2⟩

/-- The components of the differential at a fixed angle are jointly continuous in every chart. -/
theorem param_diff_continuous (D : NormalSlab J E M) (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    (v : ℝ × E) :
    Continuous fun z : ↥(J.carrier ×ˢ χ.source) × Sphere =>
      angleDiff J a (z.1.1.1,z.1.1.2,z.2) ((frame χ z.1.1).inverse v) := by
  have h₁ := ((param_jointOn ha hχ).within region_unique).continuousOn
  have h₂ : Continuous fun z : ↥(J.carrier ×ˢ χ.source) × Sphere =>
      (((z.1.1.1,χ z.1.1.2),z.2) : (ℝ × E) × Sphere) := by
    have h₃ : Continuous fun z : ↥(J.carrier ×ˢ χ.source) => χ z.1.2 :=
      χ.continuousOn.comp_continuous (continuous_snd.comp continuous_subtype_val) fun z => z.2.2
    exact ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      (h₃.comp continuous_fst)).prodMk continuous_snd
  have h₃ := h₁.comp_continuous h₂ fun z => ⟨⟨z.1.2.1,χ.map_source z.1.2.2⟩,mem_univ _⟩
  refine (h₃.clm_apply (continuous_const (y := v))).congr fun z => ?_
  have h₄ := diff_chart D (param_function ha z.2) hχ (p := z.1.1) z.1.2.1 z.1.2.2
    ((frame χ z.1.1).inverse v)
  rw [frame_inverse hχ z.1.2.2] at h₄
  refine Eq.trans ?_ h₄.symm
  exact DFunLike.congr_fun (fderivWithin_region
    (z := (z.1.1.1,χ z.1.1.2)) ⟨z.1.2.1,χ.map_source z.1.2.2⟩) v

end Param

variable [MeasurableSpace M]

section Bounded

variable {D : NormalSlab J E M}

omit [IsManifold 𝓘(ℝ,E) ∞ M] [MeasurableSpace M] in
/-- The observer length of a continuous function of the angle is bounded. -/
theorem size_bounded (hp : p.1 ∈ J.carrier) {r : ℕ} {F : Sphere → (ℝ × E) [×r]→L[ℝ] ℂ}
    (hF : Continuous F) : ∃ C, ∀ θ ∈ (univ : Set Sphere), size D p (F θ) ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((size_continuous (D := D) hp).comp hF).continuousOn
  exact ⟨C,fun θ hθ => (le_abs_self _).trans (hC θ hθ)⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Jointly continuous functions in a chart are Borel in the point and an angle of the sphere. -/
theorem chart_borel {f : ↥(J.carrier ×ˢ χ.source) × Sphere → ℂ} [BorelSpace M]
    [SecondCountableTopology M] (hf : Continuous f) :
    Measurable fun z : ↥(J.carrier ×ˢ χ.source) × ↥(univ : Set Sphere) => f (z.1,z.2.1) := by
  have h₁ : Measurable f := hf.measurable
  have h₂ : Measurable fun z : ↥(J.carrier ×ˢ χ.source) × ↥(univ : Set Sphere) =>
      ((z.1,z.2.1) : ↥(J.carrier ×ˢ χ.source) × Sphere) :=
    measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)
  exact h₁.comp h₂

/-- The differential of a jointly smooth scalar is an admissible amplitude. -/
theorem covector_section [BorelSpace M] [SecondCountableTopology M] [MeasurableSpace E]
    [BorelSpace E] {a : ℝ × M × Sphere → ℝ} (ha : SmoothParam (E × ChartPlane) J.carrier a) :
    TensorSection D univ fun p θ => covTensor (covectorAmplitude J a (p.1,p.2,θ)) where
  borel _ hχ v := chart_borel (Complex.continuous_ofReal.comp
    (param_diff_continuous ha D hχ (v 0)))
  bounded t ht x := size_bounded (p := (t,x)) ht
    (covTensor_continuous.comp (covectorAmplitude_continuous ha (p := (t,x)) ht))

end Bounded

section Normal

variable {D : NormalSlab J E M} (P : PositivePhase D ChartPlane (univ : Set Sphere))

omit [MeasurableSpace M] in
/-- The lowered normal is `g(N,X) = -b du(0,X)` for the slice part of X. -/
theorem normal_lowered (hp : p.1 ∈ J.carrier) (θ : Sphere) (X : ℝ × E) :
    D.metric p (P.N p θ) X = -(P.b p θ * diff J (P.phase θ) p (0,X.2)) := by
  rw [metric_slice D]
  change -(D.n p)^2 * 0 * X.1 + D.slice p (Optical.PhaseSlab.normal P p θ) X.2 = _
  rw [mul_zero,zero_mul,zero_add,normal_pair P hp,du_slice hp θ]
  rfl

omit [MeasurableSpace M] in
theorem normal_chart_continuous (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (v : ℝ × E) :
    Continuous fun z : ↥(J.carrier ×ˢ χ.source) × Sphere =>
      D.metric z.1.1 (P.N z.1.1 z.2) ((frame χ z.1.1).inverse v) := by
  have h₁ : Continuous fun z : ↥(J.carrier ×ˢ χ.source) × Sphere => P.b z.1.1 z.2 :=
    (joint_continuousOn (P := P) joint_b).comp_continuous
      (f := fun z : ↥(J.carrier ×ˢ χ.source) × Sphere => ((z.1.1,z.2) : (ℝ × M) × Sphere))
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      fun z => ⟨⟨z.1.2.1,mem_univ _⟩,mem_univ _⟩
  have h₂ := param_diff_continuous (phase_param P) D hχ ((0:ℝ),v.2)
  refine (h₁.mul h₂).neg.congr fun z => ?_
  rw [normal_lowered P z.1.2.1]
  have h₃ : (((0:ℝ),((frame χ z.1.1).inverse v).2) : ℝ × E) =
      (frame χ z.1.1).inverse ((0:ℝ),v.2) := by
    have h₄ := frame_inverse hχ (p := z.1.1) z.1.2.2 v
    have h₅ : frame χ z.1.1 ((0:ℝ),((frame χ z.1.1).inverse v).2) = ((0:ℝ),v.2) := by
      refine Prod.ext rfl ?_
      have h₆ := congrArg Prod.snd h₄
      exact h₆
    refine (frame_injective hχ (p := z.1.1) z.1.2.2).injective ?_
    rw [h₅,frame_inverse hχ z.1.2.2]
  rw [h₃]
  rfl

omit [MeasurableSpace M] in
theorem normal_angle_continuous (hp : p.1 ∈ J.carrier) :
    Continuous fun θ => D.metric p (P.N p θ) :=
  (D.metric p).continuous.comp (continuous_const.prodMk (continuous_iff_continuousAt.mpr
    fun θ => (Optical.PhaseSlab.normal_smooth P hp (mem_univ θ)).continuousAt))

omit [MeasurableSpace M] in
/-- The tensor `N^{⊗r}` has length one. -/
theorem power_length (hp : p.1 ∈ J.carrier) (θ : Sphere) (r : ℕ) :
    size D p (power r (D.metric p (P.N p θ))) = 1 := by
  obtain ⟨c,hc⟩ := exists_slice_frame D hp
  obtain ⟨b,h₀,hs,hb⟩ := adapted_frame D hp hc
  have h₁ : ∑ i, D.metric p (P.N p θ) (b i) ^ 2 = 1 := by
    rw [Fin.sum_univ_succ,h₀]
    have h₂ : D.metric p (P.N p θ) (D.T p) = 0 := by
      rw [normal_lowered P hp]
      change -(P.b p θ * diff J (P.phase θ) p (0,0)) = 0
      rw [show ((0:ℝ),(0:E)) = 0 from rfl,map_zero,mul_zero,neg_zero]
    have h₃ (i : Fin 3) : D.metric p (P.N p θ) (b i.succ) =
        D.slice p (Optical.PhaseSlab.normal P p θ) (c i) := by
      rw [hs,metric_slice D]
      change -(D.n p)^2 * 0 * 0 + _ = _
      rw [mul_zero,zero_add]
      rfl
    simp only [h₂,h₃]
    have h₄ := Optical.PhaseSlab.normal_unit P hp (mem_univ θ)
    have h₅ : ∑ i, D.slice p (Optical.PhaseSlab.normal P p θ) (c i) ^ 2 =
        D.slice p (Optical.PhaseSlab.normal P p θ) (Optical.PhaseSlab.normal P p θ) := by
      refine Eq.trans ?_ (hc.squared (Optical.PhaseSlab.normal P p θ)).symm
      exact Finset.sum_congr rfl fun i _ => by
        rw [← hc.coord]
        rfl
    rw [h₅,h₄]
    norm_num
  refine (sq_eq_sq₀ (Optical.PhaseSlab.size_nonneg D _) zero_le_one).mp ?_
  rw [size_sq D hp hb,one_pow,← one_pow r,← h₁,Fintype.sum_pow]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [power_apply,Complex.norm_real,Real.norm_eq_abs,sq_abs,Finset.prod_pow]

end Normal

end Curvature.Aggregation.AssembledError
