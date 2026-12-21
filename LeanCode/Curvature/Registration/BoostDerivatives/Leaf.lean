import Curvature.Registration.BoostDerivatives.Clocks
import Curvature.DivCurl.Notation.Geometry
import Curvature.Tensor.OneForm

/-!
# Restriction of the boost estimates to an immersed clock level

For `st:fd034-2:boost-derivatives`, the level immersion may meet the
ambient boundary. Its tangent vectors exhaust exactly the spatial
hyperplane of the observer, with unchanged inner product.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Registration.Boost

open DivCurl
open Harmonic (X)

local notation "S" => 𝓘(ℝ,X)
variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace X N] {I : ModelWithCorners ℝ E H}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N]
    {g : BilinearField I M} {t : M → ℝ} {j : N → M} {p : N} {s : ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem scalar_length (hs : IsRiemannian S (inducedField S I j g)) (u : N → ℝ)
    (b : DivCurl.Frame hs p) :
    hs.tensorNorm ((Tensor.oneFormEquiv _).symm (mvfderiv S u p).toLinearMap) =
      hs.differentialNorm u p := by
  have he (i l) : hs.flat p (b.val i) (b.val l) = if i = l then 1 else 0 := b.property i l
  rw [IsRiemannian.tensorNorm,tensorNorm_eq_arrayNorm he,arrayNorm,
    Fintype.sum_prod_type,Fintype.sum_subsingleton _ Fin.elim0,sum_tuples_succ,
    ← Real.sqrt_sq (hs.differentialNorm_nonneg u p),differentialNorm_sq hs u b]
  apply congrArg Real.sqrt
  exact Finset.sum_congr rfl fun i _ => by
    rw [Fintype.sum_subsingleton _ Fin.elim0,Tensor.oneForm_component,Fin.cons_zero,
      LinearEquiv.apply_symm_apply]
    rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem gradient_length (hs : IsRiemannian S (inducedField S I j g)) (u : N → ℝ)
    (b : DivCurl.Frame hs p) :
    hs.differentialNorm u p =
      √(inducedField S I j g p (gradient S (inducedField S I j g) u p)
        (gradient S (inducedField S I j g) u p)) := by
  rw [← Real.sqrt_sq (hs.differentialNorm_nonneg u p),differentialNorm_sq hs u b]
  apply congrArg Real.sqrt
  refine Eq.trans ?_ (b.property.squared _).symm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← b.property.coord,ContinuousLinearMap.toBilinForm_apply,hs.gradient_pairing]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N] in
/-- An induced positive metric already forces injectivity. -/
theorem leaf_injective (hs : IsRiemannian S (inducedField S I j g)) (p : N) :
    Function.Injective (mfderiv S I j p) := by
  intro u v huv
  apply hs.nondegenerate p
  ext w
  rw [inducedField_apply,inducedField_apply,huv]

theorem leaf_frame (hg : IsLorentzian I g) (hd : finrank ℝ E = 4) (ht : SmoothScalar I t)
    (htime : clockSquare I g t (j p) < 0) (hj : MDifferentiableAt S I j p)
    (hc : ∀ q, t (j q) = s) (hs : IsRiemannian S (inducedField S I j g))
    (b : DivCurl.Frame hs p) :
    ∃ B : ClockFrame I g t (j p), ∀ i, B.e i = mfderiv S I j p (b.val i) := by
  let L := mfderiv S I j p
  refine ⟨⟨fun i => L (b.val i),hg.symm _,normal_unit htime,fun i => ?_,
    fun i l => b.property i l,?_⟩,fun _ => rfl⟩
  · exact (hg.symm _ _ _).trans (hg.normal_orthogonal (level_tangent_in_kernel ht hj hc _))
  · intro v hv
    have hz : mvfderiv I t (j p) v = 0 := by
      have h : g (j p) (normal I g t (j p)) v = 0 := (hg.symm _ _ _).trans hv
      rw [normal,map_smul,smul_apply,smul_eq_mul,hg.gradient_pairing] at h
      exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (lapse_pos htime).ne')
    have hm : v ∈ LinearMap.range L.toLinearMap := by
      unfold L
      rw [hg.level_tangent ht hj (leaf_injective hs _) (by simp [hd]) hc htime]
      exact hz
    obtain ⟨w,hw⟩ := hm
    change L w = v at hw
    subst v
    change ∑ i, g (j p) (L w) (L (b.val i)) • L (b.val i) = L w
    have he (i) : g (j p) (L w) (L (b.val i)) = b.val.repr w i := b.property.coord w i
    simp only [he,← map_smul,← map_sum,b.val.sum_repr]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem leaf_differential (hs : IsRiemannian S (inducedField S I j g))
    (b : DivCurl.Frame hs p) {B : ClockFrame I g t (j p)}
    (he : ∀ i, B.e i = mfderiv S I j p (b.val i))
    (hj : MDifferentiableAt S I j p) {u : M → ℝ} (hu : MDifferentiableAt I 𝓘(ℝ,ℝ) u (j p)) :
    B.length (mvfderiv I u (j p)).toLinearMap = hs.differentialNorm (u ∘ j) p := by
  rw [← Real.sqrt_sq (hs.differentialNorm_nonneg _ _),differentialNorm_sq hs _ b,Frame.length,arrayNorm]
  apply congrArg Real.sqrt
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [he,mfderiv_comp_apply _ hu hj]
  rfl

theorem leaf_second (hg : IsLorentzian I g) (ht : SmoothScalar I t)
    (htime : ∀ q, clockSquare I g t q < 0) (hj : MDifferentiableAt S I j p)
    (hs : IsRiemannian S (inducedField S I j g)) (b : DivCurl.Frame hs p)
    {B : ClockFrame I g t (j p)} (he : ∀ i, B.e i = mfderiv S I j p (b.val i)) :
    blockNorm (B.second (hg.vectorDerivative (normal I g t) (j p)).toLinearMap) =
      hs.tensorNorm (Tensor.ofFormField (Hypersurface.secondForm S I hg.toSmoothMetric j
        (fun z => normal I g t (j z))) p) := by
  letI := tangent_finite S p
  have hb (i l) : hs.flat p (b.val i) (b.val l) = if i = l then 1 else 0 := b.property i l
  rw [IsRiemannian.tensorNorm,tensorNorm_block hb]
  apply congrArg blockNorm
  ext i l
  rw [Tensor.ofFormField,tensorBlock_ofBilinear,ContinuousLinearMap.toBilinForm_apply,
    hg.level_secondForm ht htime hj,Frame.second,Matrix.of_apply,he,he]
  rfl

end Curvature.Registration.Boost
