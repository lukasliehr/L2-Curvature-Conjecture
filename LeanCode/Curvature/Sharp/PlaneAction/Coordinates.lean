import Curvature.Sharp.PlaneAction.Symbol
import Curvature.Fourier.ProductL2.Slice

/-!
# Orthonormal coordinates of plane transforms

Lemma 23.4. The integral formula gives the identity on Schwartz
inputs. The unitary extensions then give it on all of L², for
both signs. The square sum for the weighted frequency array is
valid even if the requested norm is infinite.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate SchwartzMap
noncomputable section

namespace Curvature.Sharp

open Sobolev (Domain L2Class Hs weight Complexified)

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
open Sobolev.Complexified (embed inner_embed)

section Real
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem ortho (b : OrthonormalBasis ι ℝ E) :
    Orthonormal ℂ (fun i => embed (b i)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_embed,b.inner_eq_ite]
  split <;> simp

def complexBasis (b : OrthonormalBasis ι ℝ E) :
    OrthonormalBasis ι ℂ (Complexified E) :=
  OrthonormalBasis.mk (ortho b) ((ortho b).linearIndependent.span_eq_top_of_card_eq_finrank'
    (by rw [show Module.finrank ℂ (Complexified E) = Module.finrank ℝ E from
      finrank_euclideanSpace_fin,Module.finrank_eq_card_basis b.toBasis])).ge

theorem complexBasis_repr (b : OrthonormalBasis ι ℝ E) (v : E) (i : ι) :
    (complexBasis b).repr (embed v) i = (b.repr v i : ℂ) := by
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply,complexBasis,
    OrthonormalBasis.coe_mk,inner_embed]

end Real

variable [InnerProductSpace ℂ E] (b : OrthonormalBasis ι ℂ E) (i : ι)

def coord : E →L[ℂ] ℂ :=
  (EuclideanSpace.proj i).comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap

def coordinateLp : L2Class 2 E →L[ℂ] L2Class 2 ℂ :=
  (coord b i).compLpL 2 volume

theorem coordinateLp_apply (f : L2Class 2 E) :
    ⇑(coordinateLp b i f) =ᵐ[volume] fun ξ => b.repr (f ξ) i :=
  (coord b i).coeFn_compLpL f

theorem coordinateLp_norm (f : L2Class 2 E) : ‖coordinateLp b i f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [coordinateLp_apply b i f] with ξ hξ
  rw [hξ]
  exact (PiLp.norm_apply_le (b.repr (f ξ)) i).trans_eq (b.repr.norm_map _)

private theorem list_norm (v : E) :
    ‖v‖ₑ ^ 2 = ∑ i, ‖b.repr v i‖ₑ ^ 2 := by
  have he : ‖v‖^2 = ∑ i, ‖b.repr v i‖^2 :=
    (congrArg (· ^ 2) (b.repr.norm_map v)).symm.trans (PiLp.norm_sq_eq_of_L2 _ _)
  rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),he,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]

theorem hSize_sq (s : ℝ) (f : X → E) (hf : AEStronglyMeasurable f volume) :
    hSize s f ^ 2 = ∑ i, hSize s (fun ξ => b.repr (f ξ) i) ^ 2 := by
  have hm (i : ι) : AEMeasurable (fun ξ => ‖weight ξ ^ s • b.repr (f ξ) i‖ₑ ^ 2) volume :=
    (Sobolev.weighted_measurable s ((coord b i).continuous.comp_aestronglyMeasurable hf)).enorm.pow_const _
  simp only [hSize,Fourier.ProductL2.slice_square]
  rw [← lintegral_finsetSum' _ (fun i _ => hm i)]
  refine lintegral_congr fun ξ => (list_norm b _).trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [← Complex.coe_smul,map_smul,PiLp.smul_apply,Complex.coe_smul]

variable [CompleteSpace E]

theorem schwartz_coord (φ : 𝓢(X,E)) (ξ : X) :
    𝓕 (SchwartzMap.postcompCLM (coord b i) φ) ξ = coord b i (𝓕 φ ξ) := by
  rw [(Sobolev.schwartz_integrals _ ξ).1,(Sobolev.schwartz_integrals φ ξ).1,
    ← (coord b i).integral_comp_comm]
  · simp only [map_smul]
    rfl
  · exact Sobolev.integrable_kernel_smul φ.integrable _ _

omit [CompleteSpace E] in
theorem coordinate_schwartz (φ : 𝓢(X,E)) :
    coordinateLp b i (φ.toLp 2) = (SchwartzMap.postcompCLM (coord b i) φ).toLp 2 := by
  apply Lp.ext
  filter_upwards [coordinateLp_apply b i (φ.toLp 2),φ.coeFn_toLp 2,
    (SchwartzMap.postcompCLM (coord b i) φ).coeFn_toLp 2] with x hx hφ he
  rw [hx,hφ,he]
  rfl

theorem coordinate_fourier (f : L2Class 2 E) :
    𝓕 (coordinateLp b i f) = coordinateLp b i (𝓕 f) := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ (E := X) E 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  refine hd.induction_on f (isClosed_eq ?_ ?_) ?_
  · exact (Lp.fourierTransformₗᵢ X ℂ).continuous.comp (coordinateLp b i).continuous
  · exact (coordinateLp b i).continuous.comp (Lp.fourierTransformₗᵢ X E).continuous
  · intro φ
    change 𝓕 (coordinateLp b i (φ.toLp 2)) = coordinateLp b i (𝓕 (φ.toLp 2))
    rw [coordinate_schwartz,SchwartzMap.toLp_fourier_eq,SchwartzMap.toLp_fourier_eq,
      coordinate_schwartz]
    have hs : 𝓕 (SchwartzMap.postcompCLM (coord b i) φ) =
        SchwartzMap.postcompCLM (coord b i) (𝓕 φ) := by
      ext1 ξ
      exact schwartz_coord b i φ ξ
    rw [hs]

theorem coordinate_inverse (f : L2Class 2 E) :
    𝓕⁻ (coordinateLp b i f) = coordinateLp b i (𝓕⁻ f) := by
  apply (Lp.fourierTransformₗᵢ X ℂ).injective
  change 𝓕 (𝓕⁻ (coordinateLp b i f)) = 𝓕 (coordinateLp b i (𝓕⁻ f))
  rw [coordinate_fourier,fourier_fourierInv_eq,fourier_fourierInv_eq]

end Curvature.Sharp
