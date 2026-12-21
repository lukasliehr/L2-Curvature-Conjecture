import Curvature.Sharp.Euclidean.Distribution
import Curvature.Sharp.Resolution.RealNorms
import Curvature.Sharp.Setting.Mixed

/-!
# Weak differentiation after localization

Each differentiated block is a bounded real operator on L².
Its time norm is defined for measurable slices even when the
unlocalized derivative has infinite slab norm.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp.Euclidean

open Sobolev (L2Class Hs Complexified embedL2 axis)
open Fourier.ProductL2 (slice slice_of_ae coe_slice stronglyMeasurable_slice)

variable (C : Cutoff) (a : Fin 2) (j : ℕ)

def differentiated (ξ : X) : ℂ := waveNumber a ξ * (p C j ξ : ℂ)

theorem differentiated_symbol : Symbol 0 (differentiated C a j) := by
  have hh : Continuous (differentiated C a j) := by
    have := (p_smooth C j).continuous
    unfold differentiated waveNumber
    fun_prop
  have hs : HasCompactSupport (differentiated C a j) :=
    ((p_compact C j).comp_left Complex.ofReal_zero).mul_left
  refine ⟨hh.measurable,?_⟩
  have hw := (Sobolev.weight_pow_growth (-0) (V := X)).1.continuous
  exact ((hw.smul hh).memLp_top_of_hasCompactSupport hs.smul_left volume).2

theorem differentiated_real : SymmetricSymbol (differentiated C a j) :=
  .of_forall fun ξ => by simp [differentiated,waveNumber,map_ofNat]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def blockD : L2Class 2 E →L[ℝ] L2Class 2 E :=
  (differentiated_symbol C a j).realOperator (differentiated_real C a j) E

theorem blockD_fourier (u : L2Class 2 E) :
    (𝓕 (embedL2 (blockD C a j u)) : L2Class 2 (Complexified E)) =ᵐ[volume]
      fun ξ => waveNumber a ξ • (p C j ξ • (𝓕 (embedL2 u) : L2Class 2 (Complexified E)) ξ) := by
  rw [blockD,Symbol.embed_realOperator]
  simpa only [differentiated,mul_smul,Complex.coe_smul] using!
    (differentiated_symbol C a j).operator_fourier (embedL2 u)

theorem blockD_weak (u : L2Class 2 E) :
    Sobolev.HasWeakDeriv volume ⊤ [axis a] (realProject C j u) (blockD C a j u) := by
  rw [Sobolev.real_weak_coordinate_fourier,embed_realProject]
  refine (blockD_fourier C a j u).trans ?_
  filter_upwards [project_fourier C j (embedL2 u)] with ξ hξ
  rw [hξ,waveNumber,mul_smul,Complex.coe_smul]

theorem block_derivative (u : L2Class 2 E) :
    realBlock C j (derivative a u) = blockD C a j u := by
  apply Sobolev.embedL2_injective
  rw [embed_realBlock]
  apply (Lp.fourierTransformₗᵢ X (Complexified E)).injective
  apply Lp.ext
  refine (block_fourier C j (derivative a u).val).trans
    (EventuallyEq.trans ?_ (blockD_fourier C a j u).symm)
  filter_upwards [derivative_fourier a u] with ξ hξ
  rw [hξ,smul_comm]

variable {T : ℝ} {u v : ℝ × X → E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem slice_congr (he : u =ᵐ[slab T] v) :
    slice volume u =ᵐ[time T] slice volume v := by
  filter_upwards [Measure.ae_ae_of_ae_prod he] with t ht
  change (fun x => u (t,x)) =ᵐ[volume] fun x => v (t,x) at ht
  by_cases hu : MemLp (fun x => u (t,x)) 2 volume
  · exact slice_of_ae (ht.trans (coe_slice (hu.ae_eq ht)).symm)
  · rw [Fourier.ProductL2.slice_zero hu,
      Fourier.ProductL2.slice_zero (show ¬ MemLp (fun x => v (t,x)) 2 volume
        from fun hv => hu (hv.ae_eq ht.symm))]

theorem blockD_measurable (hu : StronglyMeasurable u) :
    StronglyMeasurable (fun t => blockD C a j (slice volume u t)) :=
  letI := (Fourier.separable_euclidean_L2 2 ℝ).1
  (blockD C a j).continuous.comp_stronglyMeasurable (stronglyMeasurable_slice volume hu)

theorem blockD_aemeasurable (hu : AEStronglyMeasurable u (slab T)) :
    AEStronglyMeasurable (fun t => blockD C a j (slice volume u t)) (time T) := by
  refine (blockD_measurable C a j hu.stronglyMeasurable_mk).aestronglyMeasurable.congr ?_
  exact (slice_congr hu.ae_eq_mk).symm.mono fun _ he => congrArg (blockD C a j) he

def derivativeB (T : ℝ) (u : ℝ × X → E) : ℝ≥0∞ :=
  ∑' k, eLpNorm (fun t => blockD C a k (slice volume u t)) ⊤ (time T)

theorem derivativeB_congr (he : u =ᵐ[slab T] v) :
    derivativeB C a T u = derivativeB C a T v :=
  tsum_congr fun k => eLpNorm_congr_ae
    ((slice_congr he).mono fun _ h => congrArg (blockD C a k) h)

theorem derivativeB_eq (u : ℝ × X → E) :
    derivativeB C a T u =
      ∑' k, eLpNorm (fun t => realBlock C k (derivative a (slice volume u t))) ⊤ (time T) := by
  simp only [derivativeB,block_derivative]

end Curvature.Sharp.Euclidean
