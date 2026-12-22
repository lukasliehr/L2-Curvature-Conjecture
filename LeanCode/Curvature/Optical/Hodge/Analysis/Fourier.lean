import Curvature.Optical.Hodge.Analysis.Frame
import Curvature.Sharp.Euclidean
import Curvature.Sobolev.VectorDistribution

/-!
# Euclidean lists and distributional derivatives

Definition 76.1 (`st:hodge:setting`), parts (7) and (8). Retain
the common Fourier cutoff and the Euclidean norms `Sharp.besov`,
`Sharp.P`, `Sharp.B`, their real versions and `Sharp.Euclidean.M`.
A differentiated block is defined even when the spatial derivative
of the original slice only belongs to H⁻¹.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal ContDiff Topology InnerProductSpace Real SchwartzMap LineDeriv
noncomputable section

namespace Curvature.Optical.Hodge.Euclidean
open Sharp (X Cutoff)
open Sharp.Frame (Word)
open Sharp.Euclidean (waveNumber differentiated differentiated_symbol)
open Sobolev (L2Class Hs axis)

variable {r : ℕ} (a : ℝ) (C : Cutoff)

abbrev RealSpace (a : ℝ) (r : ℕ) := Hs.realSpace a 2 (Components ℝ r)
abbrev ComplexSpace (a : ℝ) (r : ℕ) := Hs a 2 (Components ℂ r)

theorem real_components (f : RealSpace a r) :
    ‖f‖ₑ ^ 2 = ∑ i, ‖Sharp.coordinateH (Sharp.complexBasis (EuclideanSpace.basisFun (Word r) ℝ))
      i a f.val‖ₑ ^ 2 :=
  Sharp.Euclidean.coordinate_size _ _

theorem complex_components (f : ComplexSpace a r) :
    ‖f‖ₑ ^ 2 = ∑ i, ‖Sharp.coordinateH (EuclideanSpace.basisFun (Word r) ℂ) i a f‖ₑ ^ 2 :=
  Sharp.coordinateH_sq _ _

theorem complex_action (f : ComplexSpace a r) (φ : 𝓢(X,ℂ)) :
    Integrable (fun ξ => 𝓕 φ (-ξ) • f.frequency ξ) volume ∧
    Hs.action a f φ = ∫ ξ, 𝓕 φ (-ξ) • f.frequency ξ :=
  ⟨Hs.integrable_action _ _,Hs.action_integral _ _⟩

theorem real_distribution (r : ℕ) :
    Function.Injective (Sobolev.VectorDistribution.realInjection (d := 2) (E := Components ℝ r) a) :=
  Sobolev.VectorDistribution.realInjection_injective a

theorem complex_distribution (r : ℕ) :
    Function.Injective (Sobolev.VectorDistribution.complexInjection (d := 2) (E := Components ℂ r) a) :=
  Sobolev.VectorDistribution.complexInjection_injective a

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

def blockD (i : Fin 2) (j : ℕ) : L2Class 2 V →L[ℂ] L2Class 2 V :=
  (differentiated_symbol C i j).operator V

theorem blockD_fourier (i : Fin 2) (j : ℕ) (u : L2Class 2 V) :
    (𝓕 (blockD C i j u) : L2Class 2 V) =ᵐ[volume]
      fun ξ => (2 * π * Complex.I * ξ i * (Sharp.p C j ξ : ℂ)) • (𝓕 u : L2Class 2 V) ξ :=
  (differentiated_symbol C i j).operator_fourier u

theorem blockD_weak (i : Fin 2) (j : ℕ) (u : L2Class 2 V) :
    Sobolev.HasWeakDeriv volume ⊤ [axis i] (Sharp.project C j u) (blockD C i j u) := by
  rw [Sobolev.weak_coordinate_fourier]
  refine (blockD_fourier C i j u).trans ?_
  filter_upwards [Sharp.project_fourier C j u] with ξ hξ
  rw [hξ,mul_smul,mul_smul,Complex.coe_smul,Complex.coe_smul]

theorem derivative_distribution (i : Fin 2) (u : L2Class 2 V) :
    ∃ d : Hs (-1) 2 V,
      (∀ φ : 𝓢(X,ℂ), Hs.action (-1) d φ = -(∫ x, (∂_{axis i} φ) x • u x)) ∧
      ∀ j, Sharp.block C j d = blockD C i j u := by
  let f := (Hs.zeroEquiv 2 V).symm u
  have he : Hs.physical le_rfl f = u := by rw [Hs.physical_zero]; exact (Hs.zeroEquiv 2 V).apply_symm_apply _
  have hf : f.frequency =ᵐ[volume] (𝓕 u : L2Class 2 V) := by
    have H := Hs.fourier_physical le_rfl f
    rw [he] at H
    exact H.symm
  have hd : ∃ d : Hs (-1) 2 V, d.frequency =ᵐ[volume] fun ξ => waveNumber i ξ • (𝓕 u : L2Class 2 V) ξ := by
    let α : Sobolev.MultiIndex 2 := Pi.single i 1
    have ha : (0 : ℝ) - ((∑ j, α j : ℕ) : ℝ) = -1 := by simp [α]
    rw [← ha]
    refine ⟨Hs.partialClass α f, (Hs.frequency_partialClass α f).trans ?_⟩
    filter_upwards [hf] with ξ hξ
    rw [Hs.derivativeFrequency, hξ, show Sobolev.multiSymbol α ξ = _ from
      Sharp.Euclidean.single_symbol i ξ]
  obtain ⟨d,hd⟩ := hd
  refine ⟨d,?_,?_⟩
  · intro φ
    have hh := Hs.action_physical le_rfl f (∂_{axis i} φ)
    rw [he] at hh
    rw [← hh,Hs.action_of_representative _ hd,Hs.action_of_representative _ hf, ← integral_neg]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    dsimp only
    rw [axis,Sobolev.schwartz_derivative φ i (-ξ)]
    simp only [waveNumber,PiLp.neg_apply,Complex.real_smul,Complex.ofReal_neg,smul_eq_mul,
      ← mul_smul,← neg_smul]
    congr 1
    ring
  intro j
  apply (Lp.fourierTransformₗᵢ X V).injective
  apply Lp.ext
  refine (Sharp.block_fourier C j d).trans (EventuallyEq.trans ?_ (blockD_fourier C i j u).symm)
  filter_upwards [hd] with ξ hξ
  rw [hξ,mul_smul,Complex.coe_smul,smul_comm]
  rfl

def derivativeB (s : ℝ) (i : Fin 2) (u : ℝ × X → V) : ℝ≥0∞ :=
  ∑' j, eLpNorm (fun t => blockD C i j (Fourier.ProductL2.slice volume u t)) ⊤ (Sharp.time s)

end Curvature.Optical.Hodge.Euclidean
