import Curvature.Sharp.PlaneAction.Adjoint
import Curvature.Sharp.PlaneAction.Coordinates

/-!
# Fourier action on plane lists

Lemma 23.4 (`st:fg025-1:plane-action`). Coordinate projections act
on every order, commute with the symbol map and recover each
orthonormal component of both Fourier transforms. The adjoints and
real restrictions are in `Symbol.adjoint` and `Symbol.adjoint_real`.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate SchwartzMap
noncomputable section

namespace Curvature.Sharp

open Sobolev (Domain L2Class Hs weight Complexified)

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (b : OrthonormalBasis ι ℂ E) (i : ι) {s : ℝ}

def coordinateH (s : ℝ) : H s E →L[ℂ] H s ℂ :=
  (Hs.store s 2 ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    coordinateLp b i ∘L (Hs.store s 2 E).toContinuousLinearEquiv.toContinuousLinearMap

theorem coordinateH_frequency (u : H s E) :
    (coordinateH b i s u).frequency =ᵐ[volume] fun ξ => b.repr (u.frequency ξ) i := by
  filter_upwards [coordinateLp_apply b i u.stored] with ξ hξ
  change weight ξ ^ (-s) • (coordinateLp b i u.stored) ξ =
    b.repr (weight ξ ^ (-s) • u.stored ξ) i
  rw [hξ,← Complex.coe_smul,← Complex.coe_smul,map_smul,PiLp.smul_apply]

theorem coordinateH_norm (u : H s E) : ‖coordinateH b i s u‖ ≤ ‖u‖ :=
  coordinateLp_norm b i u.stored

theorem coordinateH_sq (u : H s E) :
    ‖u‖ₑ ^ 2 = ∑ j, ‖coordinateH b j s u‖ₑ ^ 2 := by
  rw [← hSize_frequency u,hSize_sq b s u.frequency (Hs.measurable_frequency u)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hSize_frequency, hSize_congr _ (coordinateH_frequency b j u)]

variable [CompleteSpace E]

theorem coordinateH_schwartz (s : ℝ) (φ : 𝓢(X,E)) :
    coordinateH b i s (Hs.ofSchwartz s φ) =
      Hs.ofSchwartz s (SchwartzMap.postcompCLM (coord b i) φ) := by
  refine Hs.frequency_ext ((coordinateH_frequency b i _).trans
    (EventuallyEq.trans ?_ (Hs.frequency_ofSchwartz _ _).symm))
  filter_upwards [Hs.frequency_ofSchwartz s φ] with ξ hξ
  rw [hξ]
  exact (schwartz_coord b i φ ξ).symm

theorem coordinateH_unique (L : H s E →L[ℂ] H s ℂ)
    (h : ∀ φ : 𝓢(X,E), L (Hs.ofSchwartz s φ) =
      Hs.ofSchwartz s (SchwartzMap.postcompCLM (coord b i) φ)) :
    L = coordinateH b i s :=
  DFunLike.coe_injective ((Hs.dense_ofSchwartz s).equalizer L.continuous
    (coordinateH b i s).continuous (funext fun φ => (h φ).trans (coordinateH_schwartz b i s φ).symm))

theorem Symbol.coordinate {m : X → ℂ} (h : Symbol s m) (u : H s E) :
    coordinateLp b i (h.apply E u) = h.apply ℂ (coordinateH b i s u) := by
  apply (Lp.fourierTransformₗᵢ X ℂ).injective
  change 𝓕 (coordinateLp b i (h.apply E u)) = 𝓕 (h.apply ℂ (coordinateH b i s u))
  rw [coordinate_fourier]
  refine Lp.ext ((coordinateLp_apply b i _).trans (EventuallyEq.trans ?_ (h.fourier _).symm))
  filter_upwards [h.fourier u,coordinateH_frequency b i u] with ξ hu hi
  rw [hu,hi,map_smul,PiLp.smul_apply]

end Curvature.Sharp
