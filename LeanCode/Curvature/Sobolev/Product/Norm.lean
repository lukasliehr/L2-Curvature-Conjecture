import Curvature.Sobolev.RealOperators
import Curvature.Sobolev.RealSobolev
import Curvature.Sobolev.Compatibility

/-!
# The exact one-letter decomposition of the inhomogeneous norm

In `sc:fourier:product`, peel off one letter from the ordered
derivative list, retaining the identity letter. The decomposition
is isometric for all integer orders, with arbitrary finite real
inner-product targets.
-/

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal Real Topology InnerProductSpace SchwartzMap LineDeriv BoundedContinuousFunction
noncomputable section

namespace Curvature.Sobolev.Product

abbrev X := Domain 2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def jet (u : 𝓢(X,E)) : Option (Fin 2) → 𝓢(X,E)
  | none => u
  | some i => ∂_{axis i} u

def size (k : ℕ) (u : 𝓢(X,E)) := ‖Hs.ofRealSchwartz (k : ℝ) u‖

theorem size_nonneg (k : ℕ) (u : 𝓢(X,E)) : 0 ≤ size k u := norm_nonneg _

theorem size_mono {k l : ℕ} (h : k ≤ l) (u : 𝓢(X,E)) : size k u ≤ size l u :=
  Hs.norm_ofSchwartz_mono (Nat.cast_le.mpr h) (Hs.complexify u)

theorem size_zero (u : 𝓢(X,E)) : size 0 u = (eLpNorm u 2 volume).toReal := by
  rw [size,Nat.cast_zero,← (Hs.realZeroEquiv 2 E).norm_map]
  change ‖Hs.realPhysical le_rfl (Hs.ofRealSchwartz 0 u)‖ = _
  rw [Hs.realPhysical_ofSchwartz,SchwartzMap.norm_toLp]

theorem complexify_deriv (u : 𝓢(X,E)) (i : Fin 2) :
    Hs.complexify (jet u (some i)) = ∂_{axis i} (Hs.complexify u) := by
  ext x : 1
  change Complexified.embed (∂_{axis i} u x) = _
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,SchwartzMap.lineDerivOp_apply_eq_fderiv]
  let L := (Complexified.embed (E := E)).toContinuousLinearMap
  change L (fderiv ℝ u x (axis i)) = fderiv ℝ (L ∘ u) x (axis i)
  rw [(L.hasFDerivAt.comp x u.differentiableAt.hasFDerivAt).fderiv]
  rfl

theorem fourier_jet (u : 𝓢(X,E)) (ξ : X) :
    ∑ i, ‖𝓕 (Hs.complexify (jet u i)) ξ‖^2 =
      weight ξ ^ 2 * ‖𝓕 (Hs.complexify u) ξ‖^2 := by
  rw [Fintype.sum_option,← mul_pow,← Real.norm_of_nonneg (weight_pos ξ).le,← norm_smul,
    first_order_weight_sq]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [complexify_deriv]
  exact congrArg (fun x => ‖x‖^2) (schwartz_derivative (Hs.complexify u) i ξ)

theorem size_succ_sq (k : ℕ) (u : 𝓢(X,E)) :
    size (k+1) u ^ 2 = ∑ i, size k (jet u i)^2 := by
  simp only [size,Hs.norm_ofRealSchwartz_sq]
  rw [← integral_finsetSum _ (fun i _ =>
    Hs.integrable_norm_sq_ofSchwartz k (Hs.complexify (jet u i)))]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  dsimp only
  rw [← Finset.mul_sum,fourier_jet,← mul_assoc,← Real.rpow_two (weight ξ),
    ← Real.rpow_add (weight_pos ξ),Nat.cast_add,Nat.cast_one]
  ring_nf

abbrev Rows := EuclideanSpace ℝ (Option (Fin 2))

def row (k : ℕ) (u : 𝓢(X,E)) : Rows :=
  WithLp.toLp 2 fun i => size k (jet u i)

theorem row_norm (k : ℕ) (u : 𝓢(X,E)) : ‖row k u‖ = size (k+1) u := by
  apply (sq_eq_sq₀ (norm_nonneg _) (size_nonneg _ _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,size_succ_sq]
  rfl

end Curvature.Sobolev.Product
