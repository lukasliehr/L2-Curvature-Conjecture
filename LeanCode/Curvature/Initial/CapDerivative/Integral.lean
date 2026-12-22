import Curvature.Initial.CapFactor.Restriction

/-!
# Directional amplitude actions in Cartesian coordinates

The derivative is evaluated at a single point before summing
the three transformed entries. Constant coefficients therefore
pass through the integral. The representative and the unitary
prefactor are identical to those of the polar cap operator.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CapFactor
open Angular (Sphere Space)
open CapArea (Plane Frame frame)
open StructuredSymbol (Pair Symbol S1 S2 S3 weighted)
open DiagonalCaps (Geometry Caps Side)
open Differentiate (unit radial normalization)
open Inversion (Amplitude Seed)
open RicciCoordinates (Mat form)
open CapTests (Z q Transverse NormalHessian)
open CapIncrements (omega Y incrementCost)
open Sobolev (axis classicalGradient)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

variable {P : Pair} {s t : Side P.caps} {b : Symbol P.G.R₀}
    {D E K Cco cT : ℝ} {A : Mat 3}

open Differentiate (integrand T)

theorem combination {p : Seed} {m : Amplitude} {a : Fin 3 → Amplitude}
    {f : Space → ℂ} {R : ℝ} (hp : Measurable p)
    (ha : ∀ i, Continuous (a i)) (hf : MemLp f 2 volume)
    (hs : ∀ᵐ ξ ∂volume, R < ‖ξ‖ → f ξ = 0) (x : Space) (c : Fin 3 → ℂ)
    (he : ∀ w, m (x,w) = ∑ i, c i * a i (x,w)) :
    T p m f x = ∑ i, c i * T p (a i) f x := by
  have hh : integrand p m f x = fun ξ => ∑ i, c i * integrand p (a i) f x ξ := by
    funext ξ
    by_cases hξ : ξ = 0
    · simp [integrand,hξ]
    simp only [integrand,if_neg hξ,he,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hi (i : Fin 3) : Integrable (integrand p (a i) f x) volume :=
    Differentiate.integrable hp (ha i) hf hs x
  simp only [T,hh,integral_finsetSum _ (fun i _ => (hi i).const_mul (c i)),
    integral_const_mul,Finset.smul_sum,mul_smul_comm]

theorem combine_both {p : Seed} {a b : Fin 3 → Amplitude}
    {f : Space → ℂ} {R : ℝ} (hp : Measurable p)
    (ha : ∀ i, Continuous (a i)) (hb : ∀ i, Continuous (b i)) (hf : MemLp f 2 volume)
    (hs : ∀ᵐ ξ ∂volume, R < ‖ξ‖ → f ξ = 0) (x : Space)
    (c d : Fin 3 → ℂ) (z : ℂ)
    (he : ∀ w, (∑ i, c i * a i (x,w)) = z * ∑ i, d i * b i (x,w)) :
    (∑ i, c i * T p (a i) f x) = z * ∑ i, d i * T p (b i) f x := by
  let m : Amplitude := fun q => ∑ i, c i * a i q
  rw [← combination (m := m) hp ha hf hs x c (fun _ => rfl)]
  have he' (w : Sphere) : m (x,w) = ∑ i, (z * d i) * b i (x,w) := by
    refine (he w).trans ?_
    simp only [Finset.mul_sum,mul_assoc]
  rw [combination (m := m) hp hb hf hs x (fun i => z * d i) he',Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc ..

end Curvature.Initial.CapFactor
