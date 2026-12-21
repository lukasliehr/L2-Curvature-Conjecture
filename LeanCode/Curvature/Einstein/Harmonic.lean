import Curvature.Einstein.Reduced

/-!
# The scalar wave operator on the four coordinate functions

Lemma 27.11 (`st:einstein-a:harmonic`). No second derivative of the
metric is used. Vanishing of the four contracted Christoffel symbols
is equivalent to vanishing of the lower gauge components.
-/

open Filter Module Set Matrix
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein

open Sobolev (axis)

def scalarWave (g : X → Sym 4) (f : X → ℝ) (x : X) : ℝ :=
  ∑ a, ∑ b, (g x).val⁻¹ a b * (fderiv ℝ (fun y => fderiv ℝ f y (axis b)) x (axis a) -
    ∑ k, christoffel (g x) (jet g x) k a b * fderiv ℝ f x (axis k))

def coordinate (k : Fin 4) (x : X) : ℝ := x k

theorem coordinate_derivative (k i : Fin 4) (x : X) :
    fderiv ℝ (coordinate k) x (axis i) = if i = k then 1 else 0 := by
  change fderiv ℝ (EuclideanSpace.proj k : X →L[ℝ] ℝ) x (axis i) = _
  rw [ContinuousLinearMap.fderiv]
  simp [axis,eq_comm]

theorem wave_coordinate (g : X → Sym 4) (x : X) (k : Fin 4) :
    scalarWave g (coordinate k) x =
      -∑ a, ∑ b, (g x).val⁻¹ a b * christoffel (g x) (jet g x) k a b := by
  simp [scalarWave,coordinate_derivative,mul_ite,Finset.sum_neg_distrib]

variable {g : X → Sym 4} {x : X}

theorem gauge_wave_coordinate (hx : g x ∈ regular) (i : Fin 4) :
    C g i x = -∑ k, (g x).val i k * scalarWave g (coordinate k) x := by
  simp only [C,gauge_contraction hx,wave_coordinate,mul_neg,Finset.sum_neg_distrib,neg_neg]

theorem harmonic_iff (hx : g x ∈ regular) :
    (∀ i, C g i x = 0) ↔ ∀ k, scalarWave g (coordinate k) x = 0 := by
  let w := fun k => scalarWave g (coordinate k) x
  constructor
  · intro h
    have hw : (g x).val *ᵥ w = 0 := by
      funext i
      have he := (gauge_wave_coordinate hx i).symm.trans (h i)
      exact neg_eq_zero.mp he
    have hi := congrArg (fun v => (g x).val⁻¹ *ᵥ v) hw
    simp only [mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_ne_zero hx)),
      one_mulVec,mulVec_zero] at hi
    exact fun k => congrFun hi k
  · intro h i
    simp [gauge_wave_coordinate hx,h]

theorem harmonic_coordinates {D : Set X} (hd : MapsTo g D regular) (hx : x ∈ D) :
    (∀ i, C g i x = (∑ a, ∑ b, (g x).val⁻¹ a b * (jet g x a).val b i) -
      (1/2:ℝ) * ∑ a, ∑ b, (g x).val⁻¹ a b * (jet g x i).val a b) ∧
    (∀ k, scalarWave g (coordinate k) x =
      -∑ a, ∑ b, (g x).val⁻¹ a b * christoffel (g x) (jet g x) k a b) ∧
    (∀ i, C g i x = -∑ k, (g x).val i k * scalarWave g (coordinate k) x) ∧
    ((∀ i, C g i x = 0) ↔ ∀ k, scalarWave g (coordinate k) x = 0) :=
  ⟨gauge_formula _ _,wave_coordinate _ _,gauge_wave_coordinate (hd hx),harmonic_iff (hd hx)⟩

end Curvature.Einstein
