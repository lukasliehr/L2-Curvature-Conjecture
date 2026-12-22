import Curvature.Optical.Massive.Graph.Model
import Curvature.Optical.Massive.Graph.Neumann
import Curvature.Optical.Massive.Flat

/-!
# Small perturbations of the flat Fourier shifts

For `st:fd110-1:graph`, one common bound on the two perturbations
gives inverse norm at most two at both orders and for both signs.
The equations hold in the common vector distribution space.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Graph

open Sharp (X)
open Sobolev (L2Class Hs)
open Sobolev.VectorDistribution

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]
    {C₀ h η C : ℝ} {D : Block W} {P : Small C₀ h η}

namespace Inputs

variable {a : ℝ} {ha : a = 0 ∨ a = -(1/2)} (I : Inputs D P C ha)
include I

theorem derivative : Nonempty (Derivative D P a (a+1) C) := by
  choose G hg he using I.gradient
  exact ⟨order_nonneg ha,G,hg,he⟩

theorem shifted (hd : D.Clifford) (hc : C*(h+η) ≤ 1/2) {l : ℝ} (hl : l = 1 ∨ l = -1) :
    Nonempty (Shifted D P a (a+1) (Complex.I * l)) := by
  obtain ⟨T,ht,he⟩ := I.perturbation
  obtain ⟨e,hs,hi,hf⟩ := neumann_half (Flat.shift hd a hl) T (ht.trans hc)
  refine ⟨order_nonneg ha,e,hf,hi,fun u => ?_⟩
  rw [hs,map_add,Flat.shift_dist hd a hl u _ (physical_as (order_nonneg ha) u),
    physical_as (order_nonneg ha),he]
  abel

theorem both (hd : D.Clifford) (hc : C*(h+η) ≤ 1/2) :
    Nonempty (Shifted D P a (a+1) Complex.I) ∧ Nonempty (Shifted D P a (a+1) (-Complex.I)) := by
  refine ⟨?_,?_⟩
  · simpa only [Complex.ofReal_one,mul_one] using I.shifted hd hc (Or.inl rfl)
  · simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg,mul_one] using
      I.shifted hd hc (Or.inr rfl)

end Inputs

theorem models (hd : D.Clifford) (hc : C*(h+η) ≤ 1/2)
    (I : ∀ {a : ℝ} (ha : a = 0 ∨ a = -(1/2)), Inputs D P C ha) :
    Nonempty (Models D P C) := by
  have I₀ := I (a := 0) (Or.inl rfl)
  have I₁ := I (a := -(1/2)) (Or.inr rfl)
  have he : -(1/2 : ℝ) + 1 = 1/2 := by norm_num
  have h₀ := I₀.both hd hc
  have h₁ := I₁.both hd hc
  have d₀ := I₀.derivative
  have d₁ := I₁.derivative
  rw [zero_add] at h₀ d₀
  rw [he] at h₁ d₁
  exact ⟨h₀.1.some,h₀.2.some,h₁.1.some,h₁.2.some,d₀.some,d₁.some⟩

end Curvature.Optical.Massive.Graph
