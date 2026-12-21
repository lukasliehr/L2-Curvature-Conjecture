import Curvature.Initial.ForcedStrip.Leaf.Estimates.Classes
import Curvature.Initial.ForcedStrip.Norms.Fourier

/-!
# Multiplication of horizontal distributions

In item (P) of `st:initial-angular:setting`, a fixed smooth
coefficient acts by multiplication against compact tests in the
horizontal chart. This definition applies equally to negative
orders. The compact test identity determines at most one class.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Initial.ForcedStrip.Leaf
open Parabolic.Graph (Plane)
open Sobolev.VectorDistribution (complexInjection complexInjection_injective)
open Norms (Horizontal)

abbrev CompactTest := Sobolev.VectorDistribution.Test 2 ℂ

variable {ι : Type*} [Fintype ι] {b c : ℝ}

/-- Coefficients indexed by the input slots of one output component.
Here the complex distribution pairing is bilinear, without conjugation. -/
def Acts (a : ι → Plane → ℂ) (u : Row ι b) (v : Horizontal c) : Prop :=
  ∀ φ : CompactTest, ∃ ψ : ι → CompactTest,
    (∀ i y, ψ i y = φ y * a i y) ∧
    (complexInjection c v).val φ = ∑ i, (complexInjection b (u i)).val (ψ i)

theorem Acts.unique {a : ι → Plane → ℂ} {u : Row ι b} {v z : Horizontal c}
    (hv : Acts a u v) (hz : Acts a u z) : v = z := by
  apply complexInjection_injective c
  apply Subtype.ext
  funext φ
  obtain ⟨ψ,hψ,h⟩ := hv φ
  obtain ⟨χ,hχ,h'⟩ := hz φ
  have he : ψ = χ := by
    funext i
    ext y
    rw [hψ,hχ]
  rw [h,h',he]

/-- Row-wise representation of a smooth complex tensor on the plane.
Real Cartesian rows are included by the canonical scalar embedding. -/
def Charts (f : ι → Plane → ℂ) (u : Row ι b) : Prop :=
  (∀ i, ContDiff ℝ ∞ (f i)) ∧ ∀ i, Norms.Represents (f i) (u i)

omit [Fintype ι] in
theorem Charts.unique {f : ι → Plane → ℂ} {u v : Row ι b} (hu : Charts f u)
    (hv : Charts f v) : u = v :=
  funext fun i => (hu.2 i).unique (hv.2 i)

theorem Acts.agrees {a : ι → Plane → ℂ} {u : Row ι b}
    {f : ι → Plane → ℂ} {v : Horizontal c} (hv : Acts a u v) (hu : Charts f u)
    (ha : ∀ i, Continuous (a i)) :
    Norms.Represents (fun y => ∑ i, a i y * f i y) v := by
  have hL : LocallyIntegrable (fun y => ∑ i, a i y * f i y) volume :=
    (continuous_finsetSum _ fun i _ => (ha i).mul (hu.1 i).continuous).locallyIntegrable
  refine ⟨hL,?_⟩
  apply Subtype.ext
  funext φ
  obtain ⟨ψ,hψ,h⟩ := hv φ
  rw [h,Sobolev.VectorDistribution.L1Loc.injection_ofFunction]
  have hi (i) (_ : i ∈ Finset.univ) : Integrable (fun y => ψ i y * f i y) volume :=
    ((ψ i).contDiff.continuous.mul (hu.1 i).continuous).integrable_of_hasCompactSupport
      (ψ i).hasCompactSupport.mul_right
  have he (i) : (complexInjection b (u i)).val (ψ i) = ∫ y, ψ i y * f i y :=
    (hu.2 i).action _
  simp_rw [he]
  rw [← integral_finsetSum _ hi]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  change ∑ i, ψ i y * f i y = φ y * ∑ i, a i y * f i y
  simp only [hψ,mul_assoc,Finset.mul_sum]

end Curvature.Initial.ForcedStrip.Leaf
