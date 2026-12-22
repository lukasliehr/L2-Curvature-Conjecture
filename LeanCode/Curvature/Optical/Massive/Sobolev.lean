import Curvature.Optical.Massive.Sobolev.Restricted
import Curvature.Optical.Massive.Leaf

/-!
# Component comparison through order one

Lemma `st:ff110-1:sobolev`. The two pivot maps are bounded at each
order. Their bounds are fixed by the ambient orders and the comparison
constant, before choosing a leaf or parallel subbundle. The range in
the real Fourier space is characterized by the pointwise fibre constraint.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive

open Sharp.Frame (Leaf)
open scoped Sharp.Frame.Leaf
open Sobolev (L2Class Hs)
open Sharp.Euclidean (realSize)
attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 180000

variable {ι : Type*} [Fintype ι] {K s : ℝ} {p q : ι → ℕ} {L : Leaf K}

/-- Quadratic interpolation between a pair of fixed graph and pivot spaces. -/
def Sums.fixedSize {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℝ (H i)] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Q : PiLp 2 H →L[ℝ] PiLp 2 H} {P : Submodule ℝ Y}
    (i : Sums.fixed Q →L[ℝ] P) (hi : Function.Injective i) (s : ℝ) (x : P) :=
  (Curvature.Interpolation.inclusion i.toLinearMap hi).size s x

namespace Projection
variable (R : Projection L p q)

theorem size_zero (x : R.Pivot) : R.size 0 x = ‖x‖ₑ :=
  Sums.fixed_zero (Q := R.onGraph) (P := R.Pivot) R.iota R.iota_injective x

theorem size_one (u : R.Domain) : R.size 1 (R.iota u) = ‖u‖ₑ :=
  Sums.fixed_one (Q := R.onGraph) (P := R.Pivot) R.iota R.iota_injective u

theorem size_interior (hs : s ∈ Ioo (0:ℝ) 1) (x : R.Pivot) :
    R.size s x = Sums.fixedSize (Q := R.onGraph) (P := R.Pivot) R.iota R.iota_injective s x :=
  Sums.fixed_interior (Q := R.onGraph) (P := R.Pivot) R.iota R.iota_injective hs x

theorem finite_iff (hs : s ∈ Icc (0:ℝ) 1) (x : R.Pivot) :
    R.size s x < ⊤ ↔ R.forward x ∈ Set.range (Hs.realPhysical hs.1) := by
  rw [← Sums.size_finite_iff]
  constructor
  · intro hx
    exact (R.forward_size hs x).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx)
  · intro hx
    exact (congrArg (R.size s) (R.back_forward x)).symm.trans_lt
      ((R.back_size hs _).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx))

theorem identification (hs : s ∈ Icc (0:ℝ) 1) :
    R.forward '' {x | R.size s x < ⊤} =
      {v | v ∈ Set.range (Hs.realPhysical hs.1) ∧ ∀ᵐ z ∂volume, R.P z (v z) = v z} := by
  ext v
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(R.finite_iff hs x).mp hx,R.forward_fixed x⟩
  · rintro ⟨hv,he⟩
    obtain ⟨x,rfl⟩ := (R.fixed_iff _).mpr he
    exact ⟨x,(R.finite_iff hs x).mpr hv,rfl⟩

end Projection

theorem sobolev {C₀ h η : ℝ} (D : Small C₀ h η) (R : Projection D.leaf p q)
    (hs : s ∈ Icc (0:ℝ) 1) :
    1 ≤ bound (4*C₀) p q s ∧
    (∀ x : R.Pivot, realSize s (R.forward x) ≤ ENNReal.ofReal (bound (4*C₀) p q s) * R.size s x) ∧
    (∀ v, R.size s (R.back v) ≤ ENNReal.ofReal (bound (4*C₀) p q s) * realSize s v) ∧
    (∀ x, R.back (R.forward x) = x) ∧
    (∀ v, ⇑(R.forward (R.back v)) =ᵐ[volume] fun z => R.P z (v z)) ∧
    R.forward '' {x | R.size s x < ⊤} =
      {v | v ∈ Set.range (Hs.realPhysical hs.1) ∧ ∀ᵐ z ∂volume, R.P z (v z) = v z} :=
  ⟨bound_ge,R.forward_size hs,R.back_size hs,R.back_forward,R.forward_back,R.identification hs⟩

end Curvature.Optical.Massive
