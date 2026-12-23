import Curvature.Connection.Temporal.LeafEquation
import Curvature.Connection.Temporal.ProductEntries
import Curvature.Elliptic.ScalarChart.Classical

/-!
# Coordinate derivatives of scalar fields on a slab

For `st:connection:temporal-norms:continuity`. All entries of the proposition are real functions on
a domain that contains the slices of a compact time interval. The derivatives are taken within the
domain, so they cover the closed slab and the germ along a single slice. The product rule and the
commutation of derivatives hold at every point of the domain, and the spatial derivatives of a slice
are the slices of the spatial derivatives.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Connection.Temporal.Continuity

open Harmonic (X)
open Bel (ChartSmooth)
open Optical.NormalData (Event)
open Sobolev (axis classicalGradient)

/-- A compact time interval with a coordinate domain that contains all its slices. -/
structure Slab where
  a : ℝ
  b : ℝ
  Ω : Set Event
  le : a ≤ b
  mem : ∀ s ∈ Icc a b, ∀ x : X, (s,x) ∈ Ω
  unique : UniqueDiffOn ℝ Ω
  closure : Ω ⊆ closure (interior Ω)

namespace Slab

variable (S : Slab) {f h : Event → ℝ} {v w : Event}

/-- The time interval. -/
def J : Set ℝ := Icc S.a S.b

theorem compact : IsCompact S.J := isCompact_Icc

/-- The derivative in a constant direction, taken within the domain. -/
def der (v : Event) (f : Event → ℝ) (z : Event) : ℝ := fderivWithin ℝ f S.Ω z v

/-- The time derivative. -/
abbrev dt : (Event → ℝ) → Event → ℝ := S.der ((1:ℝ),(0:X))

/-- The spatial partial derivatives. -/
abbrev dx (γ : Fin 3) : (Event → ℝ) → Event → ℝ := S.der ((0:ℝ),(axis γ : X))

variable {S}

theorem der_smooth (hf : ChartSmooth S.Ω f) : ChartSmooth S.Ω (S.der v f) :=
  hf.along S.unique (.const v)

theorem der_congr (he : EqOn f h S.Ω) : EqOn (S.der v f) (S.der v h) S.Ω := fun _ hz =>
  congrArg (fun L : Event →L[ℝ] ℝ => L v) (fderivWithin_congr he (he hz))

theorem der_const (c : ℝ) : S.der v (fun _ => c) = fun _ => 0 := funext fun _ => by
  rw [der,fderivWithin_fun_const]
  rfl

theorem der_mul (hf : ChartSmooth S.Ω f) (hh : ChartSmooth S.Ω h) :
    EqOn (S.der v fun z => f z * h z) (fun z => S.der v f z * h z + f z * S.der v h z) S.Ω := by
  intro z hz
  have hd : HasFDerivWithinAt (fun y => f y * h y)
      (f z • fderivWithin ℝ h S.Ω z + h z • fderivWithin ℝ f S.Ω z) S.Ω z :=
    (hf.has hz).mul (hh.has hz)
  change fderivWithin ℝ (fun y => f y * h y) S.Ω z v = _
  rw [hd.fderivWithin (S.unique z hz)]
  change f z * fderivWithin ℝ h S.Ω z v + h z * fderivWithin ℝ f S.Ω z v =
    fderivWithin ℝ f S.Ω z v * h z + f z * fderivWithin ℝ h S.Ω z v
  ring

theorem der_add (hf : ChartSmooth S.Ω f) (hh : ChartSmooth S.Ω h) :
    EqOn (S.der v fun z => f z + h z) (fun z => S.der v f z + S.der v h z) S.Ω := by
  intro z hz
  have hd : HasFDerivWithinAt (fun y => f y + h y)
      (fderivWithin ℝ f S.Ω z + fderivWithin ℝ h S.Ω z) S.Ω z := (hf.has hz).add (hh.has hz)
  change fderivWithin ℝ (fun y => f y + h y) S.Ω z v = _
  rw [hd.fderivWithin (S.unique z hz)]
  rfl

theorem der_const_mul (c : ℝ) (hf : ChartSmooth S.Ω f) :
    EqOn (S.der v fun z => c * f z) (fun z => c * S.der v f z) S.Ω := by
  intro z hz
  refine (der_mul (.const c) hf hz).trans ?_
  dsimp only
  rw [der_const,zero_mul,zero_add]

theorem der_sum {ι : Type*} (s : Finset ι) {F : ι → Event → ℝ}
    (hF : ∀ i ∈ s, ChartSmooth S.Ω (F i)) :
    EqOn (S.der v fun z => ∑ i ∈ s, F i z) (fun z => ∑ i ∈ s, S.der v (F i) z) S.Ω := by
  intro z hz
  have hd : HasFDerivWithinAt (fun y => ∑ i ∈ s, F i y)
      (∑ i ∈ s, fderivWithin ℝ (F i) S.Ω z) S.Ω z :=
    HasFDerivWithinAt.fun_sum fun i hi => (hF i hi).has hz
  change fderivWithin ℝ (fun y => ∑ i ∈ s, F i y) S.Ω z v = _
  rw [hd.fderivWithin (S.unique z hz),_root_.sum_apply]
  rfl

/-- Derivatives in constant directions commute, also at the caps. -/
theorem der_comm (hf : ChartSmooth S.Ω f) :
    EqOn (S.der v (S.der w f)) (S.der w (S.der v f)) S.Ω := fun _ hz =>
  mixed_deriv hf S.unique hz (S.closure hz) w v

/-- The derivative in a combination of the coordinate directions. -/
theorem der_combine (c : X) (z : Event) :
    fderivWithin ℝ f S.Ω z ((0:ℝ),c) = ∑ γ, c γ * S.dx γ f z := by
  have h := congrArg (fun y : X => fderivWithin ℝ f S.Ω z ((0:ℝ),y))
    (Sobolev.sum_coord_axis c).symm
  refine h.trans ?_
  have hl (y : X) : fderivWithin ℝ f S.Ω z ((0:ℝ),y) =
    ((fderivWithin ℝ f S.Ω z).comp (ContinuousLinearMap.inr ℝ ℝ X)) y := rfl
  simp only [hl,map_sum,map_smul,smul_eq_mul]
  rfl

section Slices

variable {s : ℝ} (hs : s ∈ S.J)
include hs

theorem slice_smooth (hf : ChartSmooth S.Ω f) : ContDiff ℝ ∞ fun x : X => f (s,x) :=
  leaf_smooth hf (S.mem s hs)

theorem slice_measurable (hf : ChartSmooth S.Ω f) : Measurable fun x : X => f (s,x) :=
  (slice_smooth hs hf).continuous.measurable

theorem slice_part (hf : ChartSmooth S.Ω f) (γ : Fin 3) :
    (fun x : X => fderiv ℝ (fun y => f (s,y)) x (axis γ)) = fun x => S.dx γ f (s,x) :=
  funext fun x => space_eq hf (S.mem s hs) x (axis γ)

theorem slice_gradient (hf : ChartSmooth S.Ω f) (x : X) (γ : Fin 3) :
    classicalGradient (fun y => f (s,y)) x γ = S.dx γ f (s,x) :=
  space_eq hf (S.mem s hs) x (axis γ)

theorem slice_hessian (hf : ChartSmooth S.Ω f) (x : X) (α β : Fin 3) :
    classicalGradient (classicalGradient fun y => f (s,y)) x α β =
      S.dx α (S.dx β f) (s,x) := by
  rw [Elliptic.ScalarChart.classical_hessian_entry (slice_smooth hs hf)]
  change fderiv ℝ (fun y => fderiv ℝ (fun y => f (s,y)) y (axis β)) x (axis α) = _
  rw [slice_part hs hf β]
  exact space_eq (der_smooth hf) (S.mem s hs) x (axis α)

/-- The fields agree on a slice if they agree on the domain. -/
theorem slice_congr (he : EqOn f h S.Ω) : (fun x : X => f (s,x)) = fun x => h (s,x) :=
  funext fun x => he (S.mem s hs x)

end Slices

end Slab

end Curvature.Connection.Temporal.Continuity
