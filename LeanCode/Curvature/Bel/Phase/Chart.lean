import Curvature.Bel.Region.Flat
import Curvature.Bel.Region.Extension

/-!
# The clock domain needed for optical disintegration

Lemmas 19.39 and 124.6 (`st:fd021-1:phase`, `st:fm187-1:closed-scalar-cuts`)
use the same optical density on a relative open chart. The clock cut
can have two caps. No field equation or bound on the positive lapse
enters the construction.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel

structure OpticalChart where
  W : Set ChartPoint
  times : Set ℝ
  openW : IsOpen W
  closedTimes : IsClosed times
  O : Set ChartPoint
  restricted : O = W ∩ {p | p.1 ∈ times}
  unique : UniqueDiffOn ℝ O
  g : ChartPoint → Chart.Form ChartPoint
  T : ChartPoint → ChartPoint
  n : ChartPoint → ℝ
  density : ChartPoint → ℝ
  density_eq : density = fun p => Real.sqrt |(Chart.gram (g p) Region.basis).det|
  smoothg : ChartSmooth O g
  smoothn : ChartSmooth O n
  lapse_pos : ∀ p ∈ O, 0 < n p
  unit : ∀ p ∈ O, g p (T p) (T p) = -1
  normal : ∀ p ∈ O, ∀ X, g p (T p) X = -n p * X.1
  symmetric : ∀ p ∈ O, ∀ X Y, g p X Y = g p Y X
  regular : ∀ p ∈ O, (g p).IsInvertible
  frame : ∀ p ∈ O, ∃ e : Basis Slot ℝ ChartPoint,
    Observer.LorentzFrame (g p).toBilinForm e 0

/-- Forget the comparison inequalities and vacuum hypotheses when
forming level charts. -/
abbrev Region.opticalChart (R : Region) : OpticalChart where
  W := R.W
  times := {t | R.relative = true → t ≤ R.final}
  openW := R.openW
  closedTimes := by
    cases h : R.relative
    · simp
    · simp; exact isClosed_Iic
  O := R.O
  restricted := rfl
  unique := R.unique
  g := R.g
  T := R.T
  n := R.n
  density := R.density
  density_eq := rfl
  smoothg := R.smoothg
  smoothn := R.smoothn
  lapse_pos := fun p hp => (R.lapse p hp).1
  unit := R.unit
  normal := R.normal
  symmetric := fun _ hp => R.symm hp
  regular := fun _ hp => R.invertible hp
  frame := R.frame

instance : Coe Region OpticalChart := ⟨Region.opticalChart⟩

namespace OpticalChart

variable (R : OpticalChart) {p : ChartPoint}

abbrev allowed : Set ChartPoint := {p | p.1 ∈ R.times}
theorem O_eq : R.O = R.W ∩ R.allowed := R.restricted

theorem sub : R.O ⊆ R.W := R.O_eq.le.trans inter_subset_left

abbrev leaf (t : ℝ) : Set ChartPoint := {p ∈ R.O | p.1 = t}
abbrev spatialSlice (t : ℝ) : Set ChartSpace := {x | (t,x) ∈ R.O}


abbrev futureCausal (p X : ChartPoint) : Prop :=
  X ≠ 0 ∧ R.g p X X ≤ 0 ∧ R.g p X (R.T p) < 0

theorem allowed_closed : IsClosed R.allowed := R.closedTimes.preimage continuous_fst

theorem spatialSlice_open (t : ℝ) : IsOpen (R.spatialSlice t) := by
  by_cases ht : t ∈ R.times
  · have he : R.spatialSlice t = (fun x : ChartSpace => (t,x)) ⁻¹' R.W := by
      ext x; simp [spatialSlice,R.O_eq,allowed,ht]
    rw [he]
    exact R.openW.preimage (continuous_const.prodMk continuous_id)
  · have he : R.spatialSlice t = ∅ := by ext; simp [spatialSlice,R.O_eq,allowed,ht]
    rw [he]; exact isOpen_empty

theorem symm (hp : p ∈ R.O) (X Y : ChartPoint) : R.g p X Y = R.g p Y X :=
  R.symmetric p hp X Y

theorem spatial_iff (hp : p ∈ R.O) (X : ChartPoint) :
    R.g p (R.T p) X = 0 ↔ X.1 = 0 := by
  rw [R.normal p hp]
  simp [(R.lapse_pos p hp).ne']

theorem nondegenerate (hp : p ∈ R.O) : (R.g p).toBilinForm.Nondegenerate :=
  (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero
    (B := (R.g p).toBilinForm) Region.basis).mpr
      (Chart.gram_det_ne_zero (R.regular _ hp) Region.basis)

def flat (hp : p ∈ R.O) : ChartPoint ≃ₗ[ℝ] Dual ℝ ChartPoint :=
  (R.g p).toBilinForm.toDual (R.nondegenerate hp)

theorem flat_apply (hp : p ∈ R.O) (X Y : ChartPoint) : R.flat hp X Y = R.g p X Y := rfl

theorem flat_density (hp : p ∈ R.O) :
    Real.sqrt |(LinearMap.BilinForm.toMatrix Region.basis (R.flat hp).toLinearMap).det| =
      R.density p := by
  have he : LinearMap.BilinForm.toMatrix Region.basis (R.flat hp).toLinearMap =
      Chart.gram (R.g p) Region.basis := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply,Chart.gram_apply]; rfl
  rw [he,R.density_eq]

theorem adapted (hp : p ∈ R.O) :
    ∃ e : Basis Slot ℝ ChartPoint, Observer.LorentzFrame (R.flat hp).toLinearMap e 0 ∧
      e 0 = R.T p := by
  obtain ⟨_,hb⟩ := R.frame p hp
  obtain ⟨e,ht,he⟩ := hb.adapt (R.symm hp) (R.unit p hp)
  exact ⟨e,he,ht⟩

end OpticalChart
end Curvature.Bel
