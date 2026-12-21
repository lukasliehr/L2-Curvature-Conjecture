import Curvature.Bel.Region.Point
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Finite closed coordinate cuts

Definition 19.28 (`st:fd021-1:cut-data`). The functions are total
representatives. The cut and all zero sets are taken inside the open
coordinate domain. The sign of a defining function selects its closed
nonnegative side.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Bel.Cuts

structure Data (ι : Type*) [Fintype ι] where
  U : Set ChartPoint
  S : Set ι
  f : ι → ChartPoint → ℝ
  W : ι → Set ChartPoint
  openU : IsOpen U
  continuous : ∀ i, ContinuousOn (f i) U
  openW : ∀ i, IsOpen (W i)
  sub : ∀ i, W i ⊆ U
  nonpos : ∀ i, ∀ x ∈ U, f i x ≤ 0 → x ∈ W i
  smooth : ∀ i, ContDiffOn ℝ ∞ (f i) (W i)
  regular : ∀ i, ∀ x ∈ U, f i x = 0 → fderiv ℝ (f i) x ≠ 0
  compact : IsCompact {x ∈ U | ∀ i, 0 ≤ f i x}

namespace Data

variable {ι : Type*} [Fintype ι] (d : Data ι) (i : ι)

def D := {x ∈ d.U | ∀ i, 0 ≤ d.f i x}

def Z (i : ι) := {x ∈ d.U | d.f i x = 0}

def face (i : ι) := d.D ∩ d.Z i

def action (i : ι) (V : ChartPoint → ChartPoint) (x : ChartPoint) : ℝ :=
  fderiv ℝ (d.f i) x (V x)

theorem compact_D : IsCompact d.D := d.compact

theorem D_sub : d.D ⊆ d.U := fun _ hx => hx.1

theorem Z_sub : d.Z i ⊆ d.W i := fun x hx => d.nonpos i x hx.1 hx.2.le

theorem regular_on : ∀ x ∈ d.Z i, fderiv ℝ (d.f i) x ≠ 0 :=
  fun x hx => d.regular i x hx.1 hx.2

theorem open_nonzero : IsOpen (d.U ∩ d.f i ⁻¹' ({0} : Set ℝ)ᶜ) :=
  (d.continuous i).isOpen_inter_preimage d.openU isClosed_singleton.isOpen_compl

theorem compact_face : IsCompact (d.face i) := by
  have he : d.face i = d.D ∩ (d.U ∩ d.f i ⁻¹' ({0} : Set ℝ)ᶜ)ᶜ := by
    ext x
    simp only [face,Z,mem_setOf_eq,mem_inter_iff,mem_compl_iff,mem_preimage,mem_singleton_iff]
    exact and_congr_right fun hx => by simp [hx.1]
  rw [he]
  exact d.compact_D.inter_right (d.open_nonzero i).isClosed_compl

theorem measurable_Z : MeasurableSet (d.Z i) := by
  have he : d.Z i = d.U \ (d.U ∩ d.f i ⁻¹' ({0} : Set ℝ)ᶜ) := by
    ext x
    exact and_congr_right fun hx => by simp [hx]
  rw [he]
  exact d.openU.measurableSet.diff (d.open_nonzero i).measurableSet

theorem continuous_action {V : ChartPoint → ChartPoint} (hV : ContinuousOn V d.U) :
    ContinuousOn (d.action i V) (d.W i) :=
  ((d.smooth i).continuousOn_fderiv_of_isOpen (d.openW i) (by simp)).clm_apply
    (hV.mono (d.sub i))

end Data
end Curvature.Bel.Cuts
