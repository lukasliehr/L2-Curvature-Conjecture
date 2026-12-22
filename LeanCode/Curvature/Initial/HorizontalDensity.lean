import Curvature.Initial.HorizontalTensor.Scalar
import Curvature.Initial.BranchEnergy.Classical

/-!
# Common compact tests on a single graph leaf

For `st:fd062-2:products` (P3)(vii), lift the compact planar
approximants by horizontal projection. Their extensions are smooth
on all of ambient space and the pullbacks are exactly the original
tests. The same sequence index works for every tensor component.
-/

open Filter MeasureTheory Set
open scoped Matrix
open scoped ENNReal Real ContDiff Topology Distributions Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalDensity
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open ForcedStrip (Phase Slot)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Leaf (pull hSize hRow ComplexField MeasurableRow TestRow)
open ForcedStrip.Measurable (testMap dense)
open HorizontalCalculus (LeafData smooth_pull)
open PlanarMultipliers (Core core_rep)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {C ε d s : ℝ} {g : Field} {F : Phase} {w : Sphere}
    (h : LeafData C ε d g F w s) {r t : ℕ}

def lift (F : Phase) (w : Sphere) (φ : Core) (x : Ambient) : ℂ := φ (F.foot w x)

theorem pull_lift (F : Phase) (w : Sphere) (s : ℝ) (φ : Core) :
    pull F w s (lift F w φ) = ⇑φ := by
  funext y
  rw [pull,lift,F.foot_X]

theorem test_lift (F : Phase) (w : Sphere) (s : ℝ) (φ : Core) :
    ForcedStrip.Leaf.Test F w s (lift F w φ) := by
  refine ⟨fun _ _ => ⟨univ,lift F w φ,isOpen_univ,trivial,?_,fun _ _ => rfl⟩,?_⟩
  · have hh : ContDiff ℝ (∞:ℕ∞ω) (F.foot w) :=
      Parabolic.Graph.horizontal.contDiff.comp (euclideanOperator (F.Q w)ᵀ).contDiff
    exact (φ.contDiff.comp hh).contDiffOn
  change HasCompactSupport (pull F w s (lift F w φ))
  rw [pull_lift]
  exact φ.hasCompactSupport

theorem scalar_density (F : Phase) (w : Sphere) (s : ℝ) (u : Ambient → ℂ)
    (hu : hSize F w s 1 u < ⊤) :
    ∃ φ : ℕ → Core, Tendsto (fun n => hSize F w s 1 (lift F w (φ n) - u)) atTop (𝓝 0) := by
  obtain ⟨z,hz⟩ := ForcedStrip.Norms.finite_iff.mp
    (show size 1 (pull F w s u) ≠ ⊤ from hu.ne)
  obtain ⟨a,ha,ht⟩ := mem_closure_iff_seq_limit.mp (dense 1 z)
  choose φ hφ using ha
  have he (n) : hSize F w s 1 (lift F w (φ n) - u) = ‖a n - z‖ₑ := by
    change size 1 (pull F w s (lift F w (φ n)) - pull F w s u) = _
    rw [pull_lift,← hφ n]
    exact (BranchEnergy.rep_sub (core_rep 1 (φ n)) hz).size_eq
  refine ⟨φ,?_⟩
  simp_rw [he,← ofReal_norm]
  simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.mp ht)

include h

theorem test_finite {u : ComplexField r t} (hu : TestRow F w s u) : hRow F w s 1 u < ⊤ := by
  refine ENNReal.sum_lt_top.mpr fun i _ => ?_
  let φ : Core := ⟨pull F w s (u i),smooth_pull h (hu i).1,(hu i).2,subset_univ _⟩
  change size 1 (⇑φ) < ⊤
  rw [(core_rep 1 φ).size_eq]
  exact enorm_lt_top

theorem density (u : ComplexField r t) (_hm : MeasurableRow F w s u) (hf : hRow F w s 1 u < ⊤) :
    ∃ v : ℕ → ComplexField r t, (∀ n, TestRow F w s (v n)) ∧
      (∀ n, hRow F w s 1 (v n) < ⊤) ∧ Tendsto (fun n => hRow F w s 1 (v n - u)) atTop (𝓝 0) := by
  choose φ hφ using fun i => scalar_density F w s (u i)
    ((HorizontalCalculus.Component.h_le u F w s 1 i).trans_lt hf)
  let v : ℕ → ComplexField r t := fun n i => lift F w (φ i n)
  have hv (n) : TestRow F w s (v n) := fun i => test_lift F w s _
  refine ⟨v,hv,fun n => test_finite h (hv n),?_⟩
  have ht := tendsto_finsetSum (a := fun _ => (0:ℝ≥0∞)) Finset.univ fun i _ => hφ i
  rw [Finset.sum_const_zero] at ht
  exact ht

end Curvature.Initial.HorizontalDensity
