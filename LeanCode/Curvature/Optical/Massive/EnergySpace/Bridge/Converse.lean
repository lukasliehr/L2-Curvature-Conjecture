import Curvature.Optical.Massive.EnergySpace.Bridge.Test

/-!
# Recovery of the scalar tests

Use one derivative column and one constant component vector.
The test integral is supported on the open slab even though
the defining equality uses full ambient volume.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Distributions Real
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace.Bridge

open Sharp (X time slab openSlab)
open Sharp.Frame (Leaf ListSpace Word)
open Sobolev (L2Class axis Gradient testD HasWeakDeriv integrable_test_smul)

variable {s : ℝ} {r : ℕ} {v : Base → ListSpace r} {w : Base → Gradient 2 (ListSpace r)}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

def column (j : Fin 2) (c : ListSpace r) (φ : 𝓓(openSlab s,ℝ)) : Tests s r :=
  fun i => TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ
    (if i = j then c else 0)) φ

theorem single (j : Fin 2) (c : ListSpace r) (φ : 𝓓(openSlab s,ℝ)) (z : Base) :
    pairing (column j c φ) v w z =
      ⟪c, φ z • w z j + testD [dir j] φ z • v z⟫_ℝ := by
  simp only [pairing,column,Sobolev.testD_postcomp,TestFunction.postcompCLM_apply,
    Function.comp_apply,ContinuousLinearMap.toSpanSingleton_apply]
  rw [Finset.sum_eq_single j]
  · simp [inner_add_right,real_inner_smul_left,real_inner_smul_right]
  · intro i _ h
    simp [h]
  simp

theorem of_pairing (hv : Loc s v) (hw : ∀ i, Loc s (fun z => w z i))
    (h : ∀ T : Tests s r, (∫ z, pairing T v w z ∂slab s) = 0) (i : Fin 2) :
    HasWeakDeriv volume (openSlab s) [dir i] v (fun z => w z i) := by
  refine ⟨hv,hw i,fun φ => ?_⟩
  simp only [List.length_singleton,pow_one,neg_one_smul]
  apply eq_neg_of_add_eq_zero_left
  rw [← Sobolev.test_integral_eq φ,← Sobolev.test_integral_eq (testD [dir i] φ),
    ← Sharp.slab_open]
  have hi := (integrable_test_smul (hw i) φ).integrableOn (s := (openSlab s : Set Base))
  have hj := (integrable_test_smul hv (testD [dir i] φ)).integrableOn
    (s := (openSlab s : Set Base))
  change Integrable _ (volume.restrict (openSlab s : Set Base)) at hi hj
  rw [← Sharp.slab_open] at hi hj
  rw [← integral_add hi hj]
  refine integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _ (hi.add hj) fun c => ?_
  simpa only [single] using h (column i c φ)

end Curvature.Optical.Massive.EnergySpace.Bridge
