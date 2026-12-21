import Curvature.WaveAtlas.Cut.Bounds

/-!
# Cutoff bounds and constraint domains

Lemma `st:fd203-3:cut`. The chosen cutoffs depend only on the
original layout. The common weighted bound and the first three
higher bounds are independent of every higher-order input.
Their monotone continuation uses the supplied constants at
indices three through the requested order. There is no
nonemptiness condition on the data family.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.WaveAtlas.Input

open Harmonic (X)
open Einstein.ConstraintFields (trace Vacuum)
open Einstein.Filled (Datum weightedSize)
open Einstein.CanonicalSlab (inputSize)
open Extension.Ball.Density (D₁)
local notation "S" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type*} {B : ℕ → ℝ}
    (P : Input L A Λ M B)

theorem cut :
    let C := L.cutoffs
    0 ≤ C.fillSize M ∧ (∀ j, 0 ≤ C.fillOrder M B j) ∧ Monotone (C.fillOrder M B) ∧
    (∀ (B' : ℕ → ℝ) j, (∀ l, 3 ≤ l → l ≤ j → B l = B' l) →
      C.fillOrder M B j = C.fillOrder M B' j) ∧
    ∀ (α : A) (i : L.Patches),
      let h := C.first (P.g α) i
      let k := C.second (P.k α) i
      Datum Λ h k ∧ weightedSize h k ≤ C.fillSize M ∧
      (∀ j, Weighted.MemSobolev ⊤ j (D₁ h) ∧ Weighted.MemSobolev ⊤ j k ∧
        inputSize j h k ≤ C.fillOrder M B j) ∧
      EqOn (trace h k) (fun _ => 0) (Domains.O r R i) ∧ Vacuum (Domains.O r R i) h k := by
  intro C
  refine ⟨C.fillSize_nonneg M,C.fillOrder_nonneg M B,C.fillOrder_mono M B,
    fun _ j => C.fillOrder_congr M B j,fun α i => ?_⟩
  exact ⟨P.datum_fill C α i,P.weighted_size C α i,fun j =>
    ⟨(P.higher_mem C α i j).1,(P.higher_mem C α i j).2,P.input_size C α i j⟩,
    P.filled_constraints C α i⟩

end Curvature.WaveAtlas.Input
