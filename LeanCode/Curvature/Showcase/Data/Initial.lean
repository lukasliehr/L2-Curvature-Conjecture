import Curvature.Showcase.Coordinates.Constraints
import Curvature.Showcase.Data.Norms
import Curvature.Showcase.Data.Ends

/-!
# Initial data of the showcase as maximal data of the library

The conditions `InitialData.Good` hold for every datum of the showcase, the sizes `D.size m` are
the intrinsic sizes `P m` of the library, and the two notions of an asymptotically flat datum agree.
Each comparison is the one for a general three-manifold, applied to the fields of the datum.
-/

open Set Filter MeasureTheory Manifold
open scoped ContDiff ENNReal Topology

noncomputable section

universe u

namespace Curvature.Showcase.InitialData

local notation "𝓘₃" => 𝓘(ℝ, E3)

variable (D : InitialData.{u})

instance : BorelSpace D.S := ⟨rfl⟩

theorem smoothEntries : Atlas.SmoothEntries Initial.basis D.k :=
  (smoothEntries_iff D.k).mpr D.smooth

/-- Every datum of the showcase satisfies the conditions of the library. -/
theorem good : D.Good where
  metric := isRiemannian D.g
  complete := (complete_iff D.g _).mp D.complete
  regular := D.smoothEntries
  constraints := (constraints_iff D.g _ D.k D.smoothEntries D.symmetric).mpr
    ⟨D.maximal, D.hamiltonian, D.momentum⟩

variable {D} (h : D.Good)

variable (D) in
/-- The size of order `m` is the intrinsic size of the library. -/
theorem size_eq (m : ℕ) : D.size m = (D.toMaximal h).P m :=
  Finset.sum_congr rfl fun j _ => congrArg₂ (· + ·) (L2_ricciSq D.g h.metric j)
    (L2_tensorSq D.g h.metric D.k (D.toMaximal h).k_regular.coarea (j + 1))

variable (D) in
theorem flat_iff : D.AsymptoticallyFlat ↔ (D.toMaximal h).AsymptoticallyFlat :=
  exists_isEnd_iff h.metric h.regular

end Curvature.Showcase.InitialData
