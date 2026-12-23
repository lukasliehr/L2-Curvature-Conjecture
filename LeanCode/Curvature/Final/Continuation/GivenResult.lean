import Curvature.Final.Continuation.GivenDevelopment
import Curvature.Preparation.Common.Result

/-!
# Bounded curvature on a given maximal development, without a hypothesis on the preparation

Theorem `thm:given-development`. The common preparation of `st:xt-208:preparation-exists` is
inserted into `given_development_from`. This module imports neither the assembly nor the proof of
`thm:main`.
-/

open Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 1024

namespace Curvature.Final

universe u v w z

/-- **Bounded curvature on a given maximal development** (`thm:given-development`). For real `M ≥ 0`
and `ν > 0` there are a time `T > 0`, a constant `C ≥ 1` and positive constants `A m`, `m ≥ 1`,
chosen before the datum, the development and the time interval. Let `D` be an asymptotically flat
maximal vacuum datum with `P₀ ≤ M` and volume radius at least `ν`, and let `𝒟` be any smooth
admissible normalized maximal development of `D` over a forward interval `J`. Then the low bounds
hold on `J ∩ [0,T]`, and the bound of order `m` holds there as soon as `P_m` is finite. -/
theorem given_development {M ν : ℝ} (hM : 0 ≤ M) (hν : 0 < ν) :
    ∃ (T C : ℝ) (A : ℕ+ → ℝ), 0 < T ∧ 1 ≤ C ∧ (∀ m, 0 < A m) ∧
      ∀ D : MaximalData.{u}, D.AsymptoticallyFlat →
        D.P 0 ≤ ENNReal.ofReal M → ENNReal.ofReal ν ≤ volumeRadius D.metric 1 →
        ∀ 𝒟 : SmoothDevelopment.{u,v,w,z} D,
          let I := {s : 𝒟.J | s.val ∈ Icc 0 T}
          -- (1) the low bounds on `J ∩ [0,T]`
          (⨆ s ∈ I, (𝒟.N 0 s + 𝒟.derivativeSize s)) ≤ ENNReal.ofReal C ∧
          ENNReal.ofReal C⁻¹ ≤ (⨅ s ∈ I, 𝒟.radius s) ∧
          -- (2) every positive order with a finite initial size
          ∀ m : ℕ+, D.P m < ⊤ →
            (⨆ s ∈ I, ∑ j ∈ Finset.range (m+1), 𝒟.N j s) ≤
              ∑ j ∈ Finset.range (m+1), ⨆ s ∈ I, 𝒟.N j s ∧
            ∑ j ∈ Finset.range (m+1), (⨆ s ∈ I, 𝒟.N j s) ≤ ENNReal.ofReal (A m) * D.P m ∧
            ENNReal.ofReal (A m) * D.P m < ⊤ :=
  given_development_from.{u,v,w,z,0,0} Preparation.exists_preparation hM hν

end Curvature.Final
