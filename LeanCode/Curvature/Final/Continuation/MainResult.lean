import Curvature.Final.Continuation.MainTheorem
import Curvature.Preparation.Common.Result

/-!
# The bounded `L²` curvature theorem without a hypothesis on the preparation

Proposition `st:a21-main:assembly` and Theorem `thm:main`. The common preparation of
`st:xt-208:preparation-exists` is inserted into `assembly_from` and `main_theorem_from`. The time,
the low constant and the sequence of higher constants depend only on the two real bounds.
-/

open Set
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 1024

namespace Curvature.Final

open Propagation (CutDevelopment)

universe u z a' b' c

/-- **Assembly on a closed smooth interval** (`st:a21-main:assembly`). For real `M ≥ 0` and `ν > 0`
there are a time `T > 0`, a constant `C > 0` and positive constants `A m`, `m ≥ 1`, chosen before
the datum. Every datum at `(M,ν)` has a smooth admissible normalized maximal development over
`[0,T]`, with smooth lapse, a product that is a smooth diffeomorphism through both caps, a weighted
continuous end atlas over `[0,T]` with compact core, and the three estimates on every full leaf. -/
theorem assembly {M ν : ℝ} (hM : 0 ≤ M) (hν : 0 < ν) :
    ∃ (T C : ℝ) (A : ℕ+ → ℝ), 0 < T ∧ 0 < C ∧ (∀ m, 0 < A m) ∧
      ∀ B : BoundedDatum.{u} M ν, ∃ P : CutDevelopment.{u,z} B.data T,
        SmoothScalar (𝓡∂ 4) (lapse (𝓡∂ 4) P.g P.t) ∧
        Temporal.ProductConclusion (𝓡∂ 4) P.g P.J.toDomain P.t ⟨0,P.J.zero⟩ P.ι P.F ∧
        (∃ E : P.dev.space.EndAtlas univ, IsCompact E.core ∧ E.WeightedContinuous) ∧
        ∀ s : P.J,
          P.dev.H s 0 + P.dev.space.secondDerivativeSize s ≤ ENNReal.ofReal C ∧
          ENNReal.ofReal C⁻¹ ≤ P.dev.radius s ∧
          ∀ m : ℕ+, P.dev.H s m ≤ ENNReal.ofReal (A m) * B.data.P m :=
  assembly_from.{u,z,0,0} Preparation.exists_preparation hM hν

/-- **Bounded `L²` curvature theorem** (`thm:main`). For real `M ≥ 0` and `ν > 0` there are a time
`T > 0`, a constant `C > 0` and positive constants `A m`, `m ≥ 1`, chosen before the datum. Let `D`
be an asymptotically flat maximal vacuum datum with `P₀ ≤ M`, volume radius at least `ν` and all
sizes `P_m` finite. Then `D` has a smooth normalized maximal development over `[0,T]` with the
properties (1)–(5). The carriers of the datum, of the development and of the comparisons lie in
arbitrary universes. -/
theorem main_theorem {M ν : ℝ} (hM : 0 ≤ M) (hν : 0 < ν) :
    ∃ (T C : ℝ) (A : ℕ+ → ℝ), 0 < T ∧ 0 < C ∧ (∀ m, 0 < A m) ∧
      ∀ D : MaximalData.{u}, D.AsymptoticallyFlat →
        D.P 0 ≤ ENNReal.ofReal M → ENNReal.ofReal ν ≤ volumeRadius D.metric 1 →
        (∀ m, D.P m < ⊤) →
        ∃ 𝒟 : SmoothDevelopment.{u,0,0,z} D,
          -- (1) existence over `[0,T]`
          𝒟.Geometry T ∧
          -- (2) asymptotic flatness, with one end atlas over `[0,T]` with compact core
          (∃ 𝒜 : 𝒟.dev.space.EndAtlas univ, IsCompact 𝒜.core ∧ 𝒜.WeightedContinuous) ∧
          -- (3) the low bounds
          (⨆ s, (𝒟.N 0 s + 𝒟.derivativeSize s)) ≤ ENNReal.ofReal C ∧
          ENNReal.ofReal C⁻¹ ≤ (⨅ s, 𝒟.radius s) ∧
          -- (4) higher regularity
          (∀ m : ℕ+, (⨆ s, ∑ j ∈ Finset.range (m+1), 𝒟.N j s) ≤
            ENNReal.ofReal (A m) * D.P m) ∧
          -- (5) uniqueness over the common interval
          ∀ 𝒞 : Comparison.{u,a',b',c} D,
            Nonempty ((𝒟.dev.labelled 𝒟.clock).ClockIsomorphism 𝒞.fields) :=
  main_theorem_from.{u,z,0,0,a',b',c} Preparation.exists_preparation hM hν

end Curvature.Final
