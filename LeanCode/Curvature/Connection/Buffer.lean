import Curvature.Connection.Buffer.Derivatives
import Curvature.Connection.Buffer.Embedding
import Curvature.Connection.Buffer.Bounds
import Curvature.Connection.Buffer.OpenDomain

/-!
# Coordinate spaces and bounded spatial calculus on a closed window

Part 7, Definition 39.6 and Lemma 39.7 (`st:fm042-1:buffer-spaces`,
`st:fm042-1:coordinate-calculus`).

* `Cb.exists_iff`, `Cb.norm_eq`, `Cb.represents` and `Cb.complete` describe
  the bounded classical jets.
* `H.exists_iff`, `H.mem_iff`, `H.norm_eq` and `H.complete` describe
  the Lebesgue classes. `H.bounds` compares with the Fourier norm.
  The separate gauge convention is `Gauge` with `gauge_norm`.
* `H.embedding`, `H.embedding_ae`, `H.embedding_bound` give the
  representative operator and its uniform bound. The two
  `multiply_bound` theorems use the same explicit product factor.
* `Cb.domain_open`, `Cb.substitute_field`, `Cb.substitute_smooth` and
  `Cb.substitute_path` treat substitution. `Path.comp` is the general
  path rule. `JointSmooth` records the mixed endpoint convention.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Connection.Buffer

open Weighted (X)

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- Every algebraic bilinear map, with no supplied continuity hypothesis. -/
theorem products (r : ℕ) (B : E →ₗ[ℝ] F →ₗ[ℝ] G) :
    ∃ (P : Cb r E →L[ℝ] Cb r F →L[ℝ] Cb r G) (Q : Cb r E →L[ℝ] H r F →L[ℝ] H r G),
      (∀ u v x, Cb.field (P u v) x = B (Cb.field u x) (Cb.field v x)) ∧
      ∀ u v, (H.value r (Q u v) : X → G) =ᵐ[volume]
        fun x => B (Cb.field u x) (H.value r v x) := by
  let L : E →L[ℝ] F →L[ℝ] G :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp B)
  exact ⟨Cb.multiply r L,H.multiply r L,fun u v x => congrFun (Cb.multiply_apply L u v) x,
    H.multiply_ae L⟩

end Curvature.Connection.Buffer
