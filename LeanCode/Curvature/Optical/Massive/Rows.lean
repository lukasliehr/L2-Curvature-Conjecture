import Curvature.Optical.Massive.Rows.First
import Curvature.Optical.Massive.Rows.Second
import Curvature.Optical.Massive.Rows.Symmetry
import Curvature.Optical.Massive.Rows.Formula

/-!
# Parallel symbols and formal symmetry

Lemma `st:fd110-1:rows`. The two independent Clifford calculations
extend to their differentiated bundles. `Block.Clifford.covariant`,
`Block.Clifford.core_formalAdjoint`, `Block.expr_rows` and
`Block.weakExpr_rows` give the connection, compact-domain and chart
identities for all four operators.
-/

noncomputable section

namespace Curvature.Optical.Massive

theorem clifford_blocks : block₁.Clifford ∧ block₂.Clifford ∧
    block₁.extra.Clifford ∧ block₂.extra.Clifford :=
  ⟨clifford₁,clifford₂,clifford₁.extra,clifford₂.extra⟩

end Curvature.Optical.Massive
