import Curvature.Recovery.Order.Budget
import Curvature.Recovery.Order.Scalar

/-!
# Low slabs

Definition `st:universal-order:setting` (1). A low slab is a reference slab with lapse in `[1/2,1]`,
a leafwise normalized potential, two signed phases with a set of labels and the four groups of
estimates (LB1)-(LB4). The groups are separate predicates on a framed slab, since many statements
use only some of them. The finiteness (LB4) concerns the quantities over the whole slab.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Connection (Setting)
open Harmonic (X)
open Temporal (Leaf inclusion)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t}

/-! ### Qualitative finiteness -/

section Framed

variable {J : Time.Interval} {P : J → Type*}
  [∀ s, TopologicalSpace (P s)] [∀ s, ChartedSpace X (P s)]
  [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)] [∀ s, SecondCountableTopology (P s)]
  [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)] {j : ∀ s, P s → M}
  (h : FramedSlab C J P j) (hJ : Long J) (Φ : FaceFamily I g t) (K : ClosedCut J)
  (B : Cartan.Potential I M) [MeasurableSpace M] [BorelSpace M]

/-- The finiteness (LB4) over a cut, for `N₀`, `D₀` and the quantities of positive order. The size
`𝓕_m` is a part of `𝓔_m`. The budgets are finite by definition. -/
structure FramedSlab.FiniteSizes (ε : ℝ) : Prop where
  fields : ∀ m, h.sizeN K B m < ⊤
  initial : ∀ m, h.sizeD K ε m < ⊤
  energy : ∀ m, h.sizeE hJ Φ K B (m + 1) < ⊤
  endpoint : ∀ m, h.sizeS K B (m + 1) < ⊤
  wave : ∀ m, h.sizeJ K B (m + 1) < ⊤
  temporal : ∀ m, h.sizeV₀ K (m + 1) < ⊤

namespace FramedSlab.FiniteSizes

variable {h hJ Φ K B} {ε : ℝ} (F : h.FiniteSizes hJ Φ K B ε)

include F

omit [BorelSpace M] in
/-- The remaining quantities `𝓕_m` and `M_m` are finite too. -/
theorem others (m : ℕ) : h.sizeF hJ Φ K B (m + 1) < ⊤ ∧ h.sizeM K B ε m < ⊤ :=
  ⟨(h.sizeF_le hJ K B _).trans_lt (F.energy m),ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (F.fields m),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (F.initial m)⟩,ENNReal.ofReal_lt_top⟩⟩

end FramedSlab.FiniteSizes

end Framed

/-! ### The complete definition -/

variable {J : Time.Domain} {a : J} {b : ℝ} [∀ s : J, ChartedSpace X (Leaf J t s)]
  [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)] {Ψ : ℝ × Leaf J t a → M}

section Whole

theorem _root_.Curvature.Cartan.ReferenceSlab.long (_ : Cartan.ReferenceSlab C J a b Ψ) :
    Long J.toInterval := J.proper

variable (h : Cartan.ReferenceSlab C J a b Ψ)

/-- The whole interval of a reference slab as a cut. -/
def _root_.Curvature.Cartan.ReferenceSlab.whole : ClosedCut J.toInterval :=
  .whole h.lt.le h.interval

theorem _root_.Curvature.Cartan.ReferenceSlab.whole_start : h.whole.start = a := rfl

end Whole

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [Nonempty M]

/-- **Definition** `st:universal-order:setting`. A low slab with the constants `(ε,K)`, where `K` is
the constant `C_low`. The potential is `B`, and `Φ` consists of the phases and the face labels. -/
structure LowSlab (h : Cartan.ReferenceSlab C J a b Ψ) (B : Cartan.Potential I M)
    (Φ : FaceFamily I g t) (ε K : ℝ) : Prop where
  positive : 0 < ε
  small : ε ≤ 1
  constant : 1 ≤ K
  lapse : ∀ p, 1/2 ≤ Curvature.lapse I g t p
  normalized : h.framed.Normalized B
  /-- (LB1) -/
  leaf : h.framed.LeafBounds B K ε
  /-- (LB2) -/
  scalar : ∀ s, ScalarBounds (C.spatial (h.level s)) (spatialFrame C (h.level s)) K
  /-- (LB3) -/
  time : h.framed.TimeBounds B K ε
  /-- (LB4) -/
  finite : h.framed.FiniteSizes h.long Φ h.whole B ε

end Curvature.Recovery
