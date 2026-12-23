import Curvature.Recovery.Order.Weights

/-!
# The classical potential equation on the leaves

Lemma `st:fd175-1:potential`. The entries of the potential and of `curl A` are smooth, so the weak
equation of the normalization holds at every point of every leaf, including the two end leaves.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Connection (Setting)
open Connection.Temporal (ProductChart)
open Harmonic (X)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {J : Time.Interval} {P : J → Type*}
  [∀ s, TopologicalSpace (P s)] [∀ s, ChartedSpace X (P s)]
  [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)] [∀ s, SecondCountableTopology (P s)]
  [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)] {j : ∀ s, P s → M}
  {h : FramedSlab C J P j} {K : ClosedCut J} {Q : ProductChart C (J.carrier ×ˢ univ)}
  {B : Cartan.Potential I M} {Λ : SpatialConstants} {m : ℕ} {η : ℝ}

namespace SpatialDatum

variable (F : SpatialDatum h K Q B Λ m η)

include F

/-- **Lemma** `st:fd175-1:potential`. The array `-ΔB - curl A` vanishes on every leaf. -/
theorem potential_equation (i : Fin 3) (α β : Fin 4) (s : J) (x : P s) :
    -C.lap (fun p => B.B i p α β) (j s x) - curlA C i (j s x) α β = 0 := by
  have : ∀ s, T2Space (P s) := fun s => leaf_hausdorff h Q s
  exact sub_eq_zero.mpr ((FramedSlab.normalized_iff.mp F.normalized i α β s).2.2 x)

/-- The equation at every event over `J`. -/
theorem lap_potential (i : Fin 3) (α β : Fin 4) {p : M} (hp : t p ∈ J.carrier) :
    C.lap (fun q => B.B i q α β) p = -curlA C i p α β := by
  obtain ⟨x,hx⟩ : p ∈ range (j ⟨t p,hp⟩) := (h.level ⟨t p,hp⟩).full.symm ▸ (rfl : t p = t p)
  have he := F.potential_equation i α β ⟨t p,hp⟩ x
  rw [hx] at he
  exact neg_eq_iff_eq_neg.mp (sub_eq_zero.mp he)

end SpatialDatum

end Curvature.Recovery
