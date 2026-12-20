import Curvature.Geometry.ObserverComparison.Transition

/-!
# Observer norm comparison for arbitrary mixed tensors

`sc:geometry:observer-norm`. Adapted frames give sums of squares.
Products multiply norms, changing variance preserves them, and each
contraction costs at most the square root of the dimension. The last
bound allows arbitrary finite expressions with interleaved contractions.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace Curvature.Tensor

/-- A tensor with its two orders, for a list of factors of different types. -/
abbrev Factor (V : Type*) [AddCommGroup V] [Module ℝ V] :=
  Σ r : ℕ, Σ s : ℕ, Tensor V r s

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- An expression made from a list of factors by products and contractions.
Lowering and raising are free. The empty product is the unit scalar. -/
inductive FromFactors (L : V ≃ₗ[ℝ] Dual ℝ V) :
    List (Factor V) → ℕ → {r s : ℕ} → Tensor V r s → Prop where
  | unit : FromFactors L [] 0 (elementary (r := 0) (s := 0) Fin.elim0 Fin.elim0)
  | leaf {r s : ℕ} (F : Tensor V r s) : FromFactors L [⟨r,s,F⟩] 0 F
  | product {r s r' s' j k : ℕ} {u v : List (Factor V)}
      {F : Tensor V r s} {G : Tensor V r' s'} :
      FromFactors L u j F → FromFactors L v k G →
        FromFactors L (u ++ v) (j+k) (Tensor.product F G)
  | lower {r s n : ℕ} {u : List (Factor V)} {F : Tensor V (r+1) s}
      (i : Fin (r+1)) (j : Fin (s+1)) :
      FromFactors L u n F → FromFactors L u n (Tensor.lower L i j F)
  | raise {r s n : ℕ} {u : List (Factor V)} {F : Tensor V r (s+1)}
      (i : Fin (r+1)) (j : Fin (s+1)) :
      FromFactors L u n F → FromFactors L u n ((Tensor.lower L i j).symm F)
  | contract {r s n : ℕ} {u : List (Factor V)} {F : Tensor V (r+1) (s+1)}
      (i : Fin (r+1)) (j : Fin (s+1)) :
      FromFactors L u n F → FromFactors L u (n+1) (Tensor.contract i j F)

variable {r s n : ℕ} {L : V ≃ₗ[ℝ] Dual ℝ V} {u : List (Factor V)}

theorem FromFactors.contractUpper {F : Tensor V (r+2) s}
    (h : FromFactors L u n F) (i : Fin (r+2)) (j : Fin (r+1)) :
    FromFactors L u (n+1) (Tensor.contractUpper L i j F) :=
  (h.lower i 0).contract j 0

theorem FromFactors.contractLower {F : Tensor V r (s+2)}
    (h : FromFactors L u n F) (i : Fin (s+2)) (j : Fin (s+1)) :
    FromFactors L u (n+1) (Tensor.contractLower L i j F) :=
  (h.raise 0 i).contract 0 j

end Curvature.Tensor

namespace Curvature.IsLorentzian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [FiniteDimensional ℝ E] {g : BilinearField I M}
    {p : M} {T : TangentSpace I p} {r s n : ℕ}

local notation "V" => TangentSpace I p

def factorNorm (hg : IsLorentzian I g) (ht : g p T T = -1) (F : Tensor.Factor V) : ℝ :=
  hg.observerNorm ht F.2.2

theorem observerNorm_contractions (hg : IsLorentzian I g) (ht : g p T T = -1)
    {u : List (Tensor.Factor V)} {F : Tensor V r s}
    (h : Tensor.FromFactors (hg.flat p) u n F) :
    hg.observerNorm ht F ≤ Real.sqrt (finrank ℝ E) ^ n * (u.map (hg.factorNorm ht)).prod := by
  induction h with
  | unit => simp [observerNorm, Tensor.metricNorm, Tensor.metricPair_elementary]
  | leaf F => simp [factorNorm]
  | @product r s r' s' j k u v F G _ _ hF hG =>
    rw [hg.observerNorm_product, List.map_append, List.prod_append, pow_add, mul_mul_mul_comm]
    exact mul_le_mul hF hG (hg.observerNorm_nonneg ht G) ((hg.observerNorm_nonneg ht F).trans hF)
  | lower i j _ ih => rw [hg.observerNorm_lower]; exact ih
  | raise i j _ ih => rw [hg.observerNorm_raise]; exact ih
  | contract i j _ ih =>
    rw [pow_succ', mul_assoc]
    exact (hg.observerNorm_contract ht i j _).trans
      (mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg _))

/-- The factor in the blueprint's real-power convention. -/
theorem observerNorm_contractions_rpow (hg : IsLorentzian I g) (ht : g p T T = -1)
    {u : List (Tensor.Factor V)} {F : Tensor V r s}
    (h : Tensor.FromFactors (hg.flat p) u n F) :
    hg.observerNorm ht F ≤ (finrank ℝ E : ℝ) ^ ((n : ℝ) / 2) *
      (u.map (hg.factorNorm ht)).prod := by
  have he : Real.sqrt (finrank ℝ E) ^ n = (finrank ℝ E : ℝ) ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    congr 1
    ring
  exact (hg.observerNorm_contractions ht h).trans_eq (congrArg (· * _) he)

end Curvature.IsLorentzian
