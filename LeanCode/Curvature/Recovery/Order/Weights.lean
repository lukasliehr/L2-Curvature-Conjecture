import Curvature.Geometry.IsometricPullbacks.Intrinsic
import Curvature.Recovery.Balance
import Curvature.Recovery.Order.Dominated
import Curvature.Recovery.Order.SpatialData

/-!
# Products of the spatial budgets

Lemma `st:fd175-1:weights`. The budgets are `Q_i = D_i` for `i < m` and `Q_m = N_m + D_m`. The
interpolation of the sizes `D_i` holds on the first leaf, which is complete, so no coordinates are
needed. A product of `l` budgets whose indices have sum at most `m` contains `Q_m` at most once, and
then all the other indices are zero. Each factor except one is worth a power of `η`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Connection (Setting)
open Connection.Temporal (ProductChart)
open Harmonic (X volumeMeasure)
open Optical.FixedFace (Dominated)
open Sequence.InitialHierarchy (D D_intrinsic D_lower D_mono D_real L interpolation one_le_L term
  term_adjacent)

/-! ### The balance on a complete leaf -/

section Leaf

variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  {b : BilinearField 𝓘(ℝ,X) N} (hb : IsRiemannian 𝓘(ℝ,X) b) {k : Tensor.Field X N 0 2}
  (hk : Tensor.RegularOn Initial.basis ∞ k univ) (hc : hb.LengthComplete) {η : ℝ} {m : ℕ}

include hc

/-- The product of intrinsic budgets on a complete leaf, for indices with sum at most `m`. -/
theorem leaf_balance (hη : 0 < η) (hm : 1 ≤ m) (hf : D hb hk η m < ⊤) {l : ℕ} (i : Fin l → ℕ)
    (hi : ∑ ν, i ν ≤ m) : ∏ ν, (D hb hk η (i ν)).toReal ≤
      L m ^ l * (D hb hk η 0).toReal ^ ((l:ℤ) - 1) * (D hb hk η m).toReal := by
  have hf' : ∀ r ≤ m, D hb hk η r < ⊤ := fun r hr => (D_mono hb hk η hr).trans_lt hf
  have hn : ∀ r, 0 ≤ (term hb hk r).toReal := fun _ => ENNReal.toReal_nonneg
  have h₀ : 0 < (D hb hk η 0).toReal := hη.trans_le
    ((ENNReal.ofReal_le_iff_le_toReal (hf' 0 (Nat.zero_le m)).ne).mp (D_lower hb hk η 0))
  have h := balance_product (u := fun r => (D hb hk η r).toReal) (M := 1)
    (zero_le_one.trans (one_le_L m)) zero_le_one h₀
    (ENNReal.toReal_mono hf.ne (D_mono hb hk η (Nat.zero_le m)))
    (fun _ => ENNReal.toReal_nonneg) (fun r hr => by
      rw [D_real hb hk hη.le hf' hr,D_real hb hk hη.le hf' (Nat.zero_le m),
        D_real hb hk hη.le hf' le_rfl]
      exact interpolation hη.le hn (term_adjacent hb hk hf' hc) hm le_rfl hr) i hi
  simpa only [one_mul] using h

end Leaf

/-! ### The budgets of a datum -/

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {J : Time.Interval} {P : J → Type*}
  [∀ s, TopologicalSpace (P s)] [∀ s, ChartedSpace X (P s)]
  [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)] [∀ s, SecondCountableTopology (P s)]
  [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)] {j : ∀ s, P s → M}
  (h : FramedSlab C J P j) {K : ClosedCut J} {B : Cartan.Potential I M}

namespace FramedSlab

variable (K B) in
/-- The budgets `Q_i = D_i` for `i < m` and `Q_m = S = N_m + D_m`. -/
def sizeQ (η : ℝ) (m i : ℕ) : ℝ≥0∞ :=
  if i < m then h.sizeD K η i else h.sizeN K B m + h.sizeD K η m

variable {η : ℝ} {m : ℕ}

/-- `η ≤ D₀ ≤ Q_i`. -/
theorem le_sizeQ (i : ℕ) : ENNReal.ofReal η ≤ h.sizeQ K B η m i := by
  rw [sizeQ]
  split_ifs
  exacts [h.le_sizeD η i,(h.le_sizeD (K := K) η m).trans le_add_self]

theorem sizeQ_lt {i : ℕ} (hi : i < m) : h.sizeQ K B η m i = h.sizeD K η i := if_pos hi

theorem sizeQ_top : h.sizeQ K B η m m = h.sizeN K B m + h.sizeD K η m := if_neg (lt_irrefl m)

theorem sizeD_le_sizeQ {i : ℕ} (hi : i ≤ m) : h.sizeD K η i ≤ h.sizeQ K B η m i := by
  rcases hi.lt_or_eq with hi | rfl
  · exact (h.sizeQ_lt hi).ge
  · exact h.sizeQ_top.symm ▸ le_add_self

variable (K B η m) in
theorem sizeQ_mono : Monotone (h.sizeQ K B η m) := fun i i' hi => by
  rw [sizeQ,sizeQ]
  split_ifs with h₁ h₂
  · exact h.sizeD_mono η hi
  · exact (h.sizeD_mono η h₁.le).trans le_add_self
  · omega
  · exact le_rfl

theorem sizeQ_le (i : ℕ) : h.sizeQ K B η m i ≤ h.sizeN K B m + h.sizeD K η m := by
  rw [sizeQ]
  split_ifs with hi
  · exact (h.sizeD_mono η hi.le).trans le_add_self
  · exact le_rfl

end FramedSlab

/-- The constant `(L_m C₀)^(m+3)` of `st:fd175-1:weights`, with `L_m = (m+1) 3^(m²/16)`. -/
def weightConstant (Λ : SpatialConstants) (m : ℕ) : ℝ := (L m * Λ.zero) ^ (m + 3)

theorem one_le_weightConstant (Λ : SpatialConstants) (m : ℕ) : 1 ≤ weightConstant Λ m :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_L m) Λ.one_le_zero)

private theorem power_le (Λ : SpatialConstants) {m l : ℕ} (hl : l ≤ m + 3) :
    L m ^ l * Λ.zero ^ (l - 1) ≤ weightConstant Λ m := by
  have h₁ := one_le_L m
  have h₂ := Λ.one_le_zero
  calc L m ^ l * Λ.zero ^ (l - 1) ≤ L m ^ (m + 3) * Λ.zero ^ (m + 3) :=
        mul_le_mul (pow_le_pow_right₀ h₁ hl) (pow_le_pow_right₀ h₂ (by omega))
          (pow_nonneg (zero_le_one.trans h₂) _) (pow_nonneg (zero_le_one.trans h₁) _)
    _ = weightConstant Λ m := (mul_pow _ _ _).symm

namespace SpatialDatum

include h in
omit [∀ s, SecondCountableTopology (P s)] [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)] in
/-- The leaves are Hausdorff, since the chart embeds the slab in `ℝ⁴`. -/
theorem leaf_hausdorff (Q : ProductChart C (J.carrier ×ˢ univ)) (s : J) :
    T2Space (P s) := (Q.embedding.comp (h.level s).embedding).t2Space

variable {h} {Q : ProductChart C (J.carrier ×ˢ univ)} {Λ : SpatialConstants} {m : ℕ} {η : ℝ}
  (F : SpatialDatum h K Q B Λ m η)

include F in
theorem budget_lt_top (i : ℕ) : h.sizeQ K B η m i < ⊤ :=
  (h.sizeQ_le i).trans_lt (ENNReal.add_lt_top.mpr F.finite)

include F in
theorem budget_zero : h.sizeQ K B η m 0 ≤ ENNReal.ofReal (Λ.zero * η) := by
  rw [h.sizeQ_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one F.order)]
  exact F.initial

include F in
/-- The product for indices below `m`. -/
theorem weights_lower {l : ℕ} (hl : 1 ≤ l) (hl' : l ≤ m + 3) (i : Fin l → ℕ) (hi : ∑ ν, i ν ≤ m)
    (hm : ∀ ν, i ν < m) : ∏ ν, h.sizeQ K B η m (i ν) ≤
      ENNReal.ofReal (weightConstant Λ m) * ENNReal.ofReal η ^ (l - 1) * h.sizeD K η m := by
  have := leaf_hausdorff h Q K.start
  let hk := IsometricPullback.regular_of_coarea _ (h.leafForm_regular K.start)
  have hD (r : ℕ) : h.sizeD K η r = D (C.spatial (h.level K.start)) hk η r := rfl
  have hf : D (C.spatial (h.level K.start)) hk η m < ⊤ := F.finite.2
  have hb := leaf_balance (C.spatial (h.level K.start)) hk (h.complete K.start) F.positive F.order
    hf i hi
  have hr (r : ℕ) (hr : r ≤ m) : D (C.spatial (h.level K.start)) hk η r ≠ ⊤ :=
    ((D_mono _ hk η hr).trans_lt hf).ne
  have h₀ : (D (C.spatial (h.level K.start)) hk η 0).toReal ≤ Λ.zero * η :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg (zero_le_one.trans Λ.one_le_zero) F.positive.le)
      F.initial
  have hz : ((l:ℤ) - 1) = ((l - 1 : ℕ) : ℤ) := by omega
  rw [hz,zpow_natCast] at hb
  have hc : ∏ ν, (D (C.spatial (h.level K.start)) hk η (i ν)).toReal ≤
      weightConstant Λ m * η ^ (l - 1) * (D (C.spatial (h.level K.start)) hk η m).toReal := by
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
    calc L m ^ l * (D (C.spatial (h.level K.start)) hk η 0).toReal ^ (l - 1)
        ≤ L m ^ l * (Λ.zero * η) ^ (l - 1) := by
          have := one_le_L m
          gcongr
      _ = L m ^ l * Λ.zero ^ (l - 1) * η ^ (l - 1) := by rw [mul_pow,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (power_le Λ hl') (pow_nonneg F.positive.le _)
  have he : ∏ ν, h.sizeQ K B η m (i ν) =
      ∏ ν, D (C.spatial (h.level K.start)) hk η (i ν) :=
    Finset.prod_congr rfl fun ν _ => (h.sizeQ_lt (hm ν)).trans (hD _)
  have hp : ∏ ν, D (C.spatial (h.level K.start)) hk η (i ν) ≠ ⊤ :=
    ENNReal.prod_ne_top fun ν _ => hr _ (hm ν).le
  rw [he,hD,← ENNReal.ofReal_toReal hp,ENNReal.toReal_prod]
  refine (ENNReal.ofReal_le_ofReal hc).trans_eq ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (zero_le_one.trans (one_le_weightConstant Λ m))
    (pow_nonneg F.positive.le _)),ENNReal.ofReal_mul (zero_le_one.trans
      (one_le_weightConstant Λ m)),ENNReal.ofReal_pow F.positive.le,
    ENNReal.ofReal_toReal (hr m le_rfl)]

include F in
/-- **Lemma** `st:fd175-1:weights`. The constant depends only on `m` and `C₀`. The text has at
least two factors. -/
theorem weights {l : ℕ} (hl : 1 ≤ l) (hl' : l ≤ m + 3) (i : Fin l → ℕ) (hi : ∑ ν, i ν ≤ m) :
    (∏ ν, h.sizeQ K B η m (i ν) ≤ ENNReal.ofReal (weightConstant Λ m) *
      ENNReal.ofReal η ^ (l - 1) * (h.sizeN K B m + h.sizeD K η m)) ∧
    ((∀ ν, i ν < m) → ∏ ν, h.sizeQ K B η m (i ν) ≤
      ENNReal.ofReal (weightConstant Λ m) * ENNReal.ofReal η ^ (l - 1) * h.sizeD K η m) := by
  refine ⟨?_,F.weights_lower hl hl' i hi⟩
  by_cases hm : ∀ ν, i ν < m
  · exact (F.weights_lower hl hl' i hi hm).trans (mul_le_mul_right le_add_self _)
  push Not at hm
  obtain ⟨μ,hμ⟩ := hm
  have hs := Finset.add_sum_erase Finset.univ i (Finset.mem_univ μ)
  have hμ' : i μ = m := by omega
  have h₀ : ∀ ν ∈ Finset.univ.erase μ, i ν = 0 :=
    Finset.sum_eq_zero_iff.mp (by omega)
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ μ),hμ',h.sizeQ_top,
    Finset.prod_congr rfl fun ν hν => by rw [h₀ ν hν],Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ μ),Finset.card_fin,mul_comm]
  refine mul_le_mul_left ((pow_le_pow_left' F.budget_zero _).trans ?_) _
  rw [ENNReal.ofReal_mul (zero_le_one.trans Λ.one_le_zero),mul_pow]
  refine mul_le_mul_left ?_ _
  rw [← ENNReal.ofReal_pow (zero_le_one.trans Λ.one_le_zero)]
  exact ENNReal.ofReal_le_ofReal ((le_mul_of_one_le_left (pow_nonneg
    (zero_le_one.trans Λ.one_le_zero) _) (one_le_pow₀ (one_le_L m))).trans (power_le Λ hl'))

end SpatialDatum

end Curvature.Recovery
