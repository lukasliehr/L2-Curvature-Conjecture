import Curvature.Recovery.CapProducts.GraphArrays
import Curvature.Recovery.CapProducts.InductionStep

/-!
# The three scalar graph terms at a cap

Lemma `st:fd177-1:graph-norms`. The bounds of `n_i` and `d^(i+1) A₀` through the order `m` give
`Y_m ≤ 2K D_m` and `W_m ≤ (1+√(2K)) η D_m`. For every word of length `m` the arrays `∇² d_W B`,
`∇ T d_W B` and `d d_W B` are represented by `𝒬_m` and by entries which are contained in `n_m`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Pointwise Topology
noncomputable section

namespace Curvature.Recovery.CapProducts

open Connection (Setting)
open Harmonic (X)
open Strategy (Pair)

section Cap

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {S Λ : ℝ} {P : FramedProduct C 0 S Λ} {B : Cartan.Potential I M}
  {η L CS CH K c : ℝ} {j m : ℕ} {s : P.J}

variable (P B) in
/-- The sum `∑_{|W|=m} (‖∇² d_W B‖₂ + ‖∇ T d_W B‖₂ + ‖d(d_W B)‖₂)` over the independent entries.
By `hessianArray_length` and `gradient_length` these are the intrinsic norms of the cap. -/
def graphSize (m : ℕ) (s : P.J) : ℝ≥0∞ := ∑ w : Fin m → Fin 3,
  (P.slab.leaves.slice 2 (hessianArray C (wordArray C (List.ofFn w) (upper B.B))) s +
    P.slab.leaves.slice 2 (grad C (time C (wordArray C (List.ofFn w) (upper B.B)))) s +
    P.slab.leaves.slice 2 (grad C (wordArray C (List.ofFn w) (upper B.B))) s)

/-- `Y_j ≤ n_j + ‖d^(j+1) A₀‖₂` -/
theorem topSize_le_ordered (s : P.J) (j : ℕ) : topSize P B j s ≤ P.slab.orderedSize B j s +
    P.slab.leaves.slice 2 (jet C (j + 1) (timeArray C)) s := by
  refine le_of_eq_of_le ?_ (add_le_add (ordered_summand B s j) le_rfl)
  rw [topSize]
  ring

theorem topSize_le (hK : 0 ≤ K) (hη : η ≤ 1)
    (h : P.slab.orderedSize B j s ≤ ENNReal.ofReal K * P.slab.geometricSize η j s ∧
      P.slab.leaves.slice 2 (jet C (j + 1) (timeArray C)) s ≤
        ENNReal.ofReal (K * η) * P.slab.geometricSize η j s) :
    topSize P B j s ≤ ENNReal.ofReal (2 * K) * P.slab.geometricSize η j s := by
  refine (topSize_le_ordered s j).trans ((add_le_add h.1 (h.2.trans (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hK hη)) _))).trans_eq ?_)
  rw [← add_mul,← ENNReal.ofReal_add hK hK,two_mul]

/-- `W_j ≤ (1+√q) η D_j` when `Y_j ≤ q D_j`. -/
theorem productSize_le {q : ℝ} (hq : 0 ≤ q) (hη : 0 ≤ η)
    (hY : topSize P B j s ≤ ENNReal.ofReal q * P.slab.geometricSize η j s) :
    productSize P B η j s ≤ ENNReal.ofReal ((1 + √q) * η) * P.slab.geometricSize η j s := by
  have hD : P.slab.geometricSize η (j - 1) s ≤ P.slab.geometricSize η j s :=
    geometricSize_mono η s (Nat.sub_le j 1)
  rw [productSize]
  generalize P.slab.geometricSize η j s = D at hD hY ⊢
  have hhalf : (0:ℝ) ≤ 1/2 := by norm_num
  have h : (P.slab.geometricSize η (j - 1) s * topSize P B j s) ^ (1/2:ℝ) ≤
      ENNReal.ofReal √q * D := by
    calc _ ≤ (D * (ENNReal.ofReal q * D)) ^ (1/2:ℝ) :=
          ENNReal.rpow_le_rpow (mul_le_mul' hD hY) hhalf
      _ = (ENNReal.ofReal q * D ^ (2:ℝ)) ^ (1/2:ℝ) := by
          rw [ENNReal.rpow_two]
          congr 1
          ring
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hhalf,ENNReal.ofReal_rpow_of_nonneg hq hhalf,
            ← Real.sqrt_eq_rpow,← ENNReal.rpow_mul]
          norm_num
  calc _ ≤ ENNReal.ofReal η * (D + ENNReal.ofReal √q * D) :=
        mul_le_mul_right (add_le_add le_rfl h) _
    _ = _ := by
        rw [mul_comm (1 + √q),ENNReal.ofReal_mul hη,ENNReal.ofReal_add zero_le_one
          (Real.sqrt_nonneg q),ENNReal.ofReal_one,mul_assoc,add_mul,one_mul]

theorem orderedSize_mono (s : P.J) : Monotone fun j => P.slab.orderedSize B j s :=
  monotone_nat_of_le_succ fun j => by
    rw [FramedSlab.orderedSize,FramedSlab.orderedSize,Finset.sum_range_succ _ (j + 1)]
    exact le_self_add

/-- The budget of the three arrays of one word. -/
def graphBudget (m : ℕ) : ℝ := Fintype.card (Fin 3 × Fin 3 × Fin 3 × Pair) * (1 + 3) +
  Fintype.card (Fin 3 × Fin 3 × Pair) * (1 + defectBudget m) +
    Fintype.card (Fin 3 × Fin 3 × Pair) * 1

theorem graphBudget_nonneg (m : ℕ) : 0 ≤ graphBudget m := by
  have := defectBudget_nonneg m
  rw [graphBudget]
  positivity

/-- The three terms of one word are bounded by `n_m + W_m`. -/
theorem graph_word (hc : 1 ≤ c) (hm : 1 ≤ m)
    (hq : ∀ F ∈ capQuadratic P B s m, eLpNorm F 2 (P.slab.leaves.measure s) ≤
      ENNReal.ofReal c * productSize P B η m s) (W : List (Fin 3)) (hW : W.length = m) :
    P.slab.leaves.slice 2 (hessianArray C (wordArray C W (upper B.B))) s +
      P.slab.leaves.slice 2 (grad C (time C (wordArray C W (upper B.B)))) s +
      P.slab.leaves.slice 2 (grad C (wordArray C W (upper B.B))) s ≤
        ENNReal.ofReal (graphBudget m * c) *
          (P.slab.orderedSize B m s + productSize P B η m s) := by
  have hd := defectBudget_nonneg m
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  have hB := potential_smooth B
  have hs := ordered_summand B s m
  have h₂ : P.slab.leaves.slice 2 (jet C (m + 2) (upper B.B)) s ≤ P.slab.orderedSize B m s := by
    rw [slice_jet_grad 2 (upper B.B) (m + 1) s]
    exact (le_add_self.trans le_self_add).trans hs
  have h₁ : P.slab.leaves.slice 2 (jet C (m + 1) (upper B.B)) s ≤ P.slab.orderedSize B m s := by
    obtain ⟨n,rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1,by omega⟩
    rw [slice_jet_grad 2 (upper B.B) (n + 1) s]
    exact ((le_add_self.trans le_self_add).trans (ordered_summand B s n)).trans
      (orderedSize_mono s n.le_succ)
  have hrow {κ κ' : Type} [Fintype κ] [Fintype κ'] {Y : M → κ → ℝ} {V : M → κ' → ℝ} {N : ℝ} {p : ℕ}
      (hY : SmoothArray I Y) (hN : 0 ≤ N)
      (hn : P.slab.leaves.slice 2 (jet C p Y) s ≤ P.slab.orderedSize B m s)
      (h : Represented (slabQuadratic C B m ∪ entries I (slabFrame C) p Y) N V) :
      P.slab.leaves.slice 2 V s ≤ ENNReal.ofReal (N * c) *
        (P.slab.orderedSize B m s + productSize P B η m s) := by
    have hr := h.restrict (P.leaf s)
    rw [image_union,← capQuadratic_eq,image_entries hY] at hr
    exact array_row hc hN le_rfl hq
      (fun F hF => ⟨(entries_row hY p F hF).1,(entries_row hY p F hF).2.trans hn⟩) hr
  have g₁ := hrow hB (by positivity) h₂ (hessian_word_represented B W hW)
  have g₂ := hrow (rateArray_smooth C B) (by positivity) (le_add_self.trans hs)
    (time_word_represented B W hW)
  have g₃ := hrow hB (by positivity) h₁
    ((gradient_word_represented (upper B.B) W hW).mono subset_union_right le_rfl)
  refine (add_le_add (add_le_add g₁ g₂) g₃).trans_eq ?_
  rw [← add_mul,← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),← add_mul,← add_mul]
  rfl

end Cap

/-- **Lemma** `st:fd177-1:graph-norms`. For `m ≥ 1` and `K, C₀, L, C_S ≥ 1` with `K ≥ L` there is a
constant `c` depending only on these parameters. On every cap with `D_m < ∞` and `D₀ ≤ C₀ η` the
bounds `n_i ≤ K D_i` and `‖d^(i+1) A₀‖₂ ≤ K η D_i` for `i ≤ m` imply
`∑_{|W|=m} (‖∇² d_W B‖₂ + ‖∇ T d_W B‖₂ + ‖d(d_W B)‖₂) ≤ c D_m`. -/
theorem graph_norms (m : ℕ) (hm : 1 ≤ m) (K C₀ L CS : ℝ) (hK : 1 ≤ K) (h₀ : 1 ≤ C₀) (hS : 1 ≤ CS)
    (hL : L ≤ K) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
      [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ} {C : Setting I g t} {S Λ : ℝ}
      {P : FramedProduct C 0 S Λ} {B : Cartan.Potential I M} {η CH : ℝ},
      CapSetting P B η L CS CH → ∀ s : P.J, P.slab.geometricSize η m s < ⊤ →
      P.slab.geometricSize η 0 s ≤ ENNReal.ofReal (C₀ * η) →
      (∀ i ≤ m, P.slab.orderedSize B i s ≤ ENNReal.ofReal K * P.slab.geometricSize η i s ∧
        P.slab.leaves.slice 2 (jet C (i + 1) (timeArray C)) s ≤
          ENNReal.ofReal (K * η) * P.slab.geometricSize η i s) →
      graphSize P B m s ≤ ENNReal.ofReal c * P.slab.geometricSize η m s := by
  obtain ⟨c,hc,hprod⟩ := product_bounds m hm K C₀ CS hK h₀ hS
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hb := graphBudget_nonneg m
  have hr := Real.sqrt_nonneg (2 * K)
  refine ⟨1 + 3 ^ m * (graphBudget m * c * (K + (1 + √(2 * K)))),
    le_add_of_nonneg_right (by positivity),?_⟩
  intro E H M _ _ _ _ _ _ I _ g t C S Λ P B η CH h s hf hz hlow
  have hη : 0 ≤ η := h.positive.le
  have hq := (hprod h hL).2 s hf hz (lower_estimates h.small hK₀ fun i hi => hlow i hi.le)
  have hW := (productSize_le (by positivity) hη (topSize_le hK₀ h.small (hlow m le_rfl))).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right (by positivity : 0 ≤ 1 + √(2 * K)) h.small)) _)
  have hG : P.slab.orderedSize B m s + productSize P B η m s ≤
      ENNReal.ofReal (K + (1 + √(2 * K))) * P.slab.geometricSize η m s := by
    refine (add_le_add (hlow m le_rfl).1 hW).trans_eq ?_
    rw [← add_mul,← ENNReal.ofReal_add hK₀ (by positivity)]
  calc graphSize P B m s ≤ ∑ _w : Fin m → Fin 3, ENNReal.ofReal (graphBudget m * c) *
        (ENNReal.ofReal (K + (1 + √(2 * K))) * P.slab.geometricSize η m s) :=
        Finset.sum_le_sum fun w _ => (graph_word hc hm hq (List.ofFn w) List.length_ofFn).trans
          (mul_le_mul_right hG _)
    _ = ENNReal.ofReal (3 ^ m * (graphBudget m * c * (K + (1 + √(2 * K))))) *
        P.slab.geometricSize η m s := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
          nsmul_eq_mul,← mul_assoc (ENNReal.ofReal (graphBudget m * c)),
          ← ENNReal.ofReal_mul (by positivity),← mul_assoc,
          ENNReal.ofReal_mul (p := (3:ℝ) ^ m) (by positivity)]
        congr 2
        rw [ENNReal.ofReal_pow (by norm_num)]
        push_cast
        norm_num
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)) _

end Curvature.Recovery.CapProducts
