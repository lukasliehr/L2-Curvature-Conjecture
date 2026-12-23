import Curvature.Recovery.Datum.FrontLetter
import Curvature.Recovery.Order.RemainderElliptic

/-!
# Derivatives of the curl correction

Lemma `st:fd175-1:curl`. The entries of `G = ([d_I,curl]B)`, `|I| = m`, are alternating sums of
the commutators `[d_I,d_p]B_l`. By the lemma on front letters all jets of order `j` of `G` are
bounded pointwise by the products `|d^r A| |d^(s+1) B|` with `r + s = m - 1 + j`. For `j = 1` the
exponents `(6,3)` and `(3,6)` and for `j = 2` the exponents `(2,6)` and `(6,2)` give the estimates.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃ u₄

namespace Curvature.Recovery

open Connection (Mat Setting)
open DivCurl (arrayNorm arrayNorm_nonneg)
open Generators (triple triple_smooth)
open LapseWords (dW)
open Leafwise (size exponent_two)
open Optical.FixedFace (Dominated)

/-! ### The correction on a slab -/

section Slab

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) (B : Fin 3 → M → Mat)

/-- The array `G = ([d_I,curl]B)` over all the words of length `r`. -/
def curlCorrection (r : ℕ) (p : M) (a : (Fin r → Fin 3) × Fin 3 × Fin 4 × Fin 4) : ℝ :=
  dW C (List.ofFn a.1) (fun q => curl C (matrices B) q a.2) p -
    curl C (fun q c => dW C (List.ofFn a.1) (fun z => matrices B z c) q) p a.2

variable {C B} (hB : ∀ l α β, SmoothScalar I fun p => B l p α β)
include hB

/-- `E_r = d^r E₀ + G` -/
theorem jetError_split (r : ℕ) (p : M) : jetError C B r p =
    fun a => jet C r (curlError C B) p a + curlCorrection C B r p a := by
  funext a
  obtain ⟨w,b⟩ := a
  have hA : SmoothArray I (matrices C.spatialA) := fun a => C.smooth_A a.1.succ a.2.1 a.2.2
  have hB' : SmoothArray I (matrices B) := fun a => hB a.1 a.2.1 a.2.2
  have h : dW C (List.ofFn w) (fun q => curlError C B q b) p =
      dW C (List.ofFn w) (fun q => matrices C.spatialA q b) p -
        dW C (List.ofFn w) (fun q => curl C (matrices B) q b) p :=
    dW_sub C _ (hA b) (hB'.curl (C := C) b) p
  rw [jet_apply,h,jetError,wordError,curlCorrection]
  ring

/-- The entries of the correction as alternating sums of the commutators `[d_I,d_k]B_l`. -/
theorem curlCorrection_list (r : ℕ) (a : (Fin r → Fin 3) × Fin 3 × Fin 4 × Fin 4) :
    (fun p => curlCorrection C B r p a) ∈
      lists (frontProducts C r (triple B)) (9 * (6 * r * 2 ^ r)) 1 := by
  obtain ⟨w,i,α,β⟩ := a
  let f (l : Fin 3) (p : M) : ℝ := B l p α β
  let c (k l : Fin 3) (p : M) : ℝ :=
    dW C (List.ofFn w) (fun q => C.d (f l) q k) p - C.d (dW C (List.ofFn w) (f l)) p k
  have hd (k l : Fin 3) : SmoothScalar I fun q => C.d (f l) q k :=
    (hB l α β).directional (C.smooth k.succ)
  have hc (k l : Fin 3) : c k l ∈ lists (frontProducts C r (triple B)) (6 * r * 2 ^ r) 1 := by
    have h := front_letter (C := C) (List.ofFn w) k (hB l α β)
    rw [List.length_ofFn] at h
    refine lists_mono (frontProducts_mono ?_) le_rfl le_rfl h
    rintro _ rfl
    exact ⟨l,α,β,rfl⟩
  have he (k l : Fin 3) : |WeylArray.epsilon i k l| ≤ 1 := by
    unfold WeylArray.epsilon
    split_ifs <;> simp
  have h : (fun p => curlCorrection C B r p (w,i,α,β)) =
      ∑ k, ∑ l, WeylArray.epsilon i k l • c k l := by
    funext p
    have h₁ : dW C (List.ofFn w) (fun q => curl C (matrices B) q (i,α,β)) p =
        ∑ k, ∑ l, WeylArray.epsilon i k l *
          dW C (List.ofFn w) (fun q => C.d (f l) q k) p := by
      have h₂ (k : Fin 3) : SmoothScalar I fun q =>
          ∑ l, WeylArray.epsilon i k l * C.d (f l) q k :=
        SmoothScalar.sum _ fun l => (SmoothScalar.constant _).mul (hd k l)
      refine (dW_sum C _ Finset.univ h₂ p).trans (Finset.sum_congr rfl fun k _ => ?_)
      refine (dW_sum C _ Finset.univ (fun l => (SmoothScalar.constant _).mul (hd k l)) p).trans
        (Finset.sum_congr rfl fun l _ => ?_)
      exact dW_const_mul C _ _ (hd k l) p
    change dW C (List.ofFn w) (fun q => curl C (matrices B) q (i,α,β)) p -
      ∑ k, ∑ l, WeylArray.epsilon i k l * C.d (dW C (List.ofFn w) (f l)) p k = _
    rw [h₁,← Finset.sum_sub_distrib]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← Finset.sum_sub_distrib,← mul_sub]
    rfl
  rw [h]
  have h₂ (k l : Fin 3) : Listed (frontProducts C r (triple B)) (6 * r * 2 ^ r) 1
      (WeylArray.epsilon i k l • c k l) :=
    Listed.smul (hc k l) _ ((mul_one _).trans_le (he k l))
  exact (Listed.sum_fin fun k => Listed.sum_fin (h₂ k)).mono subset_rfl (le_of_eq (by ring)) le_rfl

theorem curlCorrection_smooth (r : ℕ) : SmoothArray I (curlCorrection C B r) := fun a =>
  lists_smooth (frontProducts_smooth (triple_smooth hB)) (curlCorrection_list hB r a)

omit hB in
/-- A list of front products is bounded by the products of the lengths of the jets. -/
theorem front_bound {n N : ℕ} {F : M → ℝ}
    (h : F ∈ lists (frontProducts C (n + 1) (triple B)) N 1) (p : M) :
    |F p| ≤ N * leibniz C n (spatialField C) (grad C (matrices B)) p := by
  obtain ⟨q,hq,c,u,hu,hc,rfl⟩ := mem_lists.mp h
  have hL := leibniz_nonneg C n (spatialField C) (grad C (matrices B)) p
  have hb (k : Fin q) : |c k * u k p| ≤ leibniz C n (spatialField C) (grad C (matrices B)) p := by
    obtain ⟨U,V,hV,hn,j,α,β,f,⟨l,γ,δ,rfl⟩,he⟩ := hu k
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le' hV
    have h₁ : |dW C U (spatialEntry C α β j) p| ≤ arrayNorm (jet C U.length (spatialField C) p) :=
      word_le_jet C U (spatialField C) p (j,α,β)
    have h₂ : |dW C V (fun p => B l p γ δ) p| ≤
        arrayNorm (jet C s (grad C (matrices B)) p) := by
      rw [jet_gradient,← hs]
      exact word_le_jet C V (matrices B) p (l,γ,δ)
    rw [abs_mul,he]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hc k)).trans ?_
    change |dW C U (spatialEntry C α β j) p * dW C V (fun p => B l p γ δ) p| ≤ _
    rw [abs_mul]
    exact (mul_le_mul h₁ h₂ (abs_nonneg _) (arrayNorm_nonneg _)).trans
      (jetPair_le C (e := (U.length,s)) (show U.length + s = n by omega) _ _ p)
  calc |∑ k, c k * u k p| ≤ ∑ k, |c k * u k p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin q, leibniz C n (spatialField C) (grad C (matrices B)) p :=
        Finset.sum_le_sum fun k _ => hb k
    _ ≤ N * leibniz C n (spatialField C) (grad C (matrices B)) p := by
        rw [Finset.sum_const,Finset.card_fin,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) hL

/-- The constant of the pointwise bound for the jets of the correction. -/
def correctionConstant (r j : ℕ) : ℕ :=
  Fintype.card ((Fin j → Fin 3) × (Fin r → Fin 3) × Fin 3 × Fin 4 × Fin 4) *
    (2 ^ j * (9 * (6 * r * 2 ^ r)))

/-- The jets of the correction in terms of `A` and `dB`. -/
theorem jet_correction {n r j : ℕ} (hr : r + j = n + 1) (p : M) :
    arrayNorm (jet C j (curlCorrection C B r) p) ≤
      correctionConstant r j * leibniz C n (spatialField C) (grad C (matrices B)) p := by
  refine (Strategy.norm_le_sum _).trans ((Finset.sum_le_sum (g := fun _ =>
    ((2 ^ j * (9 * (6 * r * 2 ^ r)) : ℕ) : ℝ) *
      leibniz C n (spatialField C) (grad C (matrices B)) p) fun a _ => ?_).trans_eq ?_)
  · obtain ⟨w,b⟩ := a
    have h := front_word (C := C) (triple_smooth hB) (List.ofFn w) (curlCorrection_list hB r b)
    rw [List.length_ofFn,hr] at h
    rw [jet_apply]
    exact front_bound h p
  · rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,← mul_assoc,← Nat.cast_mul]
    rfl

end Slab

namespace SpatialLeaf

variable {Λ : SpatialConstants} {m : ℕ}

/-- `G` for a datum of order `m` -/
abbrev correction (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) := curlCorrection x.C x.B.B m

theorem smooth_correction (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) : SmoothArray x.I x.correction :=
  curlCorrection_smooth x.B.smooth m

section Rows

variable {p : ℝ≥0∞} {j n : ℕ} {G : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m → ℝ≥0∞}

/-- Bounds of all products `d^r A d^s dB` with `r + s = m - 1 + j` bound `d^j G`. -/
theorem correction_row (hp : 1 ≤ p) (hn : m + j = n + 1)
    (h : ∀ e ∈ Finset.antidiagonal n, size (fun x : SpatialLeaf Λ m => x.measure) p
      (fun z => jetLength e.1 (fun x => x.A) z *
        jetLength e.2 (fun x => grad x.C x.B') z) ≲ G) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets p j x.correction) ≲ G := by
  have hA := fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_A
  have hB := fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_B'.grad (C := x.C)
  have h₁ : jetLength j (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.correction) ≲
      quadratic n (fun x => x.A) fun x => grad x.C x.B' := by
    refine .of_real (correctionConstant m j) fun ⟨x,y⟩ => ?_
    rw [jetLength_eq,quadratic_eq,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (jet_correction x.B.smooth hn (x.map y))
  have h₂ := Leafwise.size_mono (μ := fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.measure)
    (quadratic_regular hA hB) h₁ p
  rw [size_jetLength] at h₂
  exact h₂.trans (quadratic_size hA hB hp h)

theorem A_small : (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 6 0 x.A) ≲
    fun x => ENNReal.ofReal x.η :=
  .le_of (fun x => (x.jets_zero 6 x.A).le) (A_low (by simp))

/-- `‖dG‖₂ ≤ C η (D_m + U)` -/
theorem correction_first (hm : 1 ≤ m) :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 2 1 x.correction) ≲ smallSize := by
  obtain ⟨n,rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1,by omega⟩
  have rA := jetLength_regular fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ (n + 1) => x.smooth_A
  have rB := jetLength_regular fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ (n + 1) =>
    x.smooth_B'.grad (C := x.C)
  have hB {p : ℝ≥0∞} {i : ℕ} {G : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ (n + 1) → ℝ≥0∞}
      (h : (fun x : SpatialLeaf Λ (n + 1) => x.jets p (i + 1) x.B') ≲ G) :
      size (fun x : SpatialLeaf Λ (n + 1) => x.measure) p
        (jetLength i fun x => grad x.C x.B') ≲ G :=
    jets_size (.le_of (fun x => (x.jets_grad p i x.B').le) h)
  have hx : (6:ℝ≥0∞)⁻¹ + 3⁻¹ = 2⁻¹ :=
    exponent_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx' : (3:ℝ≥0∞)⁻¹ + 6⁻¹ = 2⁻¹ := (add_comm _ _).trans hx
  refine correction_row (n := n + 1) (by norm_num) rfl fun e he => ?_
  have he := Finset.mem_antidiagonal.mp he
  rcases Nat.eq_zero_or_pos e.1 with h₁ | h₁
  · -- the factor `A` without derivatives
    have h₂ : e.2 = n + 1 := by omega
    rw [h₁,h₂]
    exact Leafwise.size_mul hx (rA 0) (rB (n + 1)) (jets_size A_small)
      (hB (G := lowSize) (.of_le fun x => (le_add_self.trans le_add_self)))
  rcases Nat.eq_zero_or_pos e.2 with h₂ | h₂
  · -- the factor `dB` without further derivatives
    have h₃ : e.1 = n + 1 := by omega
    rw [h₂,h₃]
    refine (Leafwise.size_mul hx' (rA (n + 1)) (rB 0) (jets_size (G := lowSize)
      (.of_le fun x => (le_self_add.trans le_self_add).trans le_add_self))
        (hB (dB_low (by simp)))).trans (.of_le fun x => (mul_comm _ _).le)
  · exact (Leafwise.size_mul hx (rA e.1) (rB e.2) (jets_size (A_six (by omega)))
      (hB (B_three (by omega)))).trans ((weight_two (by omega)).2 (by omega) (by omega))

/-- `‖d²G‖_{3/2} ≤ C η S` -/
theorem correction_second :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets (3/2) 2 x.correction) ≲ totalSize := by
  have rA := jetLength_regular fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_A
  have rB := jetLength_regular fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m =>
    x.smooth_B'.grad (C := x.C)
  have hB {p : ℝ≥0∞} {i : ℕ} {G : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m → ℝ≥0∞}
      (h : (fun x : SpatialLeaf Λ m => x.jets p (i + 1) x.B') ≲ G) :
      size (fun x : SpatialLeaf Λ m => x.measure) p
        (jetLength i fun x => grad x.C x.B') ≲ G :=
    jets_size (.le_of (fun x => (x.jets_grad p i x.B').le) h)
  have h₀ : (3/2:ℝ≥0∞) ≠ 0 := by simp
  have h₁ : (1:ℝ≥0∞) ≤ 3/2 := by
    rw [ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num))]
    norm_num
  have hx : (6:ℝ≥0∞)⁻¹ + 2⁻¹ = (3/2)⁻¹ :=
    exponent_two (by norm_num) (by norm_num) h₀ (by norm_num [ENNReal.toReal_div])
  have hx' : (2:ℝ≥0∞)⁻¹ + 6⁻¹ = (3/2)⁻¹ := (add_comm _ _).trans hx
  refine correction_row (n := m + 1) h₁ rfl fun e he => ?_
  have he := Finset.mem_antidiagonal.mp he
  obtain ⟨i,k⟩ := e
  cases i with
  | zero =>
    obtain rfl : k = m + 1 := by simpa using he
    exact (Leafwise.size_mul hx (rA 0) (rB (m + 1)) (jets_size (A_six (Nat.zero_le m)))
      (hB (B_two le_rfl))).trans (weight_two (by omega)).1
  | succ i =>
    have hk : i + k = m := by
      have h : i + 1 + k = m + 1 := he
      omega
    exact (Leafwise.size_mul hx' (rA (i + 1)) (rB k) (jets_size (A_two (by omega)))
      (hB (B_six (by omega)))).trans (weight_two (by omega)).1

end Rows

end SpatialLeaf

open SpatialLeaf in
/-- **Lemma** `st:fd175-1:curl`. For `G = ([d_I,curl]B)`, `|I| = m`, one has `E_m = d^m E₀ + G`,
`‖dG‖₂ ≤ C η (D_m + U)` and `‖d²G‖_{3/2} ≤ C η S`, `S = N_m + D_m`, on every leaf, with one constant
for all data with the fixed parameters. -/
theorem curl_correction (Λ : SpatialConstants) (m : ℕ) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ (D : SpatialModel.{u₁,u₂,u₃,u₄} Λ m) (s : D.K.interval),
      let G := curlCorrection D.C D.B.B m
      (∀ p, jetError D.C D.B.B m p = fun a => jet D.C m (curlError D.C D.B.B) p a + G p a) ∧
      (D.h.over D.K).slice 2 (grad D.C G) s ≤ ENNReal.ofReal c *
        (ENNReal.ofReal D.η * (D.h.sizeD D.K D.η m + D.h.topU D.K D.B m s)) ∧
      (D.h.over D.K).slice (3/2) (jet D.C 2 G) s ≤ ENNReal.ofReal c *
        (ENNReal.ofReal D.η * (D.h.sizeN D.K D.B m + D.h.sizeD D.K D.η m)) := by
  by_cases hm : 1 ≤ m
  · obtain ⟨c₁,h₁,hc₁⟩ := (correction_first.{u₁,u₂,u₃,u₄} (Λ := Λ) hm).bound
    obtain ⟨c₂,h₂,hc₂⟩ := (correction_second.{u₁,u₂,u₃,u₄} (Λ := Λ) (m := m)).bound
    refine ⟨max c₁ c₂,h₁.trans (le_max_left _ _),fun D s => ?_⟩
    let x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m := ⟨D,s⟩
    refine ⟨jetError_split D.B.smooth m,?_,?_⟩
    · refine (x.jets_one 2 x.correction).symm.trans_le ((hc₁ x).trans ?_)
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _
    · have h := (hc₂ x).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right c₁ c₂)) _)
      rw [totalSize,x.Q_top] at h
      exact h
  · exact ⟨1,le_rfl,fun D _ => (hm D.datum.order).elim⟩

end Curvature.Recovery
