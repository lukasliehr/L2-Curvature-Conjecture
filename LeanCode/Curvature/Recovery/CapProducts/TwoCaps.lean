import Curvature.Recovery.CapProducts.Factors

/-!
# Products at the top cap order

Lemma `st:fd177-1:product-bounds`. The factors are measured on the cap `s` and their bounds are the
sizes of a second cap `a`. With at least three factors the first three are in `L⁶` and the others
in `L^∞`, and two factors of weight at least two are in `L⁶` and `L³`. The indices then have sum at
most `j` and the index balance gives one factor `D₀`, which is small. The pair with the weights
`1` and `j+1` gives the term with the square root.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery.CapProducts

open Balance (constant)
open Connection (Setting)
open Harmonic (X volumeMeasure)

/-- The constant `(4 C_S² M c_j C₀)^(j+2)` of `st:fd177-1:product-bounds`. -/
def productConstant (j : ℕ) (K C₀ CS : ℝ) : ℝ := (4 * CS ^ 2 * K * constant j * C₀) ^ (j + 2)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {S Λ : ℝ} {P : FramedProduct C 0 S Λ} {B : Cartan.Potential I M}
  {η Λ₀ CS CH K C₀ : ℝ} {Y : ℝ≥0∞} {j l : ℕ} {s a : P.J}

theorem one_le_productConstant (j : ℕ) (hK : 1 ≤ K) (h₀ : 1 ≤ C₀) (hS : 1 ≤ CS) :
    1 ≤ productConstant j K C₀ CS := by
  have hc := one_le_constant j
  have h₁ : 1 ≤ 4 * CS ^ 2 * K := by nlinarith only [hS,hK,one_le_pow₀ (n := 2) hS]
  exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₁ hc) h₀)

/-- Each weight leaves at least one unit for every other factor. -/
theorem weight_le {w : Fin l → ℕ} (hw : ∀ i, 1 ≤ w i) (k : Fin l) :
    w k + (l - 1) ≤ ∑ i, w i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  refine Nat.add_le_add_left ?_ _
  have h := Finset.card_nsmul_le_sum (Finset.univ.erase k) w 1 fun i _ => hw i
  rwa [Finset.card_erase_of_mem (Finset.mem_univ k),Finset.card_fin,smul_eq_mul,mul_one] at h

/-- Hölder's inequality with the exponents `q` and the index balance. -/
theorem holder_balance (h : CapSetting P B η Λ₀ CS CH) (hj : 1 ≤ j) (hK : 1 ≤ K) (h₁ : 1 ≤ C₀)
    (hf : P.slab.geometricSize η j a < ⊤)
    (h₀ : P.slab.geometricSize η 0 a ≤ ENNReal.ofReal (C₀ * η)) (hl : 2 ≤ l) (hl' : l ≤ j + 2)
    {z : Fin l → X → ℝ} (hz : ∀ i, ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ (z i)) {q : Fin l → ℝ≥0∞}
    (hq : (2:ℝ≥0∞)⁻¹ = ∑ i, (q i)⁻¹) {i : Fin l → ℕ} (hi : ∑ k, i k ≤ j)
    (hb : ∀ k, eLpNorm (z k) (q k) (P.slab.leaves.measure s) ≤
      ENNReal.ofReal (4 * CS ^ 2 * K) * P.slab.geometricSize η (i k) a) :
    eLpNorm (fun x => ∏ k, z k x) 2 (P.slab.leaves.measure s) ≤
      ENNReal.ofReal (productConstant j K C₀ CS) *
        (ENNReal.ofReal η * P.slab.geometricSize η j a) := by
  have hS := h.one_le_S
  have hη := h.positive.le
  have hc := one_le_constant j
  have hc₀ : 0 ≤ constant j := zero_le_one.trans hc
  have h₁₀ : 0 ≤ C₀ := zero_le_one.trans h₁
  have hA : 1 ≤ 4 * CS ^ 2 * K := by nlinarith only [hS,hK,one_le_pow₀ (n := 2) hS]
  have hA₀ : 0 ≤ 4 * CS ^ 2 * K := zero_le_one.trans hA
  have : Nonempty (Fin l) := ⟨⟨0,by omega⟩⟩
  have hsmall : (C₀ * η) ^ (l - 1) ≤ C₀ ^ l * η := by
    rw [mul_pow]
    refine mul_le_mul (pow_le_pow_right₀ h₁ (Nat.sub_le l 1)) ?_ (pow_nonneg hη _)
      (pow_nonneg h₁₀ _)
    exact (pow_le_pow_of_le_one hη h.small (by omega : 1 ≤ l - 1)).trans_eq (pow_one η)
  calc _ ≤ ∏ k, eLpNorm (z k) (q k) (P.slab.leaves.measure s) :=
        eLpNorm_finset_prod_le Finset.univ_nonempty hq.symm
          fun k _ => (hz k).continuous.aestronglyMeasurable
    _ ≤ ∏ k, ENNReal.ofReal (4 * CS ^ 2 * K) * P.slab.geometricSize η (i k) a :=
        Finset.prod_le_prod' fun k _ => hb k
    _ = ENNReal.ofReal (4 * CS ^ 2 * K) ^ l * ∏ k, P.slab.geometricSize η (i k) a := by
        rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_fin]
    _ ≤ ENNReal.ofReal (4 * CS ^ 2 * K) ^ l * (ENNReal.ofReal (constant j ^ l) *
        ENNReal.ofReal (C₀ * η) ^ (l - 1) * P.slab.geometricSize η j a) :=
        mul_le_mul_right ((cap_balance h hj hf (by omega) i hi).trans
          (mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h₀ _) _) _)) _
    _ = ENNReal.ofReal ((4 * CS ^ 2 * K) ^ l * (constant j ^ l * (C₀ * η) ^ (l - 1))) *
        P.slab.geometricSize η j a := by
        rw [ENNReal.ofReal_mul (pow_nonneg hA₀ l),ENNReal.ofReal_mul (pow_nonneg hc₀ l),
          ENNReal.ofReal_pow hA₀,ENNReal.ofReal_pow (mul_nonneg h₁₀ hη)]
        ring
    _ ≤ ENNReal.ofReal (productConstant j K C₀ CS * η) * P.slab.geometricSize η j a := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        calc _ ≤ (4 * CS ^ 2 * K) ^ l * (constant j ^ l * (C₀ ^ l * η)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsmall (pow_nonneg hc₀ _))
                (pow_nonneg hA₀ _)
          _ = (4 * CS ^ 2 * K * constant j * C₀) ^ l * η := by
              rw [mul_pow _ C₀,mul_pow _ (constant j)]
              ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le
              (one_le_mul_of_one_le_of_one_le hA hc) h₁) hl') hη
    _ = _ := by
        rw [ENNReal.ofReal_mul (zero_le_one.trans (one_le_productConstant j hK h₁ hS)),mul_assoc]

/-- The pair of factors with the weights `1` and `j+1`. -/
theorem top_pair (h : CapSetting P B η Λ₀ CS CH) (hj : 1 ≤ j) (hK : 1 ≤ K) (h₁ : 1 ≤ C₀)
    (hf : P.slab.geometricSize η j a < ⊤) (hY : Y < ⊤) {u v : X → ℝ}
    (hu : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ u) (hv : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ v)
    (hbu : FactorBounds P η K Y j s a 1 u) (hbv : FactorBounds P η K Y j s a (j + 1) v) :
    eLpNorm (fun x => u x * v x) 2 (P.slab.leaves.measure s) ≤
      ENNReal.ofReal (productConstant j K C₀ CS) * (ENNReal.ofReal η *
        (P.slab.geometricSize η (j - 1) a * Y) ^ (1/2:ℝ)) := by
  have hS := h.one_le_S
  have hη := h.positive.le
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hc := one_le_constant j
  have hq : (2:ℝ≥0∞)⁻¹ = ∑ i, ((![6,3] : Fin 2 → ℝ≥0∞) i)⁻¹ := by
    rw [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
      show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp,show (6:ℝ≥0∞) = ENNReal.ofReal 6 by simp,
      show (3:ℝ≥0∞) = ENNReal.ofReal 3 by simp,← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num),← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hH := eLpNorm_finset_prod_le (μ := P.slab.leaves.measure s) (f := ![u,v])
    (Finset.univ_nonempty (α := Fin 2)) hq.symm (fun i _ => by
      fin_cases i
      · exact hu.continuous.aestronglyMeasurable
      · exact hv.continuous.aestronglyMeasurable)
  simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hH
  calc _ ≤ eLpNorm u 6 (P.slab.leaves.measure s) * eLpNorm v 3 (P.slab.leaves.measure s) := hH
    _ ≤ ENNReal.ofReal (K * η) * (ENNReal.ofReal (CS * K) *
        (P.slab.geometricSize η (j - 1) a * Y) ^ (1/2:ℝ)) :=
        mul_le_mul' (hbu.low rfl) (hbv.three_top (by omega) hv hf h hK hj rfl hY)
    _ = ENNReal.ofReal (CS * K ^ 2 * η) * (P.slab.geometricSize η (j - 1) a * Y) ^ (1/2:ℝ) := by
        rw [← mul_assoc,← ENNReal.ofReal_mul (mul_nonneg hK₀ hη)]
        ring_nf
    _ ≤ ENNReal.ofReal (productConstant j K C₀ CS * η) *
        (P.slab.geometricSize η (j - 1) a * Y) ^ (1/2:ℝ) := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hη)) _
        have hA : CS * K ≤ 4 * CS ^ 2 * K * constant j * C₀ := by
          calc CS * K ≤ 4 * CS ^ 2 * K :=
                mul_le_mul_of_nonneg_right (by nlinarith only [hS]) hK₀
            _ ≤ 4 * CS ^ 2 * K * constant j := le_mul_of_one_le_right (by positivity) hc
            _ ≤ _ := le_mul_of_one_le_right (by positivity) h₁
        have hA₁ : 1 ≤ CS * K := one_le_mul_of_one_le_of_one_le hS hK
        calc CS * K ^ 2 ≤ (CS * K) ^ 2 := by
              rw [mul_pow]
              exact mul_le_mul_of_nonneg_right (by nlinarith only [hS]) (sq_nonneg K)
          _ ≤ (4 * CS ^ 2 * K * constant j * C₀) ^ 2 :=
              pow_le_pow_left₀ (zero_le_one.trans hA₁) hA 2
          _ ≤ _ := pow_le_pow_right₀ (hA₁.trans hA) (by omega)
    _ = _ := by
        rw [ENNReal.ofReal_mul (zero_le_one.trans (one_le_productConstant j hK h₁ hS)),mul_assoc]

/-- The estimate with two caps. -/
theorem two_caps (h : CapSetting P B η Λ₀ CS CH) (hj : 1 ≤ j) (hK : 1 ≤ K) (h₁ : 1 ≤ C₀)
    (hf : P.slab.geometricSize η j a < ⊤)
    (h₀ : P.slab.geometricSize η 0 a ≤ ENNReal.ofReal (C₀ * η)) (hY : Y < ⊤) (hl : 2 ≤ l)
    {w : Fin l → ℕ} (hw : ∀ i, 1 ≤ w i) (hs : ∑ i, w i = j + 2) {z : Fin l → X → ℝ}
    (hz : ∀ i, ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ (z i)) (hb : ∀ i, FactorBounds P η K Y j s a (w i) (z i)) :
    eLpNorm (fun x => ∏ i, z i x) 2 (P.slab.leaves.measure s) ≤
      ENNReal.ofReal (productConstant j K C₀ CS) * (ENNReal.ofReal η *
        (P.slab.geometricSize η j a + (P.slab.geometricSize η (j - 1) a * Y) ^ (1/2:ℝ))) := by
  have hwl (k : Fin l) : w k + (l - 1) ≤ j + 2 := hs ▸ weight_le hw k
  have hlj : l ≤ j + 2 := by
    have := hwl ⟨0,by omega⟩
    have := hw ⟨0,by omega⟩
    omega
  have hleft {A : ℝ≥0∞} (hA : A ≤ ENNReal.ofReal (productConstant j K C₀ CS) *
      (ENNReal.ofReal η * P.slab.geometricSize η j a)) :
      A ≤ ENNReal.ofReal (productConstant j K C₀ CS) * (ENNReal.ofReal η *
        (P.slab.geometricSize η j a + (P.slab.geometricSize η (j - 1) a * Y) ^ (1/2:ℝ))) :=
    hA.trans (mul_le_mul_right (mul_le_mul_right le_self_add _) _)
  have hright {A : ℝ≥0∞} (hA : A ≤ ENNReal.ofReal (productConstant j K C₀ CS) *
      (ENNReal.ofReal η * (P.slab.geometricSize η (j - 1) a * Y) ^ (1/2:ℝ))) :
      A ≤ ENNReal.ofReal (productConstant j K C₀ CS) * (ENNReal.ofReal η *
        (P.slab.geometricSize η j a + (P.slab.geometricSize η (j - 1) a * Y) ^ (1/2:ℝ))) :=
    hA.trans (mul_le_mul_right (mul_le_mul_right le_add_self _) _)
  have hcast {m n : ℕ} (e : m = n) {u : X → ℝ} (hu : FactorBounds P η K Y j s a m u) :
      FactorBounds P η K Y j s a n u := e ▸ hu
  rcases (show l = 2 ∨ 3 ≤ l by omega) with rfl | hl₃
  · rw [Fin.sum_univ_two] at hs
    have h0 := hw 0
    have h1 := hw 1
    by_cases h01 : w 0 = 1
    · have h11 : w 1 = j + 1 := by omega
      simp only [Fin.prod_univ_two]
      exact hright (top_pair h hj hK h₁ hf hY (hz 0) (hz 1) (hcast h01 (hb 0))
        (hcast h11 (hb 1)))
    by_cases h10 : w 1 = 1
    · have h00 : w 0 = j + 1 := by omega
      have hm : (fun x => ∏ i, z i x) = fun x => z 1 x * z 0 x := by
        funext x
        rw [Fin.prod_univ_two,mul_comm]
      rw [hm]
      exact hright (top_pair h hj hK h₁ hf hY (hz 1) (hz 0) (hcast h10 (hb 1))
        (hcast h00 (hb 0)))
    refine hleft (holder_balance h hj hK h₁ hf h₀ hl hlj hz (q := ![6,3])
      (i := ![w 0 - 1,w 1 - 1]) ?_ ?_ ?_)
    · rw [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
        show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp,show (6:ℝ≥0∞) = ENNReal.ofReal 6 by simp,
        show (3:ℝ≥0∞) = ENNReal.ofReal 3 by simp,← ENNReal.ofReal_inv_of_pos (by norm_num),
        ← ENNReal.ofReal_inv_of_pos (by norm_num),← ENNReal.ofReal_inv_of_pos (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    · rw [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
      omega
    · rw [Fin.forall_fin_two]
      exact ⟨(hb 0).six h0 (hz 0) hf h hK (by omega),
        (hb 1).three h1 (hz 1) hf h hK (by omega) (by omega)⟩
  -- three factors in `L⁶` and the others in `L^∞`
  · obtain ⟨n,rfl⟩ : ∃ n, l = 3 + n := ⟨l - 3,by omega⟩
    refine hleft (holder_balance h hj hK h₁ hf h₀ hl hlj hz
      (q := Fin.append (fun _ : Fin 3 => 6) fun _ : Fin n => ⊤)
      (i := Fin.append (fun k : Fin 3 => w (Fin.castAdd n k) - 1) fun k : Fin n =>
        w (Fin.natAdd 3 k)) ?_ ?_ ?_)
    · simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right,ENNReal.inv_top,
        Finset.sum_const_zero,add_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
      rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp,show (6:ℝ≥0∞) = ENNReal.ofReal 6 by simp,
        ← ENNReal.ofReal_inv_of_pos (by norm_num),← ENNReal.ofReal_inv_of_pos (by norm_num),
        nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    · rw [Fin.sum_univ_add] at hs ⊢
      simp only [Fin.append_left,Fin.append_right]
      have hle : ∑ k : Fin 3, (w (Fin.castAdd n k) - 1) ≤ ∑ k : Fin 3, w (Fin.castAdd n k) :=
        Finset.sum_le_sum fun k _ => Nat.sub_le _ _
      rw [Fin.sum_univ_three] at hs hle ⊢
      have h0 := hw (Fin.castAdd n 0)
      have h1 := hw (Fin.castAdd n 1)
      have h2 := hw (Fin.castAdd n 2)
      omega
    · refine Fin.addCases (fun k => ?_) (fun k => ?_)
      · rw [Fin.append_left,Fin.append_left]
        have hk := hwl (Fin.castAdd n k)
        exact (hb _).six (hw _) (hz _) hf h hK (by omega)
      · rw [Fin.append_right,Fin.append_right]
        have hk := hwl (Fin.natAdd 3 k)
        have hn := k.isLt
        exact (hb _).bounded (hw _) (hz _) hf h hK (by omega)

/-! ### The class `𝒬_j` on a single cap -/

/-- The five bounds for the entries of `d^q (A,A₀,dB,TB)`. -/
theorem first_factor (h : CapSetting P B η Λ₀ CS CH) (hK : Λ₀ ≤ K) {q w : ℕ}
    (hl : LowerEstimates P B K η j s) {z : X → ℝ} (hz : z ∈ capU P B s q) (hw : w = q + 1)
    (hj : w ≤ j + 1) : FactorBounds P η K (topSize P B j s) j s s w z := by
  have hlow {A : ℝ≥0∞} (hA : A ≤ ENNReal.ofReal (Λ₀ * η)) : A ≤ ENNReal.ofReal (K * η) :=
    hA.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hK h.positive.le))
  have hs := h.low s
  have hm₁ : P.slab.leaves.slice 6 (spaceArray C) s ≤
      P.slab.leaves.meet (upper C.spatialA) [2,6] s := P.slab.leaves.slice_le_meet (by simp) s
  have hm₃ : P.slab.leaves.slice 6 (gradArray C B) s ≤
      P.slab.leaves.meet (grad C (upper B.B)) [2,6] s := P.slab.leaves.slice_le_meet (by simp) s
  have hY : topSize P B j s = _ := rfl
  have hz' : z ∈ entries 𝓘(ℝ,X) (capFrame P s) q (joined (fun x => spaceArray C (P.leaf s x))
      (joined (fun x => timeArray C (P.leaf s x)) (joined (fun x => gradArray C B (P.leaf s x))
        fun x => rateArray C B (P.leaf s x)))) := by
    have he : (fun x => connectionArray C B (P.leaf s x)) =
        joined (fun x => spaceArray C (P.leaf s x)) (joined (fun x => timeArray C (P.leaf s x))
          (joined (fun x => gradArray C B (P.leaf s x)) fun x => rateArray C B (P.leaf s x))) := by
      funext x b
      rcases b with b | b | b | b <;> rfl
    exact he ▸ hz
  simp only [entries_joined,mem_union] at hz'
  rcases hz' with hz' | hz' | hz' | hz'
  · refine entry_factor (c := 0) (spaceArray_smooth C) (fun _ => hlow (hm₁.trans ?_))
      (fun n i hn hi => ?_) (fun n hn => ?_) hz' (by omega) hj
    · exact ((((le_self_add.trans le_self_add).trans le_self_add).trans le_self_add).trans
        le_self_add).trans hs
    · obtain rfl : n = i + 1 := by omega
      exact hl.space i hi
    · obtain rfl : n = j + 1 := by omega
      exact ((le_self_add.trans le_self_add).trans le_self_add).trans le_add_self
  · refine entry_factor (c := 0) (timeArray_smooth C) (fun _ => hlow (le_trans ?_ hs))
      (fun n i hn hi => ?_) (fun n hn => ?_) hz' (by omega) hj
    · exact (((le_add_self.trans le_self_add).trans le_self_add).trans le_self_add).trans
        le_self_add
    · obtain rfl : n = i + 1 := by omega
      exact hl.time i hi
    · obtain rfl : n = j + 1 := by omega
      exact ((le_add_self.trans le_self_add).trans le_self_add).trans le_add_self
  · refine entry_factor (c := 0) (gradArray_smooth C B) (fun _ => hlow (hm₃.trans ?_))
      (fun n i hn hi => ?_) (fun n hn => ?_) hz' (by omega) hj
    · exact ((le_add_self.trans le_self_add).trans le_self_add).trans hs
    · obtain rfl : n = i + 1 := by omega
      exact hl.gradient i hi
    · obtain rfl : n = j + 1 := by omega
      exact (le_add_self.trans le_self_add).trans le_add_self
  · refine entry_factor (c := 0) (rateArray_smooth C B) (fun _ => hlow (le_trans ?_ hs))
      (fun n i hn hi => ?_) (fun n hn => ?_) hz' (by omega) hj
    · exact le_add_self.trans le_self_add
    · obtain rfl : n = i + 1 := by omega
      exact hl.rate i hi
    · obtain rfl : n = j + 1 := by omega
      exact le_add_self.trans le_add_self

/-- The five bounds for the entries of `d^q (𝐑,TA)`. -/
theorem second_factor {q w : ℕ} (hl : LowerEstimates P B K η j s) {z : X → ℝ}
    (hz : z ∈ capP P s (fun x => sourceArray C (P.leaf s x)) q) (hw : w = q + 2)
    (hj : w ≤ j + 1) : FactorBounds P η K (topSize P B j s) j s s w z := by
  have hz' : z ∈ entries 𝓘(ℝ,X) (capFrame P s) q (joined (fun x => curvatureField C (P.leaf s x))
      fun x => spaceRate C (P.leaf s x)) := by
    have he : (fun x => sourceArray C (P.leaf s x)) =
        joined (fun x => curvatureField C (P.leaf s x)) fun x => spaceRate C (P.leaf s x) := by
      funext x b
      rcases b with b | b <;> rfl
    exact he ▸ hz
  rw [entries_joined] at hz'
  rcases hz' with hz' | hz'
  · refine entry_factor (c := 1) (curvature_smooth C) (fun h => absurd h one_ne_zero)
      (fun n i hn hi => ?_) (fun n hn => ?_) hz' (by omega) hj
    · obtain rfl : n = i := by omega
      exact hl.curvature n hi
    · obtain rfl : n = j := by omega
      exact le_self_add.trans le_self_add
  · refine entry_factor (c := 1) (spaceRate_smooth C) (fun h => absurd h one_ne_zero)
      (fun n i hn hi => ?_) (fun n hn => ?_) hz' (by omega) hj
    · obtain rfl : n = i := by omega
      exact hl.spaceRate n hi
    · obtain rfl : n = j := by omega
      exact le_add_self.trans le_self_add

/-- Every member of `𝒬_j` has norm at most `C W_j`. -/
theorem quadratic_bound (h : CapSetting P B η Λ₀ CS CH) (hj : 1 ≤ j) (hK : Λ₀ ≤ K) (h₁ : 1 ≤ C₀)
    (hf : P.slab.geometricSize η j s < ⊤)
    (h₀ : P.slab.geometricSize η 0 s ≤ ENNReal.ofReal (C₀ * η)) (hl : LowerEstimates P B K η j s)
    {F : X → ℝ} (hF : F ∈ capQuadratic P B s j) : eLpNorm F 2 (P.slab.leaves.measure s) ≤
      ENNReal.ofReal (productConstant j K C₀ CS) * productSize P B η j s := by
  obtain ⟨l,hl₂,y,u,hu,hw,-,rfl⟩ := hF
  have hwl (k : Fin l) : (y k).weight + (l - 1) ≤ j + 2 :=
    hw ▸ weight_le (fun i => (y i).one_le_weight) k
  have hsm (k : Fin l) : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ (u k) := by
    have hk := hu k
    rw [Factor.family] at hk
    split_ifs at hk
    · exact (entry_norms (sourceArray_smooth C) hk).1
    · exact (entry_norms (connectionArray_smooth C B) hk).1
  refine two_caps h hj (h.one_le.trans hK) h₁ hf h₀ (topSize_lt_top h j s) hl₂
    (fun i => (y i).one_le_weight) hw hsm fun k => ?_
  have hk := hu k
  have hkl := hwl k
  rcases hy : y k with ⟨c,q⟩
  rw [hy] at hk hkl
  cases c with
  | false =>
    simp only [Factor.family,Bool.false_eq_true,if_false] at hk
    exact first_factor h hK hl hk (by simp [Factor.weight]) (by omega)
  | true =>
    simp only [Factor.family,if_true] at hk
    exact second_factor hl hk (by simp [Factor.weight]) (by omega)

/-- **Lemma** `st:fd177-1:product-bounds`. For `j ≥ 1` and `M, C₀, C_S ≥ 1` there is a constant `C`
depending only on these parameters. The first statement is the estimate with two caps `s` and `a`
for at least two smooth factors with positive weights of sum `j+2` and the bounds
`FactorBounds`. The second one is the bound `C W_j` of every member of `𝒬_j`. -/
theorem product_bounds (j : ℕ) (hj : 1 ≤ j) (K C₀ CS : ℝ) (hK : 1 ≤ K) (h₀ : 1 ≤ C₀)
    (hS : 1 ≤ CS) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
      [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ} {C : Setting I g t} {S Λ : ℝ}
      {P : FramedProduct C 0 S Λ} {B : Cartan.Potential I M} {η Λ₀ CH : ℝ},
      CapSetting P B η Λ₀ CS CH → Λ₀ ≤ K →
      (∀ s a : P.J, P.slab.geometricSize η j a < ⊤ →
        P.slab.geometricSize η 0 a ≤ ENNReal.ofReal (C₀ * η) →
        ∀ (l : ℕ) (w : Fin l → ℕ) (z : Fin l → X → ℝ) (Y : ℝ≥0∞), 2 ≤ l → (∀ i, 1 ≤ w i) →
          ∑ i, w i = j + 2 → Y < ⊤ → (∀ i, ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ (z i)) →
          (∀ i, FactorBounds P η K Y j s a (w i) (z i)) →
          eLpNorm (fun x => ∏ i, z i x) 2 (P.slab.leaves.measure s) ≤ ENNReal.ofReal c *
            (ENNReal.ofReal η * (P.slab.geometricSize η j a +
              (P.slab.geometricSize η (j - 1) a * Y) ^ (1/2:ℝ)))) ∧
      ∀ s : P.J, P.slab.geometricSize η j s < ⊤ →
        P.slab.geometricSize η 0 s ≤ ENNReal.ofReal (C₀ * η) → LowerEstimates P B K η j s →
        ∀ F ∈ capQuadratic P B s j, eLpNorm F 2 (P.slab.leaves.measure s) ≤
          ENNReal.ofReal c * productSize P B η j s :=
  ⟨productConstant j K C₀ CS,one_le_productConstant j hK h₀ hS,fun h hL =>
    ⟨fun _ _ hf hz _ _ _ _ hl hw hs hY hc hb => two_caps h hj hK h₀ hf hz hY hl hw hs hc hb,
      fun _ hf hz hl _ hF => quadratic_bound h hj hL h₀ hf hz hl hF⟩⟩

end Curvature.Recovery.CapProducts
