import Curvature.Recovery.CapProducts.TwoCaps
import Curvature.Recovery.CapWords.Finite

/-!
# Transfer of the intrinsic sizes between two caps

For Proposition `st:a25-cap-data:restart`. At order zero the products have weight two. They are
single entries of `𝐑` or `dA`, or products of two entries of `A`, and the low bounds (a) of the cap
setting give `D_0(s) ≤ C₀ η`. At order `i ≥ 1` the norms of `d^r 𝐑` and `d^(r+1) A` for `r ≤ i` on
the cap `s` are assumed to be bounded by the sizes `D_r(a)` of a second cap `a`. A single factor is
one of these entries, and a longer product is bounded by the estimate with two caps with
`Y = M D_i(a)`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery.CapWords

open CapProducts
open Connection (Setting)
open Harmonic (X)

/-! ### The constants -/

/-- The constant `C₀` in `D_0(s) ≤ C₀ η`. It depends only on `L`. -/
def baseConstant (L : ℝ) : ℝ := 1 + termConstant 0 * L ^ 2

theorem one_le_baseConstant (L : ℝ) : 1 ≤ baseConstant L :=
  le_add_of_nonneg_right (mul_nonneg (termConstant_nonneg 0) (sq_nonneg L))

/-- The constant for the products of weight `i+2` when the ordered norms cost `K`. -/
def orderConstant (i : ℕ) (L CS K : ℝ) : ℝ :=
  K + productConstant i K (baseConstant L) CS * (1 + K)

theorem one_le_orderConstant (i : ℕ) {L CS K : ℝ} (hS : 1 ≤ CS) (hK : 1 ≤ K) :
    1 ≤ orderConstant i L CS K :=
  hK.trans (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans
    (one_le_productConstant i hK (one_le_baseConstant L) hS)) (by linarith)))

/-- The constant for `D_j(s) ≤ C D_j(a)` when the ordered norms cost `K`. -/
def transferConstant (j : ℕ) (L CS K : ℝ) : ℝ :=
  baseConstant L + ∑ i ∈ Finset.range j, termConstant (i + 1) * orderConstant (i + 1) L CS K

theorem one_le_transferConstant (j : ℕ) {L CS K : ℝ} (hS : 1 ≤ CS) (hK : 1 ≤ K) :
    1 ≤ transferConstant j L CS K :=
  (one_le_baseConstant L).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (termConstant_nonneg _) (zero_le_one.trans (one_le_orderConstant _ hS hK))))

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {S Λ : ℝ} {P : FramedProduct C 0 S Λ} {B : Cartan.Potential I M}
  {η L CS CH K : ℝ} {i j : ℕ} {s a : P.J} {F : X → ℝ} {R : ℝ≥0∞}

/-- The products with entries of `d^p A` and `d^p 𝐑` on a cap. -/
abbrev capProducts (P : FramedProduct C 0 S Λ) (s : P.J) (l r w : ℕ) : Set (X → ℝ) :=
  CapProducts.products 𝓘(ℝ,X) (capFrame P s) (fun x => spaceArray C (P.leaf s x))
    (fun x => curvatureField C (P.leaf s x)) l r w

/-- A single factor of weight `i+2` is an entry of `d^i 𝐑` or of `d^(i+1) A`. -/
theorem single_norm (hR : P.slab.leaves.slice 2 (jet C i (curvatureField C)) s ≤ R)
    (hA : P.slab.leaves.slice 2 (jet C (i + 1) (spaceArray C)) s ≤ R)
    (hF : F ∈ capProducts P s 1 1 (i + 2)) : eLpNorm F 2 (P.slab.leaves.measure s) ≤ R := by
  obtain ⟨y,u,hu,hw,-,rfl⟩ := hF
  have hu := hu 0
  simp only [Fin.prod_univ_one]
  rw [Fin.sum_univ_one,Factor.weight] at hw
  rw [Factor.family] at hu
  split_ifs at hu with hs
  · rw [hs,Bool.toNat_true] at hw
    rw [show (y 0).order = i by omega] at hu
    exact ((entry_norms (curvature_smooth C) hu).2.1 2).trans hR
  · rw [Bool.eq_false_of_not_eq_true hs,Bool.toNat_false] at hw
    rw [show (y 0).order = i + 1 by omega] at hu
    exact ((entry_norms (spaceArray_smooth C) hu).2.1 2).trans hA

/-! ### Order zero -/

/-- The low norms of the entries of weight at most two. -/
theorem low_entries (h : CapSetting P B η L CS CH) (s : P.J) :
    P.slab.leaves.slice 2 (jet C 0 (spaceArray C)) s ≤ ENNReal.ofReal (L * η) ∧
    P.slab.leaves.slice 6 (jet C 0 (spaceArray C)) s ≤ ENNReal.ofReal (L * η) ∧
    P.slab.leaves.slice 2 (jet C 0 (curvatureField C)) s ≤ ENNReal.ofReal (L * η) ∧
    P.slab.leaves.slice 2 (jet C (0 + 1) (spaceArray C)) s ≤ ENNReal.ofReal (L * η) := by
  have hl := h.low s
  have hm : P.slab.leaves.meet (upper C.spatialA) [2,6] s ≤ ENNReal.ofReal (L * η) :=
    ((((le_self_add.trans le_self_add).trans le_self_add).trans le_self_add).trans
      le_self_add).trans hl
  have hz (p : ℝ≥0∞) : P.slab.leaves.slice p (jet C 0 (spaceArray C)) s =
      P.slab.leaves.slice p (spaceArray C) s :=
    congrArg (fun u => eLpNorm u p (P.slab.leaves.measure s))
      (funext fun x => jet_zero C (P.leaf s x))
  have hn : P.slab.orderedSize B 0 s ≤ ENNReal.ofReal (L * η) := le_add_self.trans hl
  rw [FramedSlab.orderedSize,Finset.sum_range_one] at hn
  refine ⟨(hz 2).trans_le ((P.slab.leaves.slice_le_meet (by simp) s).trans hm),
    (hz 6).trans_le ((P.slab.leaves.slice_le_meet (by simp) s).trans hm),?_,?_⟩
  · exact ((le_self_add.trans le_self_add).trans (le_self_add.trans le_self_add)).trans hn
  · exact ((le_add_self.trans le_self_add).trans (le_self_add.trans le_self_add)).trans hn

/-- A product of two entries of `A` by Hölder with the exponents six and three. -/
theorem low_pair (h : CapSetting P B η L CS CH) {u v : X → ℝ}
    (hu : u ∈ entries 𝓘(ℝ,X) (capFrame P s) 0 fun x => spaceArray C (P.leaf s x))
    (hv : v ∈ entries 𝓘(ℝ,X) (capFrame P s) 0 fun x => spaceArray C (P.leaf s x)) :
    eLpNorm (fun x => u x * v x) 2 (P.slab.leaves.measure s) ≤
      ENNReal.ofReal (L * η) * ENNReal.ofReal (L * η) := by
  obtain ⟨h₂,h₆,-,-⟩ := low_entries h s
  obtain ⟨hus,hu₀,-,-⟩ := entry_norms (spaceArray_smooth C) hu
  obtain ⟨hvs,hv₀,-,-⟩ := entry_norms (spaceArray_smooth C) hv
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
      · exact hus.continuous.aestronglyMeasurable
      · exact hvs.continuous.aestronglyMeasurable)
  simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hH
  refine hH.trans (mul_le_mul' ((hu₀ 6).trans h₆) ?_)
  refine (norm_three _ hvs.continuous.measurable).trans ((mul_le_mul'
    (ENNReal.rpow_le_rpow ((hv₀ 2).trans h₂) (by norm_num))
    (ENNReal.rpow_le_rpow ((hv₀ 6).trans h₆) (by norm_num))).trans_eq ?_)
  rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
  norm_num

/-- The products of weight two are bounded by `L² η`. -/
theorem base_products (h : CapSetting P B η L CS CH) (s : P.J) :
    ∀ F ∈ capTerms P s 0, eLpNorm F 2 (P.slab.leaves.measure s) ≤ ENNReal.ofReal (L ^ 2 * η) := by
  rintro F ⟨l,hl,hF⟩
  have hL := h.one_le
  have hη := h.positive.le
  obtain ⟨-,-,hR,hA⟩ := low_entries h s
  have hl' : l ≤ 0 + 2 := products_length hF
  rcases (show l = 1 ∨ l = 2 by omega) with rfl | rfl
  · refine (single_norm hR hA hF).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hL]) hη
  · obtain ⟨y,u,hu,hw,-,rfl⟩ := hF
    rw [Fin.sum_univ_two] at hw
    have hy (b : Fin 2) : u b ∈
        entries 𝓘(ℝ,X) (capFrame P s) 0 fun x => spaceArray C (P.leaf s x) := by
      have h₀ := (y 0).one_le_weight
      have h₁ := (y 1).one_le_weight
      have hb : (y b).weight = 1 := by
        fin_cases b
        · change (y 0).weight = 1
          omega
        · change (y 1).weight = 1
          omega
      rw [Factor.weight] at hb
      have hu := hu b
      rw [Factor.family] at hu
      split_ifs at hu with hs
      · rw [hs,Bool.toNat_true] at hb
        omega
      · rwa [show (y b).order = 0 by omega] at hu
    simp only [Fin.prod_univ_two]
    refine (low_pair h (hy 0) (hy 1)).trans ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (zero_le_one.trans hL) hη)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc L * η * (L * η) = L ^ 2 * η * η := by ring
      _ ≤ L ^ 2 * η := mul_le_of_le_one_right (mul_nonneg (sq_nonneg L) hη) h.small

/-- The bound `D_0(s) ≤ C₀ η` on every cap. -/
theorem base_size (h : CapSetting P B η L CS CH) (s : P.J) :
    P.slab.geometricSize η 0 s ≤ ENNReal.ofReal (baseConstant L * η) := by
  have hη := h.positive.le
  have hT := termConstant_nonneg 0
  rw [FramedSlab.geometricSize,IsRiemannian.intrinsicSize,Finset.sum_range_one]
  refine (add_le_add le_rfl (intrinsicTerm_le (base_products h s))).trans_eq ?_
  rw [← ENNReal.ofReal_mul hT,← ENNReal.ofReal_add hη (by positivity),baseConstant]
  ring_nf

/-! ### Positive orders -/

/-- The five bounds for the entries of `d^q U` on the cap `s` by the sizes of the cap `a`. The
weight of the entries of `d^n U` is `n+1+c`. -/
theorem transfer_factor {κ : Type*} [Fintype κ] {U : M → κ → ℝ} {q w c : ℕ} {z : X → ℝ}
    (hU : SmoothArray I U)
    (h₆ : c = 0 → P.slab.leaves.slice 6 (jet C 0 U) s ≤ ENNReal.ofReal (K * η))
    (h₂ : ∀ n r, n + c = r + 1 → r ≤ j → P.slab.leaves.slice 2 (jet C n U) s ≤
      ENNReal.ofReal K * P.slab.geometricSize η r a)
    (hz : z ∈ entries 𝓘(ℝ,X) (capFrame P s) q fun x => U (P.leaf s x))
    (hw : w = q + 1 + c) (hj : w ≤ j + 1) :
    FactorBounds P η K (ENNReal.ofReal K * P.slab.geometricSize η j a) j s a w z := by
  obtain ⟨-,h₀,h₁,h₃⟩ := entry_norms hU hz
  refine ⟨fun h => ?_,fun h => (h₀ 2).trans (h₂ q (w - 2) (by omega) (by omega)),
    fun h => (h₁ 2).trans (h₂ (q + 1) (w - 1) (by omega) (by omega)),
    fun h => (h₁ 2).trans (h₂ (q + 1) j (by omega) le_rfl),
    fun h => (h₃ 2).trans (h₂ (q + 2) w (by omega) h.le)⟩
  obtain rfl : q = 0 := by omega
  exact (h₀ 6).trans (h₆ (by omega))

/-- The root term in the estimate with two caps for `Y = K D_i(a)`. -/
theorem root_le {D D' : ℝ≥0∞} (hD : D' ≤ D) (hK : 1 ≤ K) :
    (D' * (ENNReal.ofReal K * D)) ^ (1/2:ℝ) ≤ ENNReal.ofReal K * D := by
  have hD' : D' ≤ ENNReal.ofReal K * D :=
    hD.trans (le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr hK))
  refine (ENNReal.rpow_le_rpow (mul_le_mul_left hD' _) (by norm_num)).trans_eq ?_
  rw [← pow_two,← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  norm_num

/-- The products of weight `i+2` on the cap `s` by the size `D_i(a)` of the cap `a`. -/
theorem order_products (h : CapSetting P B η L CS CH) (hi : 1 ≤ i) (hK : L ≤ K)
    (hN : ∀ r ≤ i, P.slab.leaves.slice 2 (jet C r (curvatureField C)) s ≤
        ENNReal.ofReal K * P.slab.geometricSize η r a ∧
      P.slab.leaves.slice 2 (jet C (r + 1) (spaceArray C)) s ≤
        ENNReal.ofReal K * P.slab.geometricSize η r a) :
    ∀ F ∈ capTerms P s i, eLpNorm F 2 (P.slab.leaves.measure s) ≤
      ENNReal.ofReal (orderConstant i L CS K) * P.slab.geometricSize η i a := by
  rintro F ⟨l,hl,hF⟩
  have hK₁ : 1 ≤ K := h.one_le.trans hK
  have hK₀ : 0 ≤ K := zero_le_one.trans hK₁
  have hb := one_le_baseConstant L
  have hc : 0 ≤ productConstant i K (baseConstant L) CS :=
    zero_le_one.trans (one_le_productConstant i hK₁ hb h.one_le_S)
  rcases (show l = 1 ∨ 2 ≤ l by omega) with rfl | hl₂
  · refine (single_norm (hN i le_rfl).1 (hN i le_rfl).2 hF).trans ?_
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_right (mul_nonneg hc (by linarith)))) _
  obtain ⟨y,u,hu,hw,-,rfl⟩ := hF
  have hf := geometricSize_lt_top h a i
  have hwl (b : Fin l) : (y b).weight ≤ i + 1 := by
    have h₁ := weight_le (fun b => (y b).one_le_weight) b
    omega
  have hfam (b : Fin l) : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ (u b) ∧
      FactorBounds P η K (ENNReal.ofReal K * P.slab.geometricSize η i a) i s a (y b).weight
        (u b) := by
    have hub := hu b
    rw [Factor.family] at hub
    split_ifs at hub with hs
    · refine ⟨(entry_norms (curvature_smooth C) hub).1,transfer_factor (c := 1)
        (curvature_smooth C) (fun h => absurd h one_ne_zero) (fun n r hn hr => ?_) hub ?_ (hwl b)⟩
      · obtain rfl : n = r := by omega
        exact (hN n hr).1
      · rw [Factor.weight,hs,Bool.toNat_true]
    · refine ⟨(entry_norms (spaceArray_smooth C) hub).1,transfer_factor (c := 0)
        (spaceArray_smooth C) (fun _ => ?_) (fun n r hn hr => ?_) hub ?_ (hwl b)⟩
      · exact (low_entries h s).2.1.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right hK h.positive.le))
      · obtain rfl : n = r + 1 := by omega
        exact (hN r hr).2
      · rw [Factor.weight,Bool.eq_false_of_not_eq_true hs,Bool.toNat_false]
  refine (two_caps h hi hK₁ hb hf (base_size h a) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf) hl₂
    (fun b => (y b).one_le_weight) hw (fun b => (hfam b).1) fun b => (hfam b).2).trans ?_
  have hη : ENNReal.ofReal η ≤ 1 := ENNReal.ofReal_le_one.mpr h.small
  calc _ ≤ ENNReal.ofReal (productConstant i K (baseConstant L) CS) *
        (1 * (P.slab.geometricSize η i a + ENNReal.ofReal K * P.slab.geometricSize η i a)) :=
        mul_le_mul_right (mul_le_mul' hη (add_le_add le_rfl
          (root_le (geometricSize_mono η a (Nat.sub_le i 1)) hK₁))) _
    _ = ENNReal.ofReal (productConstant i K (baseConstant L) CS * (1 + K)) *
        P.slab.geometricSize η i a := by
        rw [ENNReal.ofReal_mul hc,ENNReal.ofReal_add zero_le_one hK₀,ENNReal.ofReal_one]
        ring
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hK₀)) _

/-- The transfer `D_j(s) ≤ C D_j(a)` when the ordered norms on the cap `s` cost `K`. -/
theorem size_transfer (h : CapSetting P B η L CS CH) (j : ℕ) (hK : L ≤ K)
    (hN : ∀ r ≤ j, P.slab.leaves.slice 2 (jet C r (curvatureField C)) s ≤
        ENNReal.ofReal K * P.slab.geometricSize η r a ∧
      P.slab.leaves.slice 2 (jet C (r + 1) (spaceArray C)) s ≤
        ENNReal.ofReal K * P.slab.geometricSize η r a) :
    P.slab.geometricSize η j s ≤
      ENNReal.ofReal (transferConstant j L CS K) * P.slab.geometricSize η j a := by
  have hb₀ : 0 ≤ baseConstant L := zero_le_one.trans (one_le_baseConstant L)
  have ho (i : ℕ) : 0 ≤ termConstant (i + 1) * orderConstant (i + 1) L CS K :=
    mul_nonneg (termConstant_nonneg _) (zero_le_one.trans
      (one_le_orderConstant _ h.one_le_S (h.one_le.trans hK)))
  have h₀ := base_size h s
  rw [FramedSlab.geometricSize,IsRiemannian.intrinsicSize,Finset.sum_range_one] at h₀
  calc P.slab.geometricSize η j s = (ENNReal.ofReal η +
        (C.spatial (P.slab.level s)).intrinsicTerm (P.slab.leafForm_regular s) 0) +
          ∑ i ∈ Finset.range j,
            (C.spatial (P.slab.level s)).intrinsicTerm (P.slab.leafForm_regular s) (i + 1) := by
        rw [FramedSlab.geometricSize,IsRiemannian.intrinsicSize,Finset.sum_range_succ']
        ring
    _ ≤ ENNReal.ofReal (baseConstant L) * P.slab.geometricSize η j a + ∑ i ∈ Finset.range j,
        ENNReal.ofReal (termConstant (i + 1) * orderConstant (i + 1) L CS K) *
          P.slab.geometricSize η j a := by
        refine add_le_add (h₀.trans ?_) (Finset.sum_le_sum fun i hi => ?_)
        · rw [ENNReal.ofReal_mul hb₀]
          exact mul_le_mul_right (eta_le_geometricSize η j a) _
        · have hi := Finset.mem_range.mp hi
          refine (intrinsicTerm_le (order_products h (Nat.succ_pos i) hK
            fun r hr => hN r (by omega))).trans ?_
          rw [ENNReal.ofReal_mul (termConstant_nonneg _),mul_assoc]
          exact mul_le_mul_right (mul_le_mul_right (geometricSize_mono η a (by omega)) _) _
    _ = _ := by
        rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun i _ => ho i),← add_mul,
          ← ENNReal.ofReal_add hb₀ (Finset.sum_nonneg fun i _ => ho i),transferConstant]

end Curvature.Recovery.CapWords
