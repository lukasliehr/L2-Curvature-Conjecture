import Curvature.Aggregation.CapPacking
import Curvature.Aggregation.Caps
import Curvature.Aggregation.CommonKernel

/-!
# Sums of the common kernel

Lemma `st:aggregation:schur-remainder`. For a finite set of directions with the separation
`c₀c_*Λ^{-1/2}`, `Λ = 2^j`, the entries `𝓡_j(r_{νν'})` with `r_{νν'} = √Λ|ν-ν'| ≥ 1` have row sums
at most `C_RK = 28C_L/(1-2^{-1/6})`, `C_L = (1+2/(c₀c_*))²`. The shell `2^h ≤ r < 2^{h+1}` contains
at most `4C_L4^h` directions, and on it the kernel is at most `4^{-h}(3z^h+2z^{H-h})` with `z =
2^{-1/6}` and `H = 1+⌊j/2⌋`. The bound of the quadratic form follows from `2xy ≤ x²+y²` and
symmetry.
-/

open Set
noncomputable section

namespace Curvature.Aggregation

open Angular (Space Sphere)

/-- `C_L = (1+2/(c₀c_*))²`. -/
def packingConstant (c₀ c : ℝ) : ℝ := (1 + 2 / (c₀ * c)) ^ 2

/-- `C_RK = 28C_L/(1-2^{-1/6})`. -/
def kernelConstant (c₀ c : ℝ) : ℝ := 28 * packingConstant c₀ c / (1 - (2:ℝ) ^ (-(1:ℝ)/6))

/-- `r_{νν'} = √Λ|ν-ν'|`. -/
def scaledDistance (j : ℕ) (ν ν' : Sphere) : ℝ :=
  ((2:ℝ)^j) ^ ((1:ℝ)/2) * ‖(ν : Space) - ν'‖

open Classical in
/-- The entries `D_{νν'}`. -/
def kernelEntry (j : ℕ) (ν ν' : Sphere) : ℝ :=
  if ν ≠ ν' ∧ 1 ≤ scaledDistance j ν ν' then commonKernel j (scaledDistance j ν ν') else 0

theorem scaledDistance_symm (j : ℕ) (ν ν' : Sphere) :
    scaledDistance j ν ν' = scaledDistance j ν' ν := by
  rw [scaledDistance,scaledDistance,norm_sub_rev]

theorem kernelEntry_symm (j : ℕ) (ν ν' : Sphere) : kernelEntry j ν ν' = kernelEntry j ν' ν := by
  rw [kernelEntry,kernelEntry,scaledDistance_symm]
  exact if_congr (and_congr ne_comm Iff.rfl) rfl rfl

theorem kernelEntry_nonneg (j : ℕ) (ν ν' : Sphere) : 0 ≤ kernelEntry j ν ν' := by
  rw [kernelEntry]
  split_ifs with h
  · exact (commonKernel_pos j h.2).le
  · exact le_rfl

/-! ### Powers of two -/

/-- The twelfth root `t = 2^{-1/12}`. -/
private def root : ℝ := (2:ℝ) ^ (-(1:ℝ)/12)

private theorem root_pos : 0 < root := Real.rpow_pos_of_pos two_pos _

private theorem root_le : root ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)

private theorem root_power : root ^ 12 = 1/2 := by
  rw [root,← Real.rpow_natCast,← Real.rpow_mul zero_le_two]
  norm_num [Real.rpow_neg_one]

private theorem root_square : root ^ 2 = (2:ℝ) ^ (-(1:ℝ)/6) := by
  rw [root,← Real.rpow_natCast,← Real.rpow_mul zero_le_two]
  norm_num

private theorem root_twelfth (j : ℕ) : ((2:ℝ)^j) ^ (-1/12 : ℝ) = root ^ j := by
  rw [root,← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul zero_le_two,
    ← Real.rpow_mul zero_le_two,mul_comm]

private theorem root_half (j : ℕ) : ((2:ℝ)^j) ^ (-1/2 : ℝ) = root ^ (6 * j) := by
  rw [root,← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul zero_le_two,
    ← Real.rpow_mul zero_le_two]
  congr 1
  push_cast
  ring

/-- The kernel on the shell `2^h ≤ r`, `h ≤ H`, `2H ≤ j+2`. -/
private theorem shell_bound {j h H : ℕ} {r : ℝ} (hr : (2:ℝ)^h ≤ r) (hh : h ≤ H)
    (hH : 2 * H ≤ j + 2) :
    commonKernel j r * 4 ^ h ≤ 3 * (root ^ 2) ^ h + 2 * (root ^ 2) ^ (H - h) := by
  have h₀ : (0:ℝ) < 2 ^ h := by positivity
  have hr₀ : 0 < r := h₀.trans_le hr
  have ht := root_pos
  have hp (n : ℕ) : r ^ (-(n:ℤ)) ≤ root ^ (12 * h * n) := by
    rw [zpow_neg,zpow_natCast]
    refine (inv_anti₀ (pow_pos h₀ n) (pow_le_pow_left₀ h₀.le hr n)).trans_eq ?_
    rw [pow_mul,pow_mul,root_power,one_div,inv_pow,inv_pow]
  have h4 : (4:ℝ) ^ h * root ^ (24 * h) = 1 := by
    rw [show 24 * h = 12 * (2 * h) by ring,pow_mul,root_power,pow_mul,← mul_pow]
    norm_num
  have hm {m n : ℕ} (hmn : m ≤ n) : root ^ n ≤ root ^ m := pow_le_pow_of_le_one ht.le root_le hmn
  have h2 : 1 ≤ 2 * root ^ 2 := by
    have := hm (show 2 ≤ 12 by norm_num)
    rw [root_power] at this
    linarith
  have e₁ : r ^ (-3:ℤ) * 4 ^ h ≤ (root ^ 2) ^ h := by
    calc r ^ (-3:ℤ) * 4 ^ h ≤ root ^ (12 * h * 3) * 4 ^ h :=
          mul_le_mul_of_nonneg_right (hp 3) (by positivity)
      _ = root ^ (12 * h) * (4 ^ h * root ^ (24 * h)) := by ring
      _ = root ^ (12 * h) := by rw [h4,mul_one]
      _ ≤ root ^ (2 * h) := hm (by omega)
      _ = _ := pow_mul _ _ _
  have e₂ : ((2:ℝ)^j) ^ (-1/12 : ℝ) * r ^ (-2:ℤ) * 4 ^ h ≤ 2 * (root ^ 2) ^ h := by
    rw [root_twelfth]
    calc root ^ j * r ^ (-2:ℤ) * 4 ^ h ≤ root ^ j * root ^ (12 * h * 2) * 4 ^ h :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hp 2) (by positivity))
            (by positivity)
      _ = root ^ j * (4 ^ h * root ^ (24 * h)) := by ring
      _ = root ^ j * 1 := by rw [h4]
      _ ≤ root ^ j * (2 * root ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * root ^ (j + 2) := by ring
      _ ≤ 2 * root ^ (2 * h) := mul_le_mul_of_nonneg_left (hm (by omega)) zero_le_two
      _ = _ := by rw [pow_mul]
  have e₃ : ((2:ℝ)^j) ^ (-1/2 : ℝ) * r ^ (-1:ℤ) * 4 ^ h ≤ 2 * (root ^ 2) ^ (H - h) := by
    rw [root_half]
    calc root ^ (6 * j) * r ^ (-1:ℤ) * 4 ^ h ≤ root ^ (6 * j) * root ^ (12 * h * 1) * 4 ^ h :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hp 1) (by positivity))
            (by positivity)
      _ = 2 * root ^ (6 * j + 12) * root ^ (12 * h) * 4 ^ h := by
          rw [pow_add root (6 * j) 12,root_power]
          ring
      _ ≤ 2 * root ^ (12 * H) * root ^ (12 * h) * 4 ^ h := by
          have := hm (show 12 * H ≤ 6 * j + 12 by omega)
          gcongr
      _ = 2 * root ^ (12 * (H - h)) * (4 ^ h * root ^ (24 * h)) := by
          rw [show 12 * H = 12 * (H - h) + 12 * h by omega,show 24 * h = 12 * h + 12 * h by ring,
            pow_add,pow_add]
          ring
      _ = 2 * root ^ (12 * (H - h)) := by rw [h4,mul_one]
      _ ≤ 2 * root ^ (2 * (H - h)) := mul_le_mul_of_nonneg_left (hm (by omega)) zero_le_two
      _ = _ := by rw [pow_mul]
  rw [commonKernel,add_mul,add_mul]
  linarith

/-! ### Row sums -/

section Rows

variable {c₀ c : ℝ} {j : ℕ} {Γ : Finset Sphere}

/-- The number of directions with `r_{νν'} ≤ R`, `R ≥ 1`. -/
private theorem shell_count (hc : 0 < c) (hc₁ : c ≤ 1/8) (hc₀ : 0 < c₀) (hc₀' : c₀ ≤ 1)
    (hΓ : ∀ ν ∈ Γ, ∀ ν' ∈ Γ, ν ≠ ν' → c₀ * c * ((2:ℝ)^j) ^ (-(1:ℝ)/2) ≤ ‖(ν : Space) - ν'‖)
    (ν : Sphere) {R : ℝ} (hR : 1 ≤ R) :
    ((Γ.filter fun ν' => scaledDistance j ν ν' ≤ R).card : ℝ) ≤ packingConstant c₀ c * R ^ 2 := by
  have hs : (0:ℝ) < ((2:ℝ)^j) ^ ((1:ℝ)/2) := Real.rpow_pos_of_pos (by positivity) _
  have hs₁ : (1:ℝ) ≤ ((2:ℝ)^j) ^ ((1:ℝ)/2) :=
    Real.one_le_rpow (one_le_pow₀ one_le_two) (by norm_num)
  have hi : ((2:ℝ)^j) ^ (-(1:ℝ)/2) = (((2:ℝ)^j) ^ ((1:ℝ)/2))⁻¹ := by
    rw [neg_div,Real.rpow_neg (by positivity)]
  have hi₁ : (((2:ℝ)^j) ^ ((1:ℝ)/2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs₁
  have hp : 0 < c₀ * c := mul_pos hc₀ hc
  have ha : c₀ * c * (((2:ℝ)^j) ^ ((1:ℝ)/2))⁻¹ ≤ 1 := by
    have h₁ : c₀ * c ≤ 1 := by nlinarith
    exact mul_le_one₀ h₁ (inv_pos.mpr hs).le hi₁
  rw [hi] at hΓ
  have h := ((cap_packing.2 _ (mul_pos hp (inv_pos.mpr hs)) ha Γ hΓ).2 ν
    (R * (((2:ℝ)^j) ^ ((1:ℝ)/2))⁻¹) (by positivity))
  have he : (Γ.filter fun ν' => scaledDistance j ν ν' ≤ R) =
      Γ.filter fun ν' : Sphere => ‖(ν' : Space) - ν‖ ≤ R * (((2:ℝ)^j) ^ ((1:ℝ)/2))⁻¹ := by
    refine Finset.filter_congr fun ν' _ => ?_
    rw [← div_eq_mul_inv,le_div_iff₀ hs,scaledDistance,norm_sub_rev,mul_comm]
  rw [he]
  refine h.trans ?_
  have h4 : 2 * (R * (((2:ℝ)^j) ^ ((1:ℝ)/2))⁻¹) / (c₀ * c * (((2:ℝ)^j) ^ ((1:ℝ)/2))⁻¹) =
      2 / (c₀ * c) * R := by
    field_simp
  have h7 : 0 ≤ 2 / (c₀ * c) := by positivity
  rw [h4,packingConstant,← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  nlinarith

/-- **Lemma** `st:aggregation:schur-remainder`, part (a), for every direction `ν`. -/
theorem kernel_row (hc : 0 < c) (hc₁ : c ≤ 1/8) (hc₀ : 0 < c₀) (hc₀' : c₀ ≤ 1)
    (hΓ : ∀ ν ∈ Γ, ∀ ν' ∈ Γ, ν ≠ ν' → c₀ * c * ((2:ℝ)^j) ^ (-(1:ℝ)/2) ≤ ‖(ν : Space) - ν'‖)
    (ν : Sphere) : ∑ ν' ∈ Γ, kernelEntry j ν ν' ≤ kernelConstant c₀ c := by
  classical
  set z : ℝ := root ^ 2
  have hz₀ : 0 < z := pow_pos root_pos 2
  have hz₁ : z < 1 := by
    have h : z ^ 6 = 1/2 := by rw [← pow_mul,root_power]
    by_contra h₁
    have := one_le_pow₀ (not_lt.mp h₁) (n := 6)
    linarith
  set H : ℕ := 1 + j/2 with hH
  have hC : 0 ≤ packingConstant c₀ c := sq_nonneg _
  let g : Sphere → ℕ := fun ν' => Nat.log 2 ⌊scaledDistance j ν ν'⌋₊
  let F : Finset Sphere := Γ.filter fun ν' => ν ≠ ν' ∧ 1 ≤ scaledDistance j ν ν'
  have hF : ∑ ν' ∈ Γ, kernelEntry j ν ν' = ∑ ν' ∈ F, commonKernel j (scaledDistance j ν ν') := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun ν' _ => rfl
  have hg (ν' : Sphere) (h : ν' ∈ F) : (2:ℝ) ^ g ν' ≤ scaledDistance j ν ν' ∧
      scaledDistance j ν ν' ≤ 2 ^ (g ν' + 1) ∧ g ν' ≤ H := by
    have h₁ := (Finset.mem_filter.mp h).2.2
    have h₀ : 0 ≤ scaledDistance j ν ν' := zero_le_one.trans h₁
    have hf : ⌊scaledDistance j ν ν'⌋₊ ≠ 0 := (Nat.floor_pos.mpr h₁).ne'
    have h₂ : (2:ℝ) ^ g ν' ≤ scaledDistance j ν ν' := by
      refine le_trans ?_ (Nat.floor_le h₀)
      exact_mod_cast Nat.pow_log_le_self 2 hf
    refine ⟨h₂,?_,?_⟩
    · refine (Nat.lt_floor_add_one _).le.trans ?_
      exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two ⌊scaledDistance j ν ν'⌋₊
    · have h₃ : ‖(ν : Space) - ν'‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans_eq ?_
        rw [norm_eq_of_mem_sphere ν,norm_eq_of_mem_sphere ν']
        norm_num
      have h₄ : ((2:ℝ) ^ g ν') ^ 2 ≤ 2 ^ (j + 2) := by
        have hs : (((2:ℝ)^j) ^ ((1:ℝ)/2)) ^ 2 = 2 ^ j := by
          rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
          norm_num
        calc ((2:ℝ) ^ g ν') ^ 2 ≤ scaledDistance j ν ν' ^ 2 :=
              pow_le_pow_left₀ (by positivity) h₂ 2
          _ = 2 ^ j * ‖(ν : Space) - ν'‖ ^ 2 := by rw [scaledDistance,mul_pow,hs]
          _ ≤ 2 ^ j * 2 ^ 2 := by gcongr
          _ = 2 ^ (j + 2) := (pow_add _ _ _).symm
      rw [← pow_mul] at h₄
      have h₅ := (pow_le_pow_iff_right₀ (one_lt_two (α := ℝ))).mp h₄
      omega
  have hmaps : ∀ ν' ∈ F, g ν' ∈ Finset.range (H + 1) := fun ν' h =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hg ν' h).2.2)
  have hshell (h : ℕ) (hh : h ∈ Finset.range (H + 1)) :
      ∑ ν' ∈ F with g ν' = h, commonKernel j (scaledDistance j ν ν') ≤
        4 * packingConstant c₀ c * (3 * z ^ h + 2 * z ^ (H - h)) := by
    have hh' : h ≤ H := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
    set b : ℝ := 3 * z ^ h + 2 * z ^ (H - h)
    have hb : 0 ≤ b := by positivity
    have h₁ : ∀ ν' ∈ F.filter fun ν' => g ν' = h,
        commonKernel j (scaledDistance j ν ν') ≤ b * (4 ^ h)⁻¹ := by
      intro ν' h'
      obtain ⟨h₂,h₃⟩ := Finset.mem_filter.mp h'
      have h₄ := (hg ν' h₂).1
      rw [h₃] at h₄
      rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
      exact shell_bound h₄ hh' (by omega)
    have h₂ : ((F.filter fun ν' => g ν' = h).card : ℝ) ≤
        packingConstant c₀ c * ((2:ℝ) ^ (h + 1)) ^ 2 := by
      refine le_trans ?_ (shell_count hc hc₁ hc₀ hc₀' hΓ ν (one_le_pow₀ one_le_two))
      refine Nat.cast_le.mpr (Finset.card_le_card fun ν' h' => ?_)
      obtain ⟨h₃,h₄⟩ := Finset.mem_filter.mp h'
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h₃).1,?_⟩
      have := (hg ν' h₃).2.1
      rwa [h₄] at this
    have h₃ : ((2:ℝ) ^ (h + 1)) ^ 2 = 4 * 4 ^ h := by
      rw [← pow_mul,show (h + 1) * 2 = 2 + 2 * h by ring,pow_add,pow_mul]
      norm_num
    calc ∑ ν' ∈ F with g ν' = h, commonKernel j (scaledDistance j ν ν')
        ≤ (F.filter fun ν' => g ν' = h).card • (b * ((4:ℝ) ^ h)⁻¹) :=
          Finset.sum_le_card_nsmul _ _ _ h₁
      _ = ((F.filter fun ν' => g ν' = h).card : ℝ) * (b * ((4:ℝ) ^ h)⁻¹) := nsmul_eq_mul _ _
      _ ≤ packingConstant c₀ c * (4 * 4 ^ h) * (b * ((4:ℝ) ^ h)⁻¹) := by
          rw [← h₃]
          exact mul_le_mul_of_nonneg_right h₂ (by positivity)
      _ = 4 * packingConstant c₀ c * b := by field_simp
  have hgeo : ∑ h ∈ Finset.range (H + 1), z ^ h ≤ (1 - z)⁻¹ := by
    rw [geom_sum_eq hz₁.ne,← neg_div_neg_eq,neg_sub,neg_sub,div_eq_mul_inv]
    refine mul_le_of_le_one_left (inv_nonneg.mpr (by linarith)) ?_
    linarith [pow_pos hz₀ (H + 1)]
  have hrev : ∑ h ∈ Finset.range (H + 1), z ^ (H - h) = ∑ h ∈ Finset.range (H + 1), z ^ h := by
    have := Finset.sum_range_reflect (fun h => z ^ h) (H + 1)
    simpa only [Nat.add_sub_cancel] using this
  rw [hF,← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ h ∈ Finset.range (H + 1), ∑ ν' ∈ F with g ν' = h, commonKernel j (scaledDistance j ν ν')
      ≤ ∑ h ∈ Finset.range (H + 1),
          4 * packingConstant c₀ c * (3 * z ^ h + 2 * z ^ (H - h)) := Finset.sum_le_sum hshell
    _ = 20 * packingConstant c₀ c * ∑ h ∈ Finset.range (H + 1), z ^ h := by
        rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hrev]
        ring
    _ ≤ 28 * packingConstant c₀ c * (1 - z)⁻¹ := by
        refine mul_le_mul (by linarith) hgeo (Finset.sum_nonneg fun h _ => by positivity)
          (by positivity)
    _ = kernelConstant c₀ c := by rw [kernelConstant,← root_square,div_eq_mul_inv]

/-- **Lemma** `st:aggregation:schur-remainder`. For `0 < c_* ≤ 1/8`, `0 < c₀ ≤ 1` and every `j` the
row sums and the quadratic form of the common kernel are bounded with the constant `C_RK`. -/
theorem schur_remainder (hc : 0 < c) (hc₁ : c ≤ 1/8) (hc₀ : 0 < c₀) (hc₀' : c₀ ≤ 1)
    (hΓ : ∀ ν ∈ Γ, ∀ ν' ∈ Γ, ν ≠ ν' → c₀ * c * ((2:ℝ)^j) ^ (-(1:ℝ)/2) ≤ ‖(ν : Space) - ν'‖) :
    (∀ ν ∈ Γ, ∑ ν' ∈ Γ, kernelEntry j ν ν' ≤ kernelConstant c₀ c) ∧
    ∀ Q : Finset (Sphere × Sphere), (∀ o ∈ Q, o.1 ∈ Γ ∧ o.2 ∈ Γ) → (∀ o ∈ Q, o.swap ∈ Q) →
      (∀ o ∈ Q, o.1 ≠ o.2 ∧ 1 ≤ scaledDistance j o.1 o.2) →
      ∀ γ : Sphere → ℝ, (∀ ν ∈ Γ, 0 ≤ γ ν) →
        ∑ o ∈ Q, kernelEntry j o.1 o.2 * γ o.1 * γ o.2 ≤
          kernelConstant c₀ c * ∑ ν ∈ Γ, γ ν ^ 2 := by
  classical
  refine ⟨fun ν _ => kernel_row hc hc₁ hc₀ hc₀' hΓ ν,fun Q hQ hsymm _ γ _ => ?_⟩
  have hswap : ∑ o ∈ Q, kernelEntry j o.1 o.2 * γ o.2 ^ 2 =
      ∑ o ∈ Q, kernelEntry j o.1 o.2 * γ o.1 ^ 2 := by
    refine Finset.sum_nbij' Prod.swap Prod.swap (fun o h => hsymm o h) (fun o h => hsymm o h)
      (fun _ _ => rfl) (fun _ _ => rfl) fun o _ => ?_
    rw [Prod.fst_swap,Prod.snd_swap,kernelEntry_symm]
  have h₁ : ∑ o ∈ Q, kernelEntry j o.1 o.2 * γ o.1 * γ o.2 ≤
      ∑ o ∈ Q, kernelEntry j o.1 o.2 * γ o.1 ^ 2 := by
    have h₂ : ∑ o ∈ Q, 2 * (kernelEntry j o.1 o.2 * γ o.1 * γ o.2) ≤
        ∑ o ∈ Q, (kernelEntry j o.1 o.2 * γ o.1 ^ 2 + kernelEntry j o.1 o.2 * γ o.2 ^ 2) :=
      Finset.sum_le_sum fun o _ => by
        nlinarith [mul_nonneg (kernelEntry_nonneg j o.1 o.2) (sq_nonneg (γ o.1 - γ o.2))]
    rw [← Finset.mul_sum,Finset.sum_add_distrib,hswap] at h₂
    linarith
  refine h₁.trans ?_
  calc ∑ o ∈ Q, kernelEntry j o.1 o.2 * γ o.1 ^ 2
      ≤ ∑ o ∈ Γ ×ˢ Γ, kernelEntry j o.1 o.2 * γ o.1 ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun o h => Finset.mem_product.mpr (hQ o h))
          fun o _ _ => mul_nonneg (kernelEntry_nonneg j o.1 o.2) (sq_nonneg _)
    _ = ∑ ν ∈ Γ, (∑ ν' ∈ Γ, kernelEntry j ν ν') * γ ν ^ 2 := by
        rw [Finset.sum_product]
        exact Finset.sum_congr rfl fun ν _ => by rw [Finset.sum_mul]
    _ ≤ ∑ ν ∈ Γ, kernelConstant c₀ c * γ ν ^ 2 := Finset.sum_le_sum fun ν _ =>
        mul_le_mul_of_nonneg_right (kernel_row hc hc₁ hc₀ hc₀' hΓ ν) (sq_nonneg _)
    _ = _ := (Finset.mul_sum _ _ _).symm

end Rows

end Curvature.Aggregation
