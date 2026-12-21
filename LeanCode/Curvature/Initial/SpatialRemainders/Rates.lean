import Curvature.Initial.SpatialRemainders.Growth

/-!
# Counting the possible top-order factors

Lemma 72.20, `st:fd096-2:spatial-remainders`. A slope consumes
one less differentiation than its order in r. A Hessian consumes
two fewer. Only the Hessian can leave an uncancelled order m+1.
-/

noncomputable section
namespace Curvature.Initial.SpatialRemainders

def reduced (m : ℕ) (H d : ℝ) (j : ℕ) :=
  if j < m then d else d + H + if m = 2 then H^2 else 0

def flag (m : ℕ) : ℝ := if m ≤ 3 then 1 else 0

def target (m : ℕ) (η H Z : ℝ) (j : ℕ) :=
  if j < m then η + H else (1 + flag m * H) * Z + η + H + flag m * H^3

namespace Point
set_option maxHeartbeats 850000
variable {m : ℕ} {K L d : ℝ} (p : Point m K L)

theorem nonneg_reduced (hd : p.η ≤ d) (j : ℕ) : 0 ≤ reduced m p.H d j := by
  have := p.size.1.le.trans hd
  have := p.H_nonneg
  unfold reduced
  split_ifs <;> positivity

theorem reduced_growth (d : ℝ) (j : ℕ) :
    growth m p.H d j ≤ reduced m p.H d (j+1) := by
  unfold growth reduced
  split_ifs <;> linarith [sq_nonneg p.H]

theorem allocation (hd : p.η ≤ d) {a b k : ℕ} (hj : a+b+1 ≤ m)
    (hk : k = 1 ∨ (k = 2 ∧ 0 < a)) :
    growth m p.H 1 a * rate m p.η p.H p.Z (b+k) ≤ reduced m p.H d (a+b+1) := by
  have hη := p.size.1.le
  have hH := p.H_nonneg
  have he := mul_le_of_le_one_right hH p.size.2
  have hm := p.order
  unfold growth rate reduced
  split_ifs <;> first | omega | linarith only [hη,hH,he,hd,sq_nonneg p.H]

theorem nonneg_target (j : ℕ) : 0 ≤ target m p.η p.H p.Z j := by
  have := p.size.1
  have := p.H_nonneg
  have := p.Z_nonneg
  unfold target flag
  split_ifs <;> positivity

private theorem quadratic (H : ℝ) (h : 0 ≤ H) : H^2 ≤ H + H^3 :=
  by nlinarith only [mul_nonneg h (sq_nonneg (H-1)),sq_nonneg H]

theorem source_target {j : ℕ} :
    reduced m p.H p.η j ≤ 2 * target m p.η p.H p.Z j := by
  have hη := p.size.1.le
  have hH := p.H_nonneg
  have hZ := p.Z_nonneg
  unfold reduced target flag
  split_ifs <;> first | omega | linarith only [hη,hH,hZ,mul_nonneg hH hZ,pow_nonneg hH 3,quadratic _ hH]

theorem hessian_target {j : ℕ} :
    reduced m p.H 1 j * rate m p.η p.H p.Z 2 ≤ 2 * target m p.η p.H p.Z j := by
  have hη := p.size.1.le
  have hH := p.H_nonneg
  have hZ := p.Z_nonneg
  have hm := p.order
  have he := mul_le_of_le_one_right hH p.size.2
  unfold reduced target flag rate
  split_ifs <;> first | omega | linarith only [hη,hH,hZ,he,mul_nonneg hH hZ,pow_nonneg hH 3,quadratic _ hH]

theorem cross_target {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hj : a+b ≤ m) :
    growth m p.H 1 a * rate m p.η p.H p.Z (b+2) ≤ 2 * target m p.η p.H p.Z (a+b) := by
  have hη := p.size.1.le
  have hH := p.H_nonneg
  have hZ := p.Z_nonneg
  have hm := p.order
  have he := mul_le_of_le_one_right hH p.size.2
  unfold growth target flag rate
  split_ifs <;> first | omega | linarith only [hη,hH,hZ,he,mul_nonneg hH hZ,pow_nonneg hH 3,quadratic _ hH]

end Point
end Curvature.Initial.SpatialRemainders
