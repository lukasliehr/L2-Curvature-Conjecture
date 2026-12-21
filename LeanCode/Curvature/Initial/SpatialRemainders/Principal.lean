import Curvature.Initial.SpatialRemainders.Reduced

/-!
# A single principal product

Lemma 72.20, `st:fd096-2:spatial-remainders`. The two extreme
allocations supply the principal operator and the slope part of
the drift. The strictly mixed products obey the sharper linear
estimate from order four onwards.
-/

open Filter Set
open scoped ContDiff
noncomputable section

namespace Curvature.Initial.SpatialRemainders

def termCost (m : ℕ) (K L : ℝ) :=
  2^m * (budget m K L m * K * 2) + budget m K L (m+1) * K * 2

def totalCost (m : ℕ) (K L : ℝ) :=
  4 * termCost m K L + budget m K L (m+1) * 2

namespace Point
variable {m : ℕ} {K L : ℝ} (p : Point m K L)

include p in
theorem cost_nonneg : 0 ≤ totalCost m K L := by
  have := p.K_nonneg
  have := p.budget_nonneg m
  have := p.budget_nonneg (m+1)
  unfold totalCost termCost
  positivity

theorem principal {f : Coef} (hf : ContDiffOn ℝ ∞ f p.O)
    (h : Good (p.graph p.x) m L f) (i j : Fin 2)
    (l : Word) (hl : 0 < l.length) (hm : l.length ≤ m) :
    |J l (fun y => p.eval f y * p.second i j y) p.x -
        p.eval f p.x * J l (p.second i j) p.x - p.lead f l * p.second i j p.x| ≤
      termCost m K L * target m p.η p.H p.Z l.length := by
  let T := target m p.η p.H p.Z l.length
  let U := budget m K L m
  have hu : 0 ≤ U := p.budget_nonneg _
  have ht : 0 ≤ T := p.nonneg_target _
  have ha : 0 ≤ U * K * (2*T) :=
    mul_nonneg (mul_nonneg hu p.K_nonneg) (by positivity)
  have hc := both p.opened (p.eval_smooth hf) (p.second_smooth i j) p.inside ha l hl
    (fun a b he h₁ h₂ =>
      product_le hu p.K_nonneg (zero_le_one.trans (p.grow_le _))
        (p.lower_full (by omega : a.length < m) hf (h.drop (by omega)) a le_rfl)
        (p.second_estimate b i j (by omega))
        (by unfold T; rw [← he]; exact p.cross_target h₁ h₂ (by omega)))
  have hb : |J l (p.eval f) p.x - p.lead f l| * |p.second i j p.x| ≤
      budget m K L (m+1) * K * (2*T) :=
    product_le (p.budget_nonneg _) p.K_nonneg (p.nonneg_reduced p.size.2 _)
      (p.composite p.size.2 hf h h.pure l hl hm)
      (p.second_estimate [] i j (by simp; have := p.order; omega)) p.hessian_target
  rw [← abs_mul] at hb
  have hs := (abs_add_le ..).trans (add_le_add (hc.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm) ha)) hb)
  refine le_trans (le_of_eq ?_) (hs.trans_eq (by unfold U T termCost; ring))
  congr 1
  ring

theorem forcing {f : Coef} (hf : ContDiffOn ℝ ∞ f p.O)
    (h : Good (p.graph p.x) m L f) (hy : Pure (p.graph p.x) m (L*p.η) f)
    (l : Word) (hl : 0 < l.length) (hm : l.length ≤ m) :
    |J l (p.eval f) p.x - p.lead f l| ≤
      budget m K L (m+1) * 2 * target m p.η p.H p.Z l.length := by
  rw [mul_assoc]
  exact (p.composite le_rfl hf h hy l hl hm).trans
    (mul_le_mul_of_nonneg_left p.source_target (p.budget_nonneg _))

end Point
end Curvature.Initial.SpatialRemainders
