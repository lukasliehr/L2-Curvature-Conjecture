import Curvature.Strichartz.Potential.Near
import Curvature.Strichartz.Potential.Far

/-!
# Balancing the near and far estimates

Step 3 of `st:strichartz-abs-a:hedberg`. Work pointwise, including
the case of an infinite maximal value. A single vanishing maximal
value forces the original input to vanish almost everywhere.
-/

open Filter MeasureTheory Metric Set Module
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Strichartz

variable {α p : ℝ}

theorem balance {n a m : ℝ} (hn : 0 < n) (hp : 0 < p) (ha : 0 < a) (hm : 0 < m)
    (α : ℝ) :
    let R := (a/m) ^ (p/n)
    let θ := α*p/n
    R ^ α * m = a ^ θ * m ^ (1-θ) ∧ R ^ (α-n/p) * a = a ^ θ * m ^ (1-θ) := by
  intro R θ
  have hR : 0 < R := by unfold R; positivity
  have h₁ : R ^ α * m = a ^ θ * m ^ (1-θ) := by
    rw [show R = _ from rfl,← Real.rpow_mul (by positivity),
      show p/n * α = θ from by unfold θ; ring,Real.div_rpow ha.le hm.le,
      Real.rpow_sub hm,Real.rpow_one]
    ring
  have h₂ : R ^ (n/p) = a/m := by
    unfold R
    rw [← Real.rpow_mul (by positivity),show p/n * (n/p) = 1 from by field_simp,Real.rpow_one]
  refine ⟨h₁,?_⟩
  rw [← h₁,Real.rpow_sub hR,h₂]
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {f : E → ℂ}

local notation "d" => (finrank ℝ E : ℝ)
local notation "A" => eLpNorm f (ENNReal.ofReal p) volume

omit [Nontrivial E] in
theorem maximal_zero (hf : AEStronglyMeasurable f volume) {x : E} (hx : maximal f x = 0) :
    f =ᵐ[volume] 0 := by
  have hh (n : ℕ) : ∀ᵐ y ∂volume, y ∈ ball x (n+1 : ℝ) → f y = 0 := by
    have h := on_ball f (by positivity : 0 < (n+1 : ℝ)) x
    rw [hx,zero_mul,nonpos_iff_eq_zero] at h
    apply (ae_restrict_iff' measurableSet_ball).mp
    filter_upwards [(lintegral_eq_zero_iff' hf.restrict.enorm).mp h] with y hy
    exact enorm_eq_zero.mp hy
  filter_upwards [ae_all_iff.mpr hh] with y hy
  obtain ⟨n,hn⟩ := exists_nat_gt (dist y x)
  exact hy n (mem_ball.mpr (hn.trans (lt_add_one _)))

omit [Nontrivial E] in
theorem absolute_zero (α : ℝ) (hf : f =ᵐ[volume] 0) (x : E) : absolute α f x = 0 := by
  rw [absolute_congr α hf]
  simp [absolute]

omit [MeasurableSpace E] [BorelSpace E] in
theorem theta_range (ha : 0 < α) (hp : 1 < p) (h : p < d/α) :
    α*p/d ∈ Ioo (0:ℝ) 1 := by
  have hd : 0 < d := Nat.cast_pos.mpr (finrank_pos_iff.mpr inferInstance)
  exact ⟨div_pos (mul_pos ha (zero_lt_one.trans hp)) hd,
    (div_lt_one hd).mpr ((mul_comm α p).trans_lt ((lt_div_iff₀ ha).mp h))⟩

theorem hedberg (ha : 0 < α) (hd : α < d) (hp : 1 < p) (h : p < d/α)
    (hf : MemLp f (ENNReal.ofReal p) volume) (x : E) :
    absolute α f x ≤ ENNReal.ofReal (nearCost E α + farCost E α p) *
      A ^ (α*p/d) * maximal f x ^ (1 - α*p/d) := by
  have hn := nearCost_pos E ha
  have ht := farCost_pos ha hp h
  have hθ := theta_range ha hp h
  by_cases hA : A = 0
  · rw [absolute_zero α ((eLpNorm_eq_zero_iff hf.1
      (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp)).ne').mp hA)]
    exact zero_le
  by_cases hz : maximal f x = 0
  · rw [absolute_zero α (maximal_zero hf.1 hz)]
    exact zero_le
  by_cases hi : maximal f x = ⊤
  · rw [hi,ENNReal.top_rpow_of_pos (sub_pos.mpr hθ.2),
      ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.mpr (add_pos hn ht)).ne'
        (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hA) hf.2.ne).ne')]
    exact le_top
  let a := (A).toReal
  let m := (maximal f x).toReal
  let R := (a/m) ^ (p/d)
  have ha' : 0 < a := ENNReal.toReal_pos hA hf.2.ne
  have hm : 0 < m := ENNReal.toReal_pos hz hi
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨h₁,h₂⟩ := balance (ha.trans hd) (zero_lt_one.trans hp) ha' hm α
  have he : ENNReal.ofReal a = A := ENNReal.ofReal_toReal hf.2.ne
  have he' : ENNReal.ofReal m = maximal f x := ENNReal.ofReal_toReal hi
  unfold absolute
  rw [← lintegral_add_compl _ (measurableSet_ball (x := x) (ε := R))]
  refine (add_le_add (near ha hd f x hR) (far ha hp h hf.1 x hR)).trans_eq ?_
  rw [← he,← he',ENNReal.ofReal_rpow_of_pos ha',ENNReal.ofReal_rpow_of_pos hm,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    mul_assoc,mul_assoc (farCost E α p),h₁,h₂]
  congr 1
  ring

end Curvature.Strichartz
