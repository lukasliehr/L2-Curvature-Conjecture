import Curvature.Initial.InverseJets.Partitions

/-!
# Uniform constants for the inverse phase jets

For `st:fd057-1:inverse-jets`, the constants are chosen using
only the derivative order, two jet bounds and the lower bound
on speed. Earlier derivatives of R can be bounded independently
of ε only inside the arguments. The outer coefficient retains ε.
-/

open Filter Set Finset
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.InverseJets
open Parabolic.Graph (Plane Ambient)
open Calculus (properPartitions chainTerm partSize_lt)

def correction (n : ℕ) (M L C : ℝ) :=
  ∑ π ∈ properPartitions n, cost π.length (argumentCost L C) * M

def step (n : ℕ) (M L c C : ℝ) :=
  (cost 1 (baseCost L) * M + correction n M L C) / c

def constant (M L c : ℝ) : ℕ → ℝ
  | 0 => M
  | n+1 => max (constant M L c n) (step (n+1) M L c (constant M L c n))

variable {x : Source} {G : Source → Ambient} {R : Source → ℝ} {r : Target → ℝ}
    {M L c ε : ℝ} {J n : ℕ}

theorem constant_pos (hM : 0 < M) (L c : ℝ) (n : ℕ) : 0 < constant M L c n := by
  induction n with
  | zero => exact hM
  | succ n ih => exact ih.trans_le (le_max_left _ _)

structure Data (J : ℕ) (M L c ε : ℝ) (x : Source) (G : Source → Ambient)
    (R : Source → ℝ) (r : Target → ℝ) : Prop where
  outer_pos : 0 < M
  inner_pos : 0 < L
  speed_pos : 0 < c
  scale : ε ∈ Ioc (0:ℝ) 1
  smooth_G : ContDiffAt ℝ ∞ G x
  smooth_R : ContDiffAt ℝ ∞ R x
  smooth_r : ContDiffAt ℝ ∞ r (arguments G R x)
  identity : R =ᶠ[𝓝 x] fun y => -r (arguments G R y)
  speed : c ≤ 1 + timeSlope r (arguments G R x)
  outer : ∀ i ≤ J, Restricted (iteratedFDeriv ℝ i r (arguments G R x)) (M*ε)
  inner : ∀ i : ℕ, 0 < i → i ≤ J → ∀ w : Fin i → Letter, ‖jet G x w‖ ≤ L

namespace Data
variable (h : Data J M L c ε x G R r)
include h

theorem zero (w : Fin 0 → Letter) : |jet R x w| ≤ M*ε := by
  have he := h.outer 0 (Nat.zero_le _) Fin.elim0 (by simp)
  rw [iteratedFDeriv_zero_apply] at he
  rw [jet,iteratedFDeriv_zero_apply,h.identity.eq_of_nhds,abs_neg]
  exact he

theorem successor {C : ℝ} (hC : 0 ≤ C) (hn : 0 < n) (hj : n ≤ J)
    (ih : ∀ m < n, ∀ v : Fin m → Letter, weight v ≤ 2 → |jet R x v| ≤ C * ε)
    (w : Fin n → Letter) (hw : weight w ≤ 2) :
    |jet R x w| ≤ step n M L c C * ε := by
  have he := h.scale
  have hM := mul_pos h.outer_pos he.1
  have hL := h.inner_pos
  have hle := ENat.natCast_le_of_coe_top_le_withTop le_rfl n
  have hg := h.smooth_G.of_le hle
  have hR := h.smooth_R.of_le hle
  have hr := h.smooth_r.of_le hle
  have ha := one_block_bound (h.outer 1 (hn.trans_le hj)) hM.le
    (by unfold baseCost; positivity) (base_bound hn hg (h.inner n hn hj w))
  have hb : |∑ π ∈ properPartitions n, chainTerm r (arguments G R) x π (direction ∘ w)| ≤
      correction n M L C * ε := by
    rw [correction,Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π hp => ?_)
    refine (proper_bound hg hR hw π hp (h.outer π.length (π.length_le.trans hj))
      hM.le hL.le hC ?_ ?_).trans_eq (mul_assoc _ _ _).symm
    · exact fun i => h.inner _ (π.partSize_pos i) ((π.partSize_le i).trans hj) _
    · exact fun m hm v hv =>
        (ih m hm v hv).trans (mul_le_of_le_one_right hC he.2)
  have hc := h.speed_pos
  have hs := hc.trans_le h.speed
  apply le_of_mul_le_mul_left _ hc
  calc
    _ ≤ (1 + timeSlope r (arguments G R x)) * |jet R x w| :=
      mul_le_mul_of_nonneg_right h.speed (abs_nonneg _)
    _ = |fderiv ℝ r (arguments G R x) (jet (base G) x w) +
        ∑ π ∈ properPartitions n, chainTerm r (arguments G R) x π (direction ∘ w)| := by
      rw [← abs_of_pos hs,← abs_mul,principal hn hg hR hr h.identity,abs_neg]
    _ ≤ cost 1 (baseCost L) * (M*ε) + correction n M L C * ε :=
      (abs_add_le ..).trans (add_le_add ha hb)
    _ = _ := by unfold step; field_simp

theorem bound (hn : n ≤ J) :
    ∀ m ≤ n, ∀ w : Fin m → Letter, weight w ≤ 2 → |jet R x w| ≤ constant M L c n * ε := by
  induction n with
  | zero =>
    intro m hm w _
    have hm' : m = 0 := Nat.eq_zero_of_le_zero hm
    subst m
    exact h.zero w
  | succ n ih =>
    intro m hm w hw
    have hc := constant_pos h.outer_pos L c n
    have he := h.scale.1
    have hi := ih ((Nat.le_succ n).trans hn)
    rw [constant]
    rcases Nat.eq_or_lt_of_le hm with rfl|hm'
    · exact (h.successor hc.le (Nat.succ_pos n) hn
        (fun k hk => hi k (Nat.le_of_lt_succ hk)) w hw).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) he.le)
    · exact (hi m (Nat.le_of_lt_succ hm') w hw).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) he.le)

end Data
end Curvature.Initial.InverseJets
