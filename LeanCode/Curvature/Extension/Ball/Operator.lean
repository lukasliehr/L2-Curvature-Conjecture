import Curvature.Extension.Ball.Notation
import Curvature.Extension.Ball.Cutoff
import Curvature.Extension.Ball.Moments

/-!
# The reflection operator

Definition 24.5 (`st:extension:operator`) and parts (1)–(2) of
Proposition 24.6. For every positive exterior distance only finitely
many summands can survive. The linear map on total representatives
depends solely on the values in the closed ball.
-/

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Extension.Ball

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ t t₀ : ℝ} {x θ : X}

/-- Cut off the radial evaluation. The formula automatically vanishes at
parameters at most $-1$ for the widths used here. -/
def profile (δ : ℝ) (f : X → E) (θ : X) (s : ℝ) : E :=
  cutoff δ s • f (radial θ s)

def term (δ : ℝ) (f : X → E) (k : ℕ) (θ : X) (t : ℝ) : E :=
  a k • profile δ f θ (b k * t)

def reflected (δ : ℝ) (f : X → E) (θ : X) (t : ℝ) : E := ∑' k, term δ f k θ t

def extend (δ : ℝ) (f : X → E) (x : X) : E :=
  if ‖x‖ ≤ 1 then f x else reflected δ f (direction x) (‖x‖ - 1)

theorem profile_zero (hd : 0 < δ) (f : X → E) (θ : X) {s : ℝ} (hs : s ≤ -δ) :
    profile δ f θ s = 0 := by rw [profile, cutoff_zero hd hs, zero_smul]

theorem term_zero (hd : 0 < δ) (f : X → E) (θ : X) (k : ℕ)
    (ht : t₀ ≤ t) (hk : δ ≤ 2 ^ k * t₀) : term δ f k θ t = 0 := by
  have h := hk.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [term, b_eq, neg_mul, profile_zero hd f θ (neg_le_neg h), smul_zero]

theorem eventually_zero (hd : 0 < δ) (ht : 0 < t₀) :
    ∃ n : ℕ, ∀ k ≥ n, ∀ t ≥ t₀, ∀ (f : X → E) (θ : X), term δ f k θ t = 0 := by
  obtain ⟨n, hn⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
      (eventually_ge_atTop (δ / t₀)))
  exact ⟨n, fun k hk t ht' f θ => term_zero hd f θ k ht' ((div_le_iff₀ ht).mp (hn k hk))⟩

theorem term_summable (hd : 0 < δ) (f : X → E) (θ : X) (ht : 0 < t) :
    Summable (fun k => term δ f k θ t) := by
  obtain ⟨n, hn⟩ := eventually_zero (E := E) hd ht
  exact summable_of_ne_finset_zero (s := Finset.range n) fun k hk =>
    hn k (le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))) t le_rfl f θ

theorem reflected_zero (hd : 0 < δ) (f : X → E) (θ : X) (ht : δ ≤ t) :
    reflected δ f θ t = 0 := by
  have he (k : ℕ) : term δ f k θ t = 0 :=
    term_zero hd f θ k ht (le_mul_of_one_le_left hd.le (one_le_pow₀ (by norm_num)))
  simp [reflected, he]

theorem reflected_eq_sum (hd : 0 < δ) (ht : 0 < t₀) :
    ∃ n : ℕ, ∀ t ≥ t₀, ∀ (f : X → E) (θ : X),
      reflected δ f θ t = ∑ k ∈ Finset.range n, term δ f k θ t := by
  obtain ⟨n, hn⟩ := eventually_zero (E := E) hd ht
  refine ⟨n, fun t ht' f θ => tsum_eq_sum fun k hk => ?_⟩
  exact hn k (le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))) t ht' f θ

theorem extend_agrees (δ : ℝ) (f : X → E) : EqOn (extend δ f) f (closedBall 0 1) := by
  intro x hx
  exact if_pos (mem_closedBall_zero_iff.mp hx)

theorem extend_outside (δ : ℝ) (f : X → E) (hx : 1 < ‖x‖) :
    extend δ f x = reflected δ f (direction x) (‖x‖ - 1) := if_neg hx.not_ge

theorem extend_radial (δ : ℝ) (f : X → E) (hθ : ‖θ‖ = 1) (ht : 0 < t) :
    extend δ f (radial θ t) = reflected δ f θ t := by
  have h := radial_norm hθ (by linarith : -1 ≤ t)
  have he : direction (radial θ t) = θ := by
    rw [direction, h, radial, inv_smul_smul₀ (by linarith : 1 + t ≠ 0)]
  rw [extend_outside δ f (by linarith : 1 < ‖radial θ t‖), he, h, add_sub_cancel_left]

theorem extend_congr (hd : 0 < δ) (hd' : δ < 1 / 4) {f g : X → E}
    (he : EqOn f g (closedBall 0 1)) : extend δ f = extend δ g := by
  funext x
  by_cases hx : ‖x‖ ≤ 1
  · have hm := mem_closedBall_zero_iff.mpr hx
    rw [extend_agrees δ f hm, extend_agrees δ g hm, he hm]
  have hp := lt_of_not_ge hx
  rw [extend_outside δ f hp, extend_outside δ g hp]
  refine tsum_congr fun k => ?_
  unfold term
  by_cases h : b k * (‖x‖ - 1) ≤ -δ
  · rw [profile_zero hd f _ h, profile_zero hd g _ h]
  have h' : b k * (‖x‖ - 1) < 0 :=
    mul_neg_of_neg_of_pos (by rw [b_eq]; exact neg_neg_of_pos (by positivity)) (by linarith)
  have hm : radial (direction x) (b k * (‖x‖ - 1)) ∈ closedBall (0 : X) 1 := by
    rw [mem_closedBall_zero_iff, radial_norm
      (norm_direction (norm_pos_iff.mp (by linarith : 0 < ‖x‖))) (by linarith)]
    linarith
  rw [profile, profile, he hm]

theorem extend_support (hd : 0 < δ) (f : X → E) :
    tsupport (extend δ f) ⊆ closedBall 0 (1 + δ) := by
  apply closure_minimal _ isClosed_closedBall
  apply Function.support_subset_iff'.mpr
  intro x hx
  rw [mem_closedBall_zero_iff] at hx
  rw [extend_outside δ f (by linarith), reflected_zero hd f _ (by linarith)]

/-- One operator for all derivative orders. -/
def extension (hd : 0 < δ) : (X → E) →ₗ[ℝ] X → E where
  toFun := extend δ
  map_add' f g := by
    funext x
    by_cases hx : ‖x‖ ≤ 1
    · simp [extend, hx]
    have ht := sub_pos.mpr (lt_of_not_ge hx)
    simp only [Pi.add_apply, extend, if_neg hx, reflected,
      ← (term_summable hd f (direction x) ht).tsum_add (term_summable hd g (direction x) ht)]
    exact tsum_congr fun k => by simp [term, profile, smul_add]
  map_smul' c f := by
    funext x
    by_cases hx : ‖x‖ ≤ 1
    · simp [extend, hx]
    simp only [RingHom.id_apply, Pi.smul_apply, extend, if_neg hx, reflected, ← tsum_const_smul'']
    exact tsum_congr fun k => by simp only [term, profile, Pi.smul_apply, smul_comm _ c]

theorem extend_linear (hd : 0 < δ) (f g : X → E) (r : ℝ) :
    extend δ (f + r • g) = extend δ f + r • extend δ g :=
  (map_add (extension hd) f (r • g)).trans (congrArg (extend δ f + ·) (map_smul (extension hd) r g))

end Curvature.Extension.Ball
