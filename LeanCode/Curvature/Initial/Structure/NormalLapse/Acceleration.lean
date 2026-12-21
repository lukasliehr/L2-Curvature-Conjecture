import Curvature.Initial.Structure.NormalLapse.Acceleration.Normal
import Curvature.Geometry.TensorEvaluation
import Curvature.Initial.Structure.NormalDerivatives.Frame

/-!
# The acceleration contribution to the normal lapse equation

For Lemma 53.7 (`st:PI-regx:Na-equation`), use the cancelled formula
for the normal derivative of α against that derivative itself. The
result uses only the projected gradients of a and q. Both vector slots
of k contribute to the derivative of k(α,N).
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels.Data

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    {p : M}

local notation "I" => 𝓘(ℝ,V)
local notation "N" => normal g u
local notation "a" => lapse g u
local notation "v" => dP g u (lapse g u)
local notation "Q" => dP g u (q g u)
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

private theorem length_step {b x y z t r j n : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 2) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (he : x ^ 2 = -b * (r - j) - (b ^ 2 * y ^ 2) * n)
    (hr : |r| ≤ z * x) (hj : |j| ≤ t * y * x) (hn : |n| ≤ x) :
    x ≤ 2 * (z + t * y) + 4 * y ^ 2 := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    positivity
  apply le_of_mul_le_mul_right _ h
  rw [← sq,he]
  refine (le_abs_self _).trans ((abs_sub ..).trans ?_)
  rw [abs_mul,abs_neg,abs_of_nonneg hb,abs_mul,abs_of_nonneg (by positivity : 0 ≤ b ^ 2 * y ^ 2)]
  have h₁ := mul_le_mul hb' ((abs_sub ..).trans (add_le_add hr hj)) (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hb' 2) (sq_nonneg y))
    hn (abs_nonneg _) (by positivity)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- Bound the full normal derivative, without any term involving |q|. -/
theorem normal_alpha_length_le (hp : p ∈ U) (ha : 1 / 2 ≤ a p) :
    let Y := D.metric.vectorDerivative D.alpha p (N p)
    √(g p Y Y) ≤ 2 * (√(g p (Q p) (Q p)) +
      D.metric.tensorNorm (Tensor.ofFormField D.theta p) * √(g p (v p) (v p))) +
      4 * √(g p (v p) (v p)) ^ 2 := by
  intro Y
  obtain ⟨_,hf⟩ := D.ambient_frame p
  have hn := NormalDerivatives.g_nonneg hf
  have hN := D.metric.abs_inner_le p (N p) Y
  rw [D.unit hp,Real.sqrt_one,one_mul] at hN
  refine length_step (inv_nonneg.mpr (D.lapse_pos hp).le) (inv_le_two_of_half_le ha)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    ?_ (D.metric.abs_inner_le p (Q p) Y) (D.metric.form_le D.theta p (v p) Y) hN
  have he := congrArg (fun Z => g p Z Y) (D.normal_alpha hp)
  rw [map_sub,sub_apply,map_smul,map_smul,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    map_sub,sub_apply,D.shape_lower] at he
  rw [Real.sq_sqrt (hn Y),Real.sq_sqrt (hn (v p))]
  exact he

private theorem derivative_step {d k t z y w x A B C : ℝ}
    (hd : 0 ≤ d) (hk : 0 ≤ k) (ht : 0 ≤ t) (hz : 0 ≤ z) (hy : 0 ≤ y) (hw : 0 ≤ w)
    (hw' : w ≤ 2 * y) (hx : x ≤ 2 * (z + t * y) + 4 * y ^ 2)
    (h₁ : |A| ≤ d * w) (h₂ : |B| ≤ k * x) (h₃ : |C| ≤ k * w * w) :
    |A + B + C| ≤ 8 * (d * y + k * (z + t * y + y ^ 2)) := by
  refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
  have ha := h₁.trans (mul_le_mul_of_nonneg_left hw' hd)
  have hb := h₂.trans (mul_le_mul_of_nonneg_left hx hk)
  have hc := h₃.trans (mul_le_mul (mul_le_mul_of_nonneg_left hw' hk) hw' hw (by positivity))
  refine (add_le_add (add_le_add ha hb) hc).trans ?_
  nlinarith only [mul_nonneg hd hy,mul_nonneg hk (add_nonneg hz (mul_nonneg ht hy))]

/-- The derivative of k(α,N) in PI:r24, with a numerical constant. -/
theorem normal_k_alpha_N_le (k : BilinearField I M)
    (hk : Tensor.RegularOn (finBasis ℝ V) ∞ (Tensor.ofFormField k) U)
    (hp : p ∈ U) (ha : 1 / 2 ≤ a p) :
    |normalAction g u (fun r => k r (D.alpha r) (N r)) p| ≤
      8 * (D.metric.tensorNorm (Tensor.covariantDerivative (finBasis ℝ V)
          D.metric.toSmoothMetric (Tensor.ofFormField k) p) * √(g p (v p) (v p)) +
        D.metric.tensorNorm (Tensor.ofFormField k p) * (√(g p (Q p) (Q p)) +
          D.metric.tensorNorm (Tensor.ofFormField D.theta p) * √(g p (v p) (v p)) +
          √(g p (v p) (v p)) ^ 2)) := by
  have h₁ := D.metric.eval_three_le
    (Tensor.covariantDerivative (finBasis ℝ V) D.metric.toSmoothMetric (Tensor.ofFormField k) p)
    (N p) (D.alpha p) (N p)
  have h₂ := D.metric.form_le k p (D.metric.vectorDerivative D.alpha p (N p)) (N p)
  rw [D.unit hp,Real.sqrt_one,mul_one,mul_one] at h₁
  rw [D.unit hp,Real.sqrt_one,mul_one] at h₂
  rw [D.normal_k_alpha_N k hk hp]
  exact derivative_step (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (D.alpha_length_le hp ha)
    (D.normal_alpha_length_le hp ha) h₁ h₂ (D.metric.form_le k p (D.alpha p) (D.alpha p))

end Curvature.Initial.LocalLevels.Data
