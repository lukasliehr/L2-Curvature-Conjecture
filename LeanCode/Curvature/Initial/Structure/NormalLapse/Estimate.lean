import Curvature.Initial.Structure.NormalLapse
import Curvature.Initial.Structure.NormalLapse.Acceleration
import Curvature.Initial.Structure.NormalLapse.Commutator
import Curvature.Initial.Structure.NormalLapse.Traces

/-!
# Uniform bound for the normal lapse source

Lemma 53.7 (`st:PI-regx:Na-equation`), PI:r24. The estimate uses
the tangential Hessian of a, the tangential gradient of q and the
full ambient derivatives of θ and k. All terms linear in q have
already cancelled before the individual bounds are combined.
-/

open Module Set IsManifold Manifold
open scoped ContDiff Manifold Real
noncomputable section

namespace Curvature.Initial.LocalLevels.Data
open Tensor

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

private theorem trace_sum {t v b k d r P C J : ℝ}
    (ht : 0 ≤ t) (hv : 0 ≤ v) (hk : 0 ≤ k) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hb : b ≤ 2 * v)
    (hP : |P| ≤ 324 * ((t + b + k) * d + k * r))
    (hC : |C| ≤ (6 * t + 4 * b) * (d + r)) (hJ : |J| ≤ 3 * (d * b)) :
    |P| + |C| + |J| ≤ 662 * (t + v + k) * (d + r) := by
  refine (add_le_add (add_le_add hP hC) hJ).trans ?_
  calc
    _ ≤ 324 * ((t + 2 * v + k) * d + k * r) +
        (6 * t + 4 * (2 * v)) * (d + r) + 3 * (d * (2 * v)) := by gcongr
    _ ≤ _ := by
      rw [← sub_nonneg]
      ring_nf
      positivity

private theorem source_sum {t v k h z s d r q B L Y P C J : ℝ}
    (ht : 0 ≤ t) (hv : 0 ≤ v) (hk : 0 ≤ k) (hh : 0 ≤ h) (hz : 0 ≤ z)
    (hs : 0 ≤ s) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hB : |B| ≤ 48 * (v * z + t * h + v^2 * t + v * s)) (hL : |L| ≤ t * s)
    (hY : |Y| ≤ 8 * (d * v + k * (z + t * v + v^2)))
    (hP : |P| + |C| + |J| ≤ 662 * (t + v + k) * (d + r)) :
    |B + 2 * L + 2 * Y + P + C - J| ≤
      700 * (t + v + k) * (h + z + s + d + r) +
        700 * (t + v + k) * (t^2 + v^2 + |q|^2 + k^2) := by
  have ha (a b : ℝ) : |a + 2 * b| ≤ |a| + 2 * |b| := by
    refine (abs_add_le ..).trans_eq ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : |B + 2 * L + 2 * Y + P + C - J| ≤
      |B| + 2 * |L| + 2 * |Y| + (|P| + |C| + |J|) := by
    rw [← add_assoc,← add_assoc]
    exact (abs_sub ..).trans (add_le_add ((abs_add_le ..).trans
      (add_le_add ((abs_add_le ..).trans (add_le_add ((ha ..).trans
        (add_le_add (ha ..) le_rfl)) le_rfl)) le_rfl)) le_rfl)
  have hy : |Y| ≤ 8 * (d * v + k * (z + (t^2 + v^2) + v^2)) := by
    have htv : t * v ≤ t^2 + v^2 := by nlinarith [sq_nonneg (t-v)]
    exact hY.trans (by gcongr)
  refine he.trans ((add_le_add (add_le_add (add_le_add hB
    (mul_le_mul_of_nonneg_left hL (by norm_num : (0:ℝ) ≤ 2)))
      (mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ) ≤ 2))) hP).trans ?_)
  rw [← sub_nonneg]
  ring_nf
  positivity

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    (k : BilinearField 𝓘(ℝ,V) M) {p : M}

local notation "N" => normal g u
local notation "a" => lapse g u
local notation "vₐ" => dP g u (lapse g u)
local notation "∇₀" => covariantDerivative (finBasis ℝ V) D.metric.toSmoothMetric

theorem constraint_terms_le (hk : RegularOn (finBasis ℝ V) ∞ (ofFormField k) U)
    (hp : p ∈ U) (ha : 1 / 2 ≤ a p) :
    |D.residual k p (N p)| + |D.sourceC k N p| + |D.divK k p (D.alpha p)| ≤
      662 * (D.metric.tensorNorm (ofFormField D.theta p) + √(g p (vₐ p) (vₐ p)) +
        D.metric.tensorNorm (ofFormField k p)) *
      (D.metric.tensorNorm (∇₀ (ofFormField k) p) +
        D.metric.tensorNorm (D.metric.ricciJetTensor 0 p)) :=
  trace_sum (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (D.alpha_length_le hp ha)
    (D.residual_normal_le k hk hp) (D.sourceC_normal_le k hp) (D.divK_alpha_le k p)

/-- The numerical constant is independent of the metric, the datum,
the leaf and the point. No phase equation is needed for this estimate. -/
theorem normal_lapse_bound (hk : RegularOn (finBasis ℝ V) ∞ (ofFormField k) U)
    (s : ℝ) (x : level U u s) (hlo : 1 / 2 ≤ a x.val) (hhi : a x.val ≤ 3 / 2) :
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    let t := D.metric.tensorNorm (ofFormField D.theta x.val)
    let v := √(g x.val (vₐ x.val) (vₐ x.val))
    let K := D.metric.tensorNorm (ofFormField k x.val)
    |D.h₁ k x.val| ≤
      700 * (t + v + K) * ((D.riemannian s).tensorNorm (D.leafHessian s a x) +
        √(g x.val (dP g u (q g u) x.val) (dP g u (q g u) x.val)) +
        D.metric.tensorNorm (∇₀ (ofFormField D.theta) x.val) +
        D.metric.tensorNorm (∇₀ (ofFormField k) x.val) +
        D.metric.tensorNorm (D.metric.ricciJetTensor 0 x.val)) +
      700 * (t + v + K) * (t^2 + v^2 + |q g u x.val|^2 + K^2) := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  intro t v K
  unfold h₁
  exact source_sum (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (D.commutator_bound s x hlo hhi) (D.thetaNormalPair_le x.property.1)
    (D.normal_k_alpha_N_le k hk x.property.1 hlo) (D.constraint_terms_le k hk x.property.1 hlo)

end Curvature.Initial.LocalLevels.Data
