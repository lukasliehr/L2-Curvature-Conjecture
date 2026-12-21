import Curvature.Initial.Structure.NormalLapse.Commutator.Product
import Curvature.Initial.Structure.NormalLapse.Evaluation

/-!
# Pointwise estimate for the normal scalar commutator

In Lemma 53.7 (`st:PI-regx:Na-equation`, PI:r24) the trace differential
can be computed in an ambient frame. The other sums use the induced
orthonormal frame. Only tangential directions differentiate the lapse.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels.Data
open Tensor

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    {p : M}

local notation "I" => 𝓘(ℝ,V)
local notation "J" => 𝓘(ℝ,Plane)
local notation "a" => lapse g u
local notation "vₐ" => dP g u (lapse g u)
local notation "∇₀" => covariantDerivative (finBasis ℝ V) D.metric.toSmoothMetric

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

private theorem derivative_B_bound (hp : p ∈ U) (ha : a p ≤ 3/2)
    (X Y Z : TangentSpace I p) (hX : proj g u p X = X) :
    |evaluate Fin.elim0 ![X,Y,Z] (∇₀ (ofFormField D.B) p)| ≤
      (√(g p (vₐ p) (vₐ p)) * D.metric.tensorNorm (ofFormField D.theta p) +
        3/2 * D.metric.tensorNorm (∇₀ (ofFormField D.theta) p)) *
      √(g p X X) * √(g p Y Y) * √(g p Z Z) := by
  have hd := D.metric.abs_inner_le p (vₐ p) X
  rw [D.dP_pair hp,hX] at hd
  rw [D.derivative_B_product hp]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (D.lapse_pos hp)]
  have h₁ := mul_le_mul hd (D.metric.form_le D.theta p Y Z) (abs_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have h₂ := mul_le_mul ha (D.metric.eval_three_le (∇₀ (ofFormField D.theta) p) X Y Z)
    (abs_nonneg _) (by norm_num)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

private theorem abs_fin_sum_le {n : ℕ} (f : Fin n → ℝ) (b : ℝ)
    (hb : ∀ i, |f i| ≤ b) : |∑ i, f i| ≤ n * b := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)

private theorem commutator_estimate {r l t v h qg dt G : ℝ}
    (B H : Fin 2 → Fin 2 → ℝ) (C : Fin 3 → ℝ) (P : Fin 2 → ℝ)
    (heq : l^2 * r = 2 * G - 2 * (∑ i, ∑ j, B i j * H i j) + ((∑ i, C i) - 2 * ∑ i, P i))
    (ha : 1/2 ≤ l) (hv : 0 ≤ v) (ht : 0 ≤ t) (hdt : 0 ≤ dt)
    (hG : |G| ≤ v * qg) (hB : ∀ i j, |B i j| ≤ 3/2 * t)
    (hH : ∀ i j, |H i j| ≤ h)
    (hC : ∀ i, |C i| ≤ (v * t + 3/2 * dt) * v)
    (hP : ∀ i, |P i| ≤ (v * t + 3/2 * dt) * v) :
    |r| ≤ 48 * (v * qg + t * h + v^2 * t + v * dt) := by
  have hBH : |∑ i, ∑ j, B i j * H i j| ≤ (2:ℝ) * (2 * (3/2 * t * h)) := by
    refine (abs_fin_sum_le _ (2 * (3/2 * t * h)) ?_).trans_eq (by norm_num)
    intro i
    refine (abs_fin_sum_le _ (3/2 * t * h) ?_).trans_eq (by norm_num)
    intro j
    rw [abs_mul]
    exact mul_le_mul (hB i j) (hH i j) (abs_nonneg _) (by positivity)
  have hc := abs_fin_sum_le C _ hC
  have hp := abs_fin_sum_le P _ hP
  norm_num only [Nat.cast_ofNat] at hc hp
  have hh : (1:ℝ)/4 * |r| ≤ |l^2 * r| := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg l)]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [ha]) (abs_nonneg _)
  rw [heq] at hh
  have hu := hh.trans ((abs_add_le ..).trans
    (add_le_add (abs_sub ..) (abs_sub ..)))
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hu
  linarith only [hu,hG,hBH,hc,hp,(abs_nonneg G).trans hG,
    mul_nonneg (sq_nonneg v) ht,mul_nonneg hv hdt]

/-- The commutator contribution to PI:r24, with an absolute constant. -/
theorem commutator_bound (s : ℝ) (x : level U u s)
    (hlo : 1/2 ≤ a x.val) (hhi : a x.val ≤ 3/2) :
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    let v := √(g x.val (vₐ x.val) (vₐ x.val))
    let qg := √(g x.val (dP g u (q g u) x.val) (dP g u (q g u) x.val))
    let t := D.metric.tensorNorm (ofFormField D.theta x.val)
    let dt := D.metric.tensorNorm (∇₀ (ofFormField D.theta) x.val)
    let h := (D.riemannian s).tensorNorm (D.leafHessian s a x)
    |D.commutator x.val| ≤ 48 * (v * qg + t * h + v^2 * t + v * dt) := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  intro v qg t dt h
  obtain ⟨e,he⟩ := D.exists_frame s x
  obtain ⟨E,hE⟩ := D.ambient_frame x.val
  let F := ∇₀ (ofFormField D.B) x.val
  let L := D.incl s x
  have hv : D.incl s x (D.grad s (a ∘ Subtype.val) x) = vₐ x.val := D.grad_eq_proj s D.smooth_lapse x
  have hc : mvfderiv J (D.c ∘ Subtype.val) x (D.grad s (a ∘ Subtype.val) x) =
      mvfderiv I D.c x.val (vₐ x.val) := by
    rw [← hv]
    exact mfderiv_comp_apply x ((D.smooth_c.contMDiffAt
      (D.open_set.mem_nhds x.property.1)).mdifferentiableAt (by simp))
      ((D.embedded s).inclusion_smooth.mdifferentiable (by simp) x) _
  have hl (i) : D.gamma s x (e i) (e i) = 1 :=
    (he i i).trans (if_pos rfl)
  have hL (i) : g x.val (L (e i)) (L (e i)) = 1 := hl i
  have hA (i) : g x.val (E i) (E i) = 1 := (hE i i).trans (if_pos rfl)
  have heq := D.lapse_commutator s x e he
  dsimp only at heq
  rw [hc,D.derivative_c_frame x.property.1 _ E hE] at heq
  simp only [D.derivative_B s x D.smooth_B,hv] at heq
  refine commutator_estimate
    (fun i j => D.restrict s D.B x (e i) (e j))
    (fun i j => evaluate Fin.elim0 ![e i,e j] (D.leafHessian s a x))
    (fun i => evaluate Fin.elim0 ![vₐ x.val,E i,E i] F)
    (fun i => evaluate Fin.elim0 ![L (e i),L (e i),vₐ x.val] F)
    heq hlo (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (D.metric.abs_inner_le _ _ _) ?_ ?_ ?_ ?_
  · intro i j
    have hh := D.metric.form_le D.theta x.val (L (e i)) (L (e j))
    rw [hL,hL,Real.sqrt_one,mul_one,mul_one] at hh
    rw [D.restrict_apply,D.B_apply,abs_mul,abs_of_pos (D.lapse_pos x.property.1)]
    exact mul_le_mul hhi hh (abs_nonneg _) (by norm_num)
  · intro i j
    have hh := (D.riemannian s).eval_two_le (D.leafHessian s a x) (e i) (e j)
    rw [hl,hl,Real.sqrt_one,mul_one,mul_one] at hh
    exact hh
  · intro i
    have hh := D.derivative_B_bound x.property.1 hhi (vₐ x.val) (E i) (E i)
      (D.proj_idem x.property.1 _)
    rw [hA,Real.sqrt_one,mul_one,mul_one] at hh
    exact hh
  · intro i
    have hh := D.derivative_B_bound x.property.1 hhi (L (e i)) (L (e i)) (vₐ x.val)
      (D.proj_incl s x _)
    rw [hL,Real.sqrt_one,mul_one,mul_one] at hh
    exact hh

end Curvature.Initial.LocalLevels.Data
