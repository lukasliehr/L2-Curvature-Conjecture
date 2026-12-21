import Curvature.Geometry.DifferentialBianchi.Trace

/-!
# Contracted Bianchi identities in arbitrary coordinates

The contraction pairs the derivative slot with the first curvature
slot. The off-diagonal entries of the inverse metric occur in both
orders. The identities hold for every nondegenerate signature.

See `sc:geometry:bianchi`.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {U : Set E} {x : E}

variable [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace IsMetricOn
variable (hg : IsMetricOn g U) (hx : x ∈ U)
include hg hx

omit [Fintype ι] [DecidableEq ι] in
theorem ricci_deriv_symm (u v w : E) :
    formD g (ricci g) x u v w = formD g (ricci g) x u w v :=
  formD_symm hg.isOpen hx ((hg.smooth_ricci.contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt
    (by simp)) (fun _ hy => hg.ricci_symm hy) _ _ _ _

/-- `sc:geometry:contracted-curvature`. -/
theorem contracted_curvature (b : Basis ι ℝ E) (v w z : E) :
    (∑ i, ∑ j, (gram (g x) b)⁻¹ i j * curvatureD g x (b i) (b j) v w z) =
      formD g (ricci g) x w v z - formD g (ricci g) x z v w := by
  letI := FiniteDimensional.complete ℝ E
  rw [hg.ricci_deriv_symm hx w v z, hg.ricci_deriv_symm hx z v w,
    hg.ricci_deriv_eq_sum hx b, hg.ricci_deriv_eq_sum hx b]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub, hg.curvatureD_exchange hx]
  have h := hg.second_bianchi hx (b i) w z (b j) v
  rw [hg.curvatureD_swap_first hx w z (b i)] at h
  exact congrArg ((gram (g x) b)⁻¹ i j * ·) (by linarith only [h])

theorem scalar_deriv_eq_sum (b : Basis ι ℝ E) (u : E) :
    fderiv ℝ (scalarCurvature g) x u =
      ∑ i, ∑ j, (gram (g x) b)⁻¹ i j * formD g (ricci g) x u (b i) (b j) :=
  hg.metricTrace_deriv hx b
    ((hg.smooth_ricci.contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt (by simp)) u

/-- `sc:geometry:contracted-bianchi`. -/
theorem contracted_bianchi (b : Basis ι ℝ E) (v : E) :
    (∑ i, ∑ j, (gram (g x) b)⁻¹ i j * formD g (ricci g) x (b i) (b j) v) =
      1/2 * fderiv ℝ (scalarCurvature g) x v := by
  letI := FiniteDimensional.complete ℝ E
  let Q := (gram (g x) b)⁻¹
  let D := fun u y z => formD g (ricci g) x u y z
  let A := ∑ i, ∑ j, Q i j * D (b i) (b j) v
  have he (i j : ι) : D (b i) (b j) v =
      ∑ k, ∑ l, Q k l * curvatureD g x (b i) (b j) (b k) v (b l) := by
    refine (hg.ricci_deriv_eq_sum hx b _ _ _).trans ?_
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hg.curvatureD_swap_first hx, hg.curvatureD_swap_last hx, neg_neg]
  have ht : A = ∑ k, ∑ l, Q k l * (D v (b k) (b l) - D (b l) (b k) v) := by
    let W := fun (ij kl : ι × ι) =>
      Q ij.1 ij.2 * (Q kl.1 kl.2 * curvatureD g x (b ij.1) (b ij.2) (b kl.1) v (b kl.2))
    have h₁ : A = ∑ ij, ∑ kl, W ij kl := by
      unfold A
      simp only [he, W, Fintype.sum_prod_type, Finset.mul_sum]
    rw [h₁, Finset.sum_comm]
    simp only [W,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    change _ = Q k l * (formD g (ricci g) x v (b k) (b l) -
      formD g (ricci g) x (b l) (b k) v)
    rw [← hg.contracted_curvature hx b (b k) v (b l)]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  have hs : (∑ k, ∑ l, Q k l * D (b l) (b k) v) = A := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (· * D (b i) (b j) v) (hg.inverse_gram_symm hx b j i)
  simp only [mul_sub,Finset.sum_sub_distrib,hs] at ht
  rw [hg.scalar_deriv_eq_sum hx b]
  change A = 1/2 * ∑ k, ∑ l, Q k l * D v (b k) (b l)
  linarith only [ht]

theorem vacuum_divergence (b : Basis ι ℝ E) (h : ∀ y ∈ U, ricci g y = 0) (v w z : E) :
    (∑ i, ∑ j, (gram (g x) b)⁻¹ i j * curvatureD g x (b i) (b j) v w z) = 0 := by
  have he : ricci g =ᶠ[𝓝 x] fun _ => 0 := (hg.isOpen.eventually_mem hx).mono h
  have hd := (hg.smooth_ricci.contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt (by simp)
  rw [hg.contracted_curvature hx b, formD_apply hd, formD_apply hd, he.fderiv_eq, he.eq_of_nhds]
  simp

end IsMetricOn
end Curvature.Chart
