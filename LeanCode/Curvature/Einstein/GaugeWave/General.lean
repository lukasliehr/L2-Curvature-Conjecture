import Curvature.Geometry.DifferentialBianchi.Contractions
import Curvature.Geometry.Bochner.Derivative

/-!
# The wave identity for a covector satisfying the reduced equation

For `st:einstein-a:gauge-wave`, work in one open chart of any dimension.
The covector need not be a differential. The Ricci term is positive
because the curvature action on a covector and the interchange of the
last two slots of the curvature tensor each contribute a minus sign.
-/

open Filter Module Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Chart.IsMetricOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} {x : E} {g : E → Form E} {α : E → Lin E ℝ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (hg : IsMetricOn g U) (hx : x ∈ U) (b : Basis ι ℝ E)
include hg hx

omit [FiniteDimensional ℝ E] in
private theorem trace_symmetric {R T : E → E → ℝ}
    (h : ∀ u v, 2 * R u v = T u v + T v u) :
    (∑ i, ∑ j, (gram (g x) b)⁻¹ i j * R (b i) (b j)) =
      ∑ i, ∑ j, (gram (g x) b)⁻¹ i j * T (b i) (b j) := by
  let Q := (gram (g x) b)⁻¹
  have he : (∑ i, ∑ j, Q i j * T (b j) (b i)) = ∑ i, ∑ j, Q i j * T (b i) (b j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (· * T (b i) (b j)) (hg.inverse_gram_symm hx b j i)
  apply mul_left_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0)
  rw [two_mul (∑ i, ∑ j, Q i j * T (b i) (b j)), ← he]
  conv_rhs => lhs; rw [he]
  simp only [Q,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_add, ← h, mul_left_comm]

variable (hred : ∀ y ∈ U, ∀ u v, 2 * ricci g y u v =
    oneFormD g α y u v + oneFormD g α y v u)
include hred

theorem reduced_trace : scalarCurvature g x = metricTrace g (oneFormD g α) x := by
  let b := finBasis ℝ E
  rw [hg.scalar_eq_sum hx b,hg.metricTrace_eq_sum hx b]
  exact hg.trace_symmetric hx b (R := fun u v => ricci g x u v) (T := fun u v => oneFormD g α x u v) (hred _ hx)

variable (hα : ContDiffOn ℝ ∞ α U)
include hα

omit [Fintype ι] [DecidableEq ι] in
private theorem differentiated_reduced (u v w : E) :
    2 * formD g (ricci g) x u v w =
      formD g (oneFormD g α) x u v w + formD g (oneFormD g α) x u w v := by
  letI := FiniteDimensional.complete ℝ E
  have hn := hg.isOpen.mem_nhds hx
  have hd := (hg.smooth_ricci.contDiffAt hn).differentiableAt (by simp)
  have ht := ((hg.smooth_oneFormD hα).contDiffAt hn).differentiableAt (by simp)
  have hr := hasFDerivAt_eval (hasFDerivAt_eval hd.hasFDerivAt v) w
  have hs (a c : E) := hasFDerivAt_eval (hasFDerivAt_eval ht.hasFDerivAt a) c
  have he : 2 * fderiv ℝ (ricci g) x u v w =
      fderiv ℝ (oneFormD g α) x u v w + fderiv ℝ (oneFormD g α) x u w v :=
    DFunLike.congr_fun (hasFDerivAt_unique_on (hg.isOpen.uniqueDiffOn _ hx) hx
      (hr.const_smul (2:ℝ)) ((hs v w).add (hs w v)) (fun y hy => hred y hy v w)) u
  rw [formD_apply hd,formD_apply ht,formD_apply ht]
  linarith only [he,hred x hx (christoffel g x u v) w,hred x hx v (christoffel g x u w)]

/-- Contract the first two lower slots of the second covariant derivative. -/
theorem reduced_wave (v : E) :
    (∑ i, ∑ j, (gram (g x) b)⁻¹ i j *
      formD g (oneFormD g α) x (b i) (b j) v) +
      ricci g x v ((g x).inverse (α x)) = 0 := by
  letI := FiniteDimensional.complete ℝ E
  let Q := (gram (g x) b)⁻¹
  let D := formD g (oneFormD g α) x
  let R := formD g (ricci g) x
  let Y := (g x).inverse (α x)
  have hs : fderiv ℝ (scalarCurvature g) x v =
      ∑ i, ∑ j, Q i j * D v (b i) (b j) :=
    (hg.scalar_deriv_eq_sum hx b v).trans
      (hg.trace_symmetric hx b (R := R v) (T := D v) (hg.differentiated_reduced hx hred hα v))
  have he (u w : E) : D u v w - D v u w = curvatureValue g x u v w Y := by
    rw [hg.curvatureValue_swap_last hx u v w, curvatureValue, hg.symm _ hx _ Y,
      show Y = _ from rfl, (hg.invertible x hx).self_apply_inverse]
    exact hg.oneForm_commutator hα hx u v w
  have hc : (∑ i, ∑ j, Q i j * D (b i) (b j) v) + ricci g x v Y =
      2 * (∑ i, ∑ j, Q i j * R (b i) (b j) v) - ∑ i, ∑ j, Q i j * D v (b i) (b j) := by
    rw [hg.ricci_eq_sum hx b]
    simp only [Q,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h : 2 * R (b i) (b j) v = D (b i) (b j) v + D (b i) v (b j) :=
      hg.differentiated_reduced hx hred hα _ _ _
    rw [← he, mul_left_comm 2, h]
    ring
  refine hc.trans ?_
  rw [← hs]
  unfold Q R
  rw [hg.contracted_bianchi hx b]
  ring

theorem reduced_wave_components (v : E) :
    (∑ i, ∑ j, (gram (g x) b)⁻¹ i j *
      formD g (oneFormD g α) x (b i) (b j) v) +
      (∑ i, ∑ j, ricci g x v (b i) * (gram (g x) b)⁻¹ i j * α x (b j)) = 0 := by
  have hw := hg.reduced_wave hx b hred hα v
  have he : ricci g x v ((g x).inverse (α x)) =
      (∑ i, ∑ j, ricci g x v (b i) * (gram (g x) b)⁻¹ i j * α x (b j)) := by
    conv_lhs => rw [← b.sum_repr ((g x).inverse (α x))]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, hg.coord_inverse_gram hx b, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hg.invertible x hx).self_apply_inverse]
    ring
  rwa [← he]

end Curvature.Chart.IsMetricOn
