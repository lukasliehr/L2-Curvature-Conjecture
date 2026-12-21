import Curvature.Green.Capacity.Cube.Lines

/-!
# Integral estimate on a three-dimensional cube

For `st:harnack:poincare`, compare each point with the mean by
integrating differences against an independent second point. The
three increments are then estimated on the product cube.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology ContDiff Real
noncomputable section

namespace Curvature.Green.Capacity.Cube
open Harmonic (X)
open Sobolev (classicalGradient)

variable (Q : Cube) {f : X → ℝ} {U : Set X}

def mean (f : X → ℝ) := (Q.side^3)⁻¹ * ∫ x, f x ∂Q.μ

def diff (f : X → ℝ) (z : X × X) := (f z.1 - f z.2)^2

theorem diff_mem (hf : ContinuousOn f Q.closed) :
    Integrable (diff f) (Q.μ.prod Q.μ) := by
  rw [μ,Measure.prod_restrict,← Measure.volume_eq_prod]
  exact (((hf.comp continuous_fst.continuousOn (fun _ hz => hz.1)).sub
    (hf.comp continuous_snd.continuousOn (fun _ hz => hz.2))).pow 2).integrableOn_compact
      (Q.compact.prod Q.compact)

theorem mean_estimate (hf : ContinuousOn f Q.closed) :
    Q.side^3 * (∫ x, (f x - Q.mean f)^2 ∂Q.μ) ≤ ∫ z, diff f z ∂Q.μ.prod Q.μ := by
  rw [← integral_const_mul,integral_prod _ (Q.diff_mem hf)]
  have hi : Integrable f Q.μ := hf.integrableOn_compact Q.compact
  have hh : Integrable (fun x => (f x - Q.mean f)^2) Q.μ :=
    ((hf.sub continuousOn_const).pow 2).integrableOn_compact Q.compact
  refine integral_mono (hh.const_mul _) (Q.diff_mem hf).integral_prod_left fun x => ?_
  have hp : 0 < Q.side^3 := pow_pos Q.pos _
  have hx : Integrable (fun y => (f x - f y)^2) Q.μ :=
    ((continuousOn_const.sub hf).pow 2).integrableOn_compact Q.compact
  have hb := integral_sq (Q.mass.symm ▸ hp) ((integrable_const (f x)).sub hi) hx
  simp only [Pi.sub_apply] at hb
  rw [integral_sub (integrable_const _) hi,integral_const,smul_eq_mul,Q.mass] at hb
  apply le_of_mul_le_mul_left _ hp
  have he : Q.side^3 * (Q.side^3 * (f x - Q.mean f)^2) =
      (Q.side^3 * f x - ∫ y, f y ∂Q.μ)^2 := by
    rw [← mul_assoc,← sq,← mul_pow,mul_sub,mean,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
  exact he.trans_le hb

private theorem telescoping (u : ℕ → ℝ) :
    (u 0 - u 3)^2 ≤ 3 * ∑ i : Fin 3, (u i.val - u (i.val+1))^2 := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 3 => (1:ℝ))
    (fun i => u i.val - u (i.val+1))
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,mul_one] at hh
  refine le_trans (le_of_eq ?_) hh
  rw [Fin.sum_univ_three]
  norm_num

theorem gradient_formula (ho : IsOpen U) (hu : Q.closed ⊆ U) (hf : ContDiffOn ℝ 1 f U) :
    (∫ x, ‖classicalGradient f x‖ ^ 2 ∂Q.μ) =
      ∑ i, ∫ x, partialD f i x ^ 2 ∂Q.μ := by
  have he (x : X) : ‖classicalGradient f x‖ ^ 2 = ∑ i, partialD f i x ^ 2 :=
    EuclideanSpace.real_norm_sq_eq _
  simp_rw [he]
  exact integral_finsetSum _ fun i _ =>
    (((partial_cont ho hf i).mono hu).pow 2).integrableOn_compact Q.compact

theorem difference_estimate (ho : IsOpen U) (hu : Q.closed ⊆ U) (hf : ContDiffOn ℝ 1 f U) :
    (∫ z, diff f z ∂Q.μ.prod Q.μ) ≤
      Q.side^3 * (3 * Q.side^2 * ∫ x, ‖classicalGradient f x‖ ^ 2 ∂Q.μ) := by
  let G (i : Fin 3) (x : X) := (partialD f i x)^2
  let H (i : Fin 3) (z : X × X) := ∫ t, G i (line i z t) ∂Q.ν i
  have hc (i) : ContinuousOn (G i) Q.closed := ((partial_cont ho hf i).mono hu).pow 2
  have hm (i) : Integrable (H i) (Q.μ.prod Q.μ) :=
    (Q.integrable_product i (hc i)).integral_prod_left
  have hsum : Integrable (fun z => ∑ i, H i z) (Q.μ.prod Q.μ) :=
    integrable_finsetSum _ fun i _ => hm i
  refine le_trans (b := ∫ z, 3 * (Q.side * ∑ i, H i z) ∂Q.μ.prod Q.μ)
    (integral_mono_ae (Q.diff_mem (hf.continuousOn.mono hu))
      ((hsum.const_mul _).const_mul _) ?_) ?_
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae Q.ae_mem,
      Measure.quasiMeasurePreserving_snd.ae Q.ae_mem] with z hx hy
    have he := telescoping (fun k => f (path k z))
    rw [path_start,path_finish] at he
    rw [Finset.mul_sum]
    exact he.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
      fun i _ => Q.line_bound ho hu hf (z := z) ⟨hx,hy⟩ i) (by norm_num))
  · have he (i) : (∫ z, H i z ∂Q.μ.prod Q.μ) = Q.side * (Q.side^3 * ∫ x, G i x ∂Q.μ) :=
      Q.integrate_lines i (hc i)
    rw [integral_const_mul,integral_const_mul,integral_finsetSum _ (fun i _ => hm i),
      Q.gradient_formula ho hu hf]
    simp_rw [he,← Finset.mul_sum]
    unfold G
    exact le_of_eq (by ring)

theorem variance (ho : IsOpen U) (hu : Q.closed ⊆ U) (hf : ContDiffOn ℝ 1 f U) :
    (∫ x, (f x - Q.mean f)^2 ∂Q.μ) ≤
       3 * Q.side^2 * ∫ x, ‖classicalGradient f x‖ ^ 2 ∂Q.μ :=
  le_of_mul_le_mul_left ((Q.mean_estimate (hf.continuousOn.mono hu)).trans
    (Q.difference_estimate ho hu hf)) (pow_pos Q.pos _)

end Curvature.Green.Capacity.Cube
