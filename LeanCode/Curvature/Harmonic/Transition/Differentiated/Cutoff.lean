import Curvature.Harmonic.Transition.Differentiated.Bounds
import Curvature.Harmonic.Transition.Identities

/-!
# Cutoff products in the differentiated equation

For `st:fd019-2:atlas`, terms where at least one derivative hits the
cutoff are small in L². A coefficient derivative times a localized
derivative is estimated by splitting off the derivative of the cutoff.
-/

open Filter MeasureTheory Metric Set Finset
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Transition

open FixedChart (MetricField Strong measure)
open RicciCoordinates (part)
open Absorption (cost cost_nonneg)

variable {ι : Type*} [Fintype ι] {u : ι → ℕ → Scalar} {U V : Set X} {c : X} {R : ℝ}
    {φ : Scalar} {f g w : ℕ → Scalar} {A : ℕ → MetricField} {B : MetricField}

namespace Differentiated

open Extension.Ball.Density (memLp_ball_of_continuous H_apply H_smul)
open Sobolev (axis)

private theorem partial_mul {v : Scalar} {x : X} (hφ : ContDiffAt ℝ ∞ φ x)
    (hv : ContDiffAt ℝ ∞ v x) (i : Fin 3) :
    part i (φ * v) x = φ x * part i v x + part i φ x * v x := by
  rw [part, fderiv_mul (hφ.differentiableAt (by simp)) (hv.differentiableAt (by simp))]
  simp only [add_apply,smul_apply,smul_eq_mul,part]
  ring

private theorem product {v : Scalar} {x : X} (a : MetricField)
    (hφ : ContDiffAt ℝ ∞ φ x) (hv : ContDiffAt ℝ ∞ v x) :
    principal a (φ * v) x = φ x * principal a v x +
      ∑ i, ∑ j, a x i j * (part i φ x * part j v x +
        part j φ x * part i v x + part i (part j φ) x * v x) := by
  have he (f : Scalar) (h : ContDiffAt ℝ ∞ f x) (i j : Fin 3) :
      part i (part j f) x = Extension.Ball.Density.H f x (axis i) (axis j) :=
    H_apply h _ _
  simp only [principal,Finset.mul_sum,← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [he (φ * v) (hφ.mul hv), he _ hφ, he _ hv]
  change a x i j * Extension.Ball.Density.H (φ • v) x (axis i) (axis j) = _
  rw [H_smul hφ hv]
  simp only [smul_eq_mul,part,RicciCoordinates.axis,Sobolev.axis]
  ring

theorem smooth_cutoff (hφ : ContDiff ℝ ∞ φ) (i : Fin 3) : ContDiff ℝ ∞ (part i φ) :=
  (hφ.fderiv_right (by simp : (∞:ℕ∞ω) + 1 ≤ (∞:ℕ∞ω))).clm_apply contDiff_const

theorem cutoff_zero {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hφ : ContDiff ℝ ∞ φ) (hf : Strong (measure c R) p f 0) :
    Strong (measure c R) p (fun n x => φ x * f n x) 0 := by
  have hm := memLp_ball_of_continuous hφ.continuous ⊤ c R
  have hh : Strong (measure c R) ⊤ (fun _ => φ) φ :=
    ⟨fun _ => hm,hm,by simp⟩
  simpa only [Pi.zero_apply,mul_zero] using! (hh.mul (r := p) hf)

theorem multiply_zero {F : Scalar} (hf : Strong (measure c R) ⊤ f F)
    (hg : Strong (measure c R) 2 g 0) :
    Strong (measure c R) 2 (fun n x => f n x * g n x) 0 := by
  simpa only [Pi.zero_apply,mul_zero] using! (hf.mul (r := 2) hg)

private theorem add_zero_strong (hf : Strong (measure c R) 2 f 0)
    (hg : Strong (measure c R) 2 g 0) :
    Strong (measure c R) 2 (fun n x => f n x + g n x) 0 := by
  simpa only [Pi.zero_apply,add_zero] using! hf.add hg

/-- Only the term with both Hessian derivatives on the unknown still
requires an estimate once the lower derivatives are small. -/
theorem cutoff_principal (hc : Metric.closedBall c R ⊆ U)
    (hw : ∀ n, ContDiffOn ℝ ∞ (w n) U) (hA : InverseConvergence U A B)
    (hφ : ContDiff ℝ ∞ φ) (h₀ : Strong (measure c R) 2 w 0)
    (h₁ : ∀ i, Strong (measure c R) 2 (fun n => part i (w n)) 0)
    (hp : Controlled (ball c R) u (fun n x => φ x * principal (A n) (w n) x)) :
    Controlled (ball c R) u (fun n => principal (A n) (φ * w n)) := by
  have hi := ball_subset_closedBall.trans hc
  have hμ := Measure.restrict_mono_set (volume : Measure X) hi
  have h (i j : Fin 3) := multiply_zero ((hA.entry i j).mono_measure hμ)
    (add_zero_strong (add_zero_strong
      (cutoff_zero (smooth_cutoff hφ i) (h₁ j))
      (cutoff_zero (smooth_cutoff hφ j) (h₁ i)))
      (cutoff_zero (smooth_cutoff (smooth_cutoff hφ j) i) h₀))
  have he : Controlled (ball c R) u (fun n x => ∑ i, ∑ j,
      A n x i j * (part i φ x * part j (w n) x + part j φ x * part i (w n) x +
        part i (part j φ) x * w n x)) :=
    Controlled.sum fun i => Controlled.sum fun j => Controlled.small (h i j)
  exact (hp.add he).congr isOpen_ball fun n _ hx =>
    (product (A n) hφ.contDiffAt ((hw n).contDiffAt (hA.isOpen.mem_nhds (hi hx)))).symm

theorem localized_mem {p : ℝ≥0∞} {v : Scalar}
    (hc : Metric.closedBall c R ⊆ U) (hv : ContinuousOn v U) :
    MemLp v p (measure c R) := by
  letI : IsFiniteMeasure (measure c R) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨C,hC⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn (hv.mono hc)
  exact MemLp.of_bound ((hv.mono (ball_subset_closedBall.trans hc)).aestronglyMeasurable
    measurableSet_ball) C ((ae_restrict_mem measurableSet_ball).mono
      fun x hx => hC x (ball_subset_closedBall hx))

/-- The factor φ Dᵢw is Dᵢ(φw) minus (Dᵢφ)w. The latter is small in
L³ and the coefficient derivative is bounded in L⁶. -/
theorem first_product {F : Scalar} (ho : IsOpen U) (hc : Metric.closedBall c R ⊆ U)
    (hw : ∀ n, ContDiffOn ℝ ∞ (w n) U) (hφ : ContDiff ℝ ∞ φ)
    (hf : Strong (measure c R) 6 f F) (ht : Strong (measure c R) 3 w 0)
    (j : ι) (hj : ∀ n, u j n = φ * w n) (i : Fin 3) :
    Controlled (ball c R) u (fun n x => φ x * (f n x * part i (w n) x)) := by
  haveI : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩
  haveI : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  haveI : ENNReal.HolderTriple 6 3 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp
    rw [ENNReal.toReal_add (by simp) (by simp)]
    norm_num⟩
  have hh : Strong (measure c R) 2 (fun n x => f n x * (part i φ x * w n x)) 0 := by
    simpa only [Pi.zero_apply,mul_zero] using!
      (hf.mul (r := 2) (cutoff_zero (smooth_cutoff hφ i) ht))
  have hm (n) : MemLp (part i (u j n)) 3 (measure c R) := by
    rw [hj]
    exact localized_mem hc (smooth_part ho (hφ.contDiffOn.mul (hw n)) i).continuousOn
  refine ((Controlled.derivative hf j i hm).sub (Controlled.small hh)).congr isOpen_ball ?_
  intro n x hx
  rw [hj, partial_mul hφ.contDiffAt ((hw n).contDiffAt (ho.mem_nhds (hc (ball_subset_closedBall hx))))]
  ring

theorem second_product {F : Scalar} (hc : Metric.closedBall c R ⊆ U)
    (hw : ∀ n, ContDiffOn ℝ ∞ (w n) U) (hφ : ContDiff ℝ ∞ φ)
    (hf : Strong (measure c R) 2 f F) (j : ι) (hj : ∀ n, u j n = φ * w n) :
    Controlled (ball c R) u (fun n x => φ x * (f n x * w n x)) := by
  have hm (n) : MemLp (u j n) ⊤ (measure c R) := by
    rw [hj]
    exact localized_mem hc (hφ.continuous.continuousOn.mul (hw n).continuousOn)
  refine (Controlled.top hf j hm).congr isOpen_ball fun n x _ => ?_
  rw [hj,Pi.mul_apply]
  ring

end Differentiated
end Curvature.Harmonic.Transition
