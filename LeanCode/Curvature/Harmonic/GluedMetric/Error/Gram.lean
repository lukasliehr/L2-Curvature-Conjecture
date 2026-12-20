import Curvature.Harmonic.GluedMetric.Error.Jacobian

/-!
# Products in the glued metric error

For `st:fd019-3:glued-metric`, the Gram matrix of the derivative
converges through order two. Both cross terms in the second derivative
use the uniform convergence of the first Jacobian derivatives. The
two remaining terms use L² for the twice differentiated Jacobian.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.GluedMetric

open Extension.Ball.Density
open FixedChart (MetricField Strong Grad)
open MetricChange (jac smooth_jac)
open Approximation (euclideanMetric)
open RicciCoordinates (Mat)
open Sobolev (axis)
open Transition (strong_of_eqOn)

variable {U : Set X} {p q r : ℝ≥0∞}
    {A B : ℕ → MetricField} {a b : MetricField} {x : X}

theorem gram_product [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    [ENNReal.HolderTriple p q r] (ha : Strong (volume.restrict U) p A a)
    (hb : Strong (volume.restrict U) q B b) :
    Strong (volume.restrict U) r (fun n x => (A n x)ᵀ * B n x) (fun x => (a x)ᵀ * b x) := by
  refine Strong.matrix fun i j => ?_
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  exact Strong.sum fun k => (ha.entry k i).mul (hb.entry k j)

theorem gram₁ {v : X → X} (hv : ContDiffAt ℝ ∞ (jac v) x) (i : Fin 3) :
    (D₁ (jac v) x i)ᵀ * jac v x + (jac v x)ᵀ * D₁ (jac v) x i =
      D₁ (euclideanMetric v) x i := by
  rw [show euclideanMetric v = fun y => (jac v y)ᵀ * jac v y from
    funext (MetricChange.euclideanMetric_eq v)]
  change _ = fderiv ℝ (fun y => (jac v y)ᵀ * jac v y) x (axis i)
  have ht : ContDiffAt ℝ ∞ (fun y => (jac v y)ᵀ) x :=
    MetricChange.transpose.contDiff.contDiffAt.comp x hv
  rw [MetricChange.fderiv_mul ht hv,MetricChange.fderiv_transpose hv]
  rfl

theorem gram₂ {v : X → X} (hv : ContDiffAt ℝ ∞ (jac v) x) (i j : Fin 3) :
    (D₂ (jac v) x i j)ᵀ * jac v x + (D₁ (jac v) x j)ᵀ * D₁ (jac v) x i +
      (D₁ (jac v) x i)ᵀ * D₁ (jac v) x j + (jac v x)ᵀ * D₂ (jac v) x i j =
      D₂ (euclideanMetric v) x i j := by
  rw [show euclideanMetric v = fun y => (jac v y)ᵀ * jac v y from
    funext (MetricChange.euclideanMetric_eq v)]
  change _ = H (fun y => (jac v y)ᵀ * jac v y) x (axis i) (axis j)
  have ht : ContDiffAt ℝ ∞ (fun y => (jac v y)ᵀ) x :=
    MetricChange.transpose.contDiff.contDiffAt.comp x hv
  rw [MetricChange.second_mul ht hv, MetricChange.second_transpose hv,
    MetricChange.fderiv_transpose hv, MetricChange.fderiv_transpose hv]
  rfl

theorem smooth_gram {v : X → X} (ho : IsOpen U) (hv : ContDiffOn ℝ ∞ v U) :
    ContDiffOn ℝ ∞ (euclideanMetric v) U := by
  rw [show euclideanMetric v = fun y => (jac v y)ᵀ * jac v y from
    funext (MetricChange.euclideanMetric_eq v)]
  have hj := smooth_jac ho hv
  exact (MetricChange.transpose.contDiff.comp_contDiffOn hj).mul hj

theorem gram_limit {f : ℕ → X → X} {u : X → X}
    (ho : IsOpen U) (hvol : volume U < ⊤)
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) U) (hu : ContDiffOn ℝ ∞ u U)
    (h : FieldLimit U ⊤ (fun n => jac (f n)) (jac u)) :
    FieldLimit U 2 (fun n => euclideanMetric (f n)) (euclideanMetric u) := by
  letI : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hvol.ne
  have h₁ (i : Fin 3) : Strong (volume.restrict U) ⊤ (fun n x => D₁ (jac (f n)) x i)
      (fun x => D₁ (jac u) x i) :=
    h.first.comp (PiLp.proj 2 (fun _ : Fin 3 => Mat 3) i)
  have h₂ (i j : Fin 3) : Strong (volume.restrict U) 2 (fun n x => D₂ (jac (f n)) x i j)
      (fun x => D₂ (jac u) x i j) :=
    (h.second.comp (PiLp.proj 2 (fun _ : Fin 3 => Grad) i)).comp
      (PiLp.proj 2 (fun _ : Fin 3 => Mat 3) j)
  have h₁' (i) := (h₁ i).mono_exponent (le_top : (2:ℝ≥0∞) ≤ ⊤) (by norm_num)
  have hJ (n) (x) (hx : x ∈ U) := (smooth_jac ho (hf n)).contDiffAt (ho.mem_nhds hx)
  have hL (x) (hx : x ∈ U) := (smooth_jac ho hu).contDiffAt (ho.mem_nhds hx)
  constructor
  · exact strong_of_eqOn (gram_product h.value h.value) ho
      (fun n x _ => (MetricChange.euclideanMetric_eq (f n) x).symm)
      (fun x _ => (MetricChange.euclideanMetric_eq u x).symm)
  · refine row_strong fun i => ?_
    exact strong_of_eqOn
      ((gram_product (r := 2) (h₁' i) h.value).add (gram_product h.value (h₁' i))) ho
      (fun n x hx => gram₁ (hJ n x hx) i) (fun x hx => gram₁ (hL x hx) i)
  · refine row_strong fun i => row_strong fun j => ?_
    have h₀ := gram_product (r := 2) (h₂ i j) h.value
    have hm := (h₀.add (gram_product (h₁ j) (h₁' i))).add (gram_product (h₁ i) (h₁' j))
    exact strong_of_eqOn (hm.add (gram_product h.value (h₂ i j))) ho
      (fun n x hx => gram₂ (hJ n x hx) i j) (fun x hx => gram₂ (hL x hx) i j)

end Curvature.Harmonic.GluedMetric
