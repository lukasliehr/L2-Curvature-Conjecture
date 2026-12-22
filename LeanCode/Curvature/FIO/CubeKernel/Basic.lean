import Curvature.FIO.Coupled.Fourier
import Curvature.Sobolev.Seminorm
import Mathlib.MeasureTheory.Group.Prod

/-!
# Translation-invariant majorants for Gram kernels

Lemma `fio:cubes`. On the Borel product of frequency spaces,
the two translated square integrals have the same mass. They
are integrable on the full product, with no restriction on
the frequency support of the input.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.FIO.CubeKernel
open Sobolev (l2_sq_integrable l2_norm_sq)

def integrand (G : X → X → ℂ) (f : Scalar) (p : X × X) :=
  G p.1 p.2 * f p.1 * star (f p.2)

variable {G : X → X → ℂ} {H : X → ℝ}

theorem integrand_measurable (hG : Measurable (Function.uncurry G)) (f : Scalar) :
    Measurable (integrand G f) := by
  have hf := (Lp.stronglyMeasurable f).measurable
  exact (hG.mul (hf.comp measurable_fst)).mul (continuous_star.measurable.comp (hf.comp measurable_snd))

theorem norm_integrand (G : X → X → ℂ) (f : Scalar) (p : X × X) :
    ‖integrand G f p‖ = ‖G p.1 p.2‖ * ‖f p.1‖ * ‖f p.2‖ := by
  rw [integrand,norm_mul,norm_mul,norm_star]

def row (H : X → ℝ) (f : Scalar) (p : X × X) := H (p.1-p.2) * ‖f p.1‖^2
def column (H : X → ℝ) (f : Scalar) (p : X × X) := H (p.1-p.2) * ‖f p.2‖^2

theorem row_integrable (hI : Integrable H) (f : Scalar) : Integrable (row H f) := by
  have hN := (Measure.measurePreserving_neg (volume : Measure X)).integrable_comp_of_integrable hI
  have he := (measurePreserving_prod_sub volume volume).integrable_comp_of_integrable
    ((l2_sq_integrable f).mul_prod hN)
  refine he.congr (.of_forall fun p => ?_)
  change ‖f p.1‖^2 * H (-(p.2-p.1)) = H (p.1-p.2) * ‖f p.1‖^2
  rw [neg_sub,mul_comm]

theorem column_integrable (hI : Integrable H) (f : Scalar) : Integrable (column H f) :=
  (measurePreserving_sub_prod volume volume).integrable_comp_of_integrable
    (hI.mul_prod (l2_sq_integrable f))

theorem row_integral (hI : Integrable H) (f : Scalar) :
    (∫ p, row H f p) = (∫ v, H v) * ‖f‖^2 := by
  rw [Measure.volume_eq_prod,integral_prod _ (row_integrable hI f)]
  simp_rw [row,integral_mul_const,integral_sub_left_eq_self]
  rw [integral_const_mul,l2_norm_sq]

theorem column_integral (hI : Integrable H) (f : Scalar) :
    (∫ p, column H f p) = (∫ v, H v) * ‖f‖^2 := by
  rw [Measure.volume_eq_prod,integral_prod_symm _ (column_integrable hI f)]
  simp_rw [column,integral_mul_const,integral_sub_right_eq_self]
  rw [integral_const_mul,l2_norm_sq]

def majorant (H : X → ℝ) (f : Scalar) (p : X × X) :=
  (row H f p + column H f p) / 2

theorem majorant_integrable (hI : Integrable H) (f : Scalar) :
    Integrable (majorant H f) :=
  ((row_integrable hI f).add (column_integrable hI f)).div_const 2

theorem majorant_integral (hI : Integrable H) (f : Scalar) :
    (∫ p, majorant H f p) = (∫ v, H v) * ‖f‖^2 := by
  unfold majorant
  rw [integral_div,integral_add (row_integrable hI f) (column_integrable hI f),
    row_integral hI,column_integral hI]
  ring

theorem majorant_le (hn : ∀ v, 0 ≤ H v) (f : Scalar) (p : X × X) :
    H (p.1-p.2) * ‖f p.1‖ * ‖f p.2‖ ≤ majorant H f p := by
  unfold majorant row column
  nlinarith only [mul_nonneg (hn (p.1-p.2)) (sq_nonneg (‖f p.1‖ - ‖f p.2‖))]

end Curvature.FIO.CubeKernel
