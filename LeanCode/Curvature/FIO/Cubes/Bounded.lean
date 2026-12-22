import Curvature.FIO.Cubes.Gram
import Curvature.FIO.CubeKernel
import Curvature.FIO.Oscillation.Continuity
import Curvature.FIO.Spectral.Density
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Bounded extension from the frequency subspace

Lemma 26.5 (`fio:cubes`). The subspace contains the dense smooth
punctured core. For one integrable Gram majorant the extension is
bounded uniformly over signs and scales. In particular the infinite
scale uses the same constant.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real RealInnerProductSpace ContDiff Topology ComplexConjugate
noncomputable section

namespace Curvature.FIO.Cubes

open Initial.Bounds (D)
open Initial.Differentiate (normalization)
open Initial.PhaseExponential (e)
open Fourier.Normalization (representative)
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

theorem domain_dense : DenseRange D.subtype := by
  intro f
  refine closure_mono ?_ (Spectral.entry_dense f)
  rintro _ ⟨g,rfl⟩
  exact ⟨Initial.Bounds.tests g,rfl⟩

theorem close_lower {M : Scalar →L[ℂ] Scalar} {c : ℝ}
    (h : ∀ f : D, c * ‖f.val‖ ≤ ‖M f.val‖) (f : Scalar) :
    c * ‖f‖ ≤ ‖M f‖ := by
  exact domain_dense.induction_on f
    (isClosed_le (continuous_const.mul continuous_norm) M.continuous.norm) h

end Curvature.FIO.Cubes

namespace Curvature.FIO.Branch.Data

open Initial.Bounds (D)
open Initial.Differentiate (normalization)
open Initial.PhaseExponential (e)
open Fourier.Normalization (representative)
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable (d : Data) (σ : Sign) (N : Scale)

def extension : Scalar →L[ℂ] Scalar := (d.regularized σ N).extendOfNorm D.subtype

theorem bound_by_weight {χ : X → ℝ} (hc : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ)
    (he : ∀ x ∈ d.K, χ x = 1) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ ξ ζ, ‖d.gram χ σ N ξ ζ‖ ≤ CubeKernel.weight C (ξ-ζ)) (f : D) :
    ‖d.regularized σ N f‖ ≤ √(1 + ∫ v, CubeKernel.weight C v) * ‖f.val‖ := by
  have hm : Measurable (Function.uncurry (d.gram χ σ N)) := d.gram_measurable χ hc hk σ N
  have hi := CubeKernel.norm_integral_le hm (CubeKernel.weight_measurable C)
    (CubeKernel.weight_nonneg hC) (CubeKernel.weight_integrable C) hb f.val
  have hh := (Complex.re_le_norm _).trans hi
  have hz : 0 ≤ ∫ v, CubeKernel.weight C v :=
    integral_nonneg (CubeKernel.weight_nonneg hC)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),d.gram_identity σ N χ hc.continuous hk he,
    add_mul,one_mul]
  exact add_le_add le_rfl hh

theorem extend_eq_of_bound {c : ℝ} (hb : ∀ f : D, ‖d.regularized σ N f‖ ≤ c * ‖f.val‖)
    (f : D) : d.extension σ N f.val = d.regularized σ N f :=
  LinearMap.extendOfNorm_eq Cubes.domain_dense ⟨c,hb⟩ f

theorem extend_norm_of_bound {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ f : D, ‖d.regularized σ N f‖ ≤ c * ‖f.val‖) :
    ‖d.extension σ N‖ ≤ c :=
  LinearMap.opNorm_extendOfNorm_le Cubes.domain_dense hc hb

theorem extension_unique (M : Scalar →L[ℂ] Scalar)
    (hM : ∀ f : D, ⇑(M f.val) =ᵐ[volume] d.M σ N f) :
    M = d.extension σ N := by
  have hm (f : D) : M f.val = d.regularized σ N f :=
    Lp.ext ((hM f).trans (d.regularized_ae σ N f).symm)
  exact (LinearMap.extendOfNorm_unique (f := d.regularized σ N) Cubes.domain_dense
    ‖M‖ (fun f => (congrArg norm (hm f).symm).trans_le (M.le_opNorm f.val)) M (LinearMap.ext hm)).symm

end Curvature.FIO.Branch.Data
