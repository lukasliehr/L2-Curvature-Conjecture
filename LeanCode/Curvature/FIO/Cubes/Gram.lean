import Curvature.FIO.Cubes.Comparison
import Curvature.FIO.CubeKernel.Basic
import Curvature.FIO.Branch.Integral
import Curvature.FIO.Oscillation.Kernel

/-!
# The scalar Gram identity on bounded frequencies

Lemma 26.5 (`fio:cubes`). The output differs from the flat inverse
by a continuous compactly supported function. This gives an L² class
before using the Gram estimate or extending the map.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real RealInnerProductSpace ContDiff Topology ComplexConjugate
noncomputable section

namespace Curvature.FIO.Branch.Data

open Initial.Bounds (D)
open Initial.Differentiate (normalization)
open Initial.PhaseExponential (e)
open Fourier.Normalization (representative)
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable (d : Data) (σ : Sign) (N : Scale)

theorem M_phase (f : D) : d.M σ N f = Cubes.phase (d.Φ σ N) f :=
  funext (d.M_apply σ N f)

theorem M_mem (f : D) : MemLp (d.M σ N f) 2 := by
  rw [M_phase]
  exact Cubes.phase_mem d.compact (fun _ hx => d.Φ_exterior σ N hx) f
    ((d.M_phase σ N f) ▸ d.M_continuous σ N f)

def regularized : D →ₗ[ℂ] Scalar where
  toFun f := (d.M_mem σ N f).toLp _
  map_add' f g := by
    refine Lp.ext (((d.M_mem σ N (f+g)).coeFn_toLp).trans ?_)
    rw [map_add]
    exact (((d.M_mem σ N f).coeFn_toLp.add
      (d.M_mem σ N g).coeFn_toLp).symm.trans (Lp.coeFn_add _ _).symm)
  map_smul' c f := by
    refine Lp.ext (((d.M_mem σ N (c • f)).coeFn_toLp).trans ?_)
    rw [map_smul]
    exact ((d.M_mem σ N f).coeFn_toLp.const_smul c).symm.trans (Lp.coeFn_smul _ _).symm

theorem regularized_ae (f : D) : ⇑(d.regularized σ N f) =ᵐ[volume] d.M σ N f :=
  (d.M_mem σ N f).coeFn_toLp

private theorem kernel_sub (χ : X → ℝ) (hc : Continuous χ) (hk : HasCompactSupport χ)
    (ξ ζ : X) (hξ : ξ ≠ 0) (hζ : ζ ≠ 0) :
    d.gram χ σ N ξ ζ = Cubes.kernel (d.Φ σ N) χ ξ ζ - Cubes.kernel Cubes.flat χ ξ ζ := by
  have he : Continuous e := continuous_iff_continuousAt.mpr fun t =>
    (Initial.PhaseExponential.derivative t).continuousAt
  have hm {Y : X → ℝ} (hy : Continuous Y) :
      Integrable (fun x => (χ x : ℂ) * e (Y x)) :=
    ((Complex.continuous_ofReal.comp hc).mul (he.comp hy)).integrable_of_hasCompactSupport
      ((hk.comp_left (show Complex.ofReal 0 = 0 from rfl)).mul_right)
  have h₁ := hm ((d.smooth_x σ N ξ).continuous.sub (d.smooth_x σ N ζ).continuous)
  have h₂ := hm (continuous_id.inner (continuous_const (y := ξ-ζ)))
  rw [gram_eq d χ σ N hξ hζ,Cubes.kernel,Cubes.kernel]
  simp only [Cubes.flat,← inner_sub_right,mul_sub]
  simp only [Pi.sub_apply,id_eq] at h₁ h₂
  rw [integral_sub h₁ h₂,mul_sub]

theorem gram_identity (χ : X → ℝ) (hc : Continuous χ) (hk : HasCompactSupport χ)
    (he : ∀ x ∈ d.K, χ x = 1) (f : D) :
    ‖d.regularized σ N f‖ ^ 2 = ‖f.val‖ ^ 2 +
      (∫ p : X × X, CubeKernel.integrand (d.gram χ σ N) f.val p).re := by
  refine Cubes.kernel_difference (Φ := d.Φ σ N) (d.measurable_Φ σ N) hc hk
    (d.gram χ σ N) (d.kernel_sub σ N χ hc hk) ?_ f _ ?_ ?_
  · intro x
    by_cases h : x ∈ d.K
    · exact Or.inl (he x h)
    · exact Or.inr (d.Φ_exterior σ N h)
  · rw [← M_phase]
    exact d.regularized_ae σ N f
  · rw [← M_phase]
    exact d.M_continuous σ N f

end Curvature.FIO.Branch.Data
