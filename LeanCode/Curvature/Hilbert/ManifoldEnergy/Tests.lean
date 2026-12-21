import Curvature.Hilbert.Sections.Basic
import Curvature.Hilbert.EnergyGraph
import Curvature.Harmonic.Chart
import Curvature.Measure.Coarea.FoliationChart.Bounds
import Curvature.Measure.NormSubsequence

/-!
# Compact scalar tests and the metric differential

For `st:hilbert-a:identification`, represent the covector dφ by its
metric dual vector in a measurable orthonormal frame. Pairing with
an arbitrary tangent vector recovers the actual manifold differential.
-/

open Filter MeasureTheory Set Manifold IsManifold Bundle
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Hilbert.ManifoldEnergy
open Harmonic (X volumeMeasure)
open Sections (Frame)
local notation "I" => 𝓘(ℝ, X)
local notation "R" => 𝓘(ℝ, ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M]

def tests (M : Type*) [TopologicalSpace M] [ChartedSpace X M] : Submodule ℝ (M → ℝ) where
  carrier := {t | ContMDiff I R ∞ t ∧ HasCompactSupport t}
  zero_mem' := ⟨contMDiff_const, HasCompactSupport.zero⟩
  add_mem' := by
    intro a b h h'
    exact ⟨h.1.add h'.1, h.2.add h'.2⟩
  smul_mem' := by
    intro c u h
    exact ⟨(contMDiff_const (c := c)).mul h.1,h.2.comp_left (g := fun r => c*r) (mul_zero c)⟩

theorem smooth (t : tests M) : ContMDiff I R ∞ t.val := t.property.1
theorem compact (t : tests M) : HasCompactSupport t.val := t.property.2

variable [IsManifold I ∞ M] {g : BilinearField I M} (hg : IsRiemannian I g)
local notation "T" => (fun x : M => TangentSpace I x)

abbrev Ortho (hg : IsRiemannian I g) :=
  letI : RiemannianBundle T := hg.tangentMetric
  Frame X T 3

variable (U : Ortho hg)

/-- The cotangent pairing in these coordinates. -/
def evaluate (p : M) (z : X) : TangentSpace I p →L[ℝ] ℝ :=
  letI : RiemannianBundle T := hg.tangentMetric
  g p ((U.iso p).symm z)

/-- The gradient is taken with the prescribed Riemannian metric. -/
def d (t : M → ℝ) (p : M) : X :=
  letI : RiemannianBundle T := hg.tangentMetric
  U.iso p (gradient I g t p)

theorem evaluate_d (t : M → ℝ) (p : M) (v : TangentSpace I p) :
    evaluate hg U p (d hg U t p) v = mvfderiv I t p v := by
  letI : RiemannianBundle T := hg.tangentMetric
  rw [evaluate,d,LinearIsometryEquiv.symm_apply_apply]
  exact hg.gradient_pairing t p v

theorem evaluate_sub (p : M) (z z' : X) :
    evaluate hg U p (z-z') = evaluate hg U p z - evaluate hg U p z' := by
  letI : RiemannianBundle T := hg.tangentMetric
  simp only [evaluate,map_sub]

theorem evaluate_injective (p : M) : Function.Injective (evaluate hg U p) := by
  letI : RiemannianBundle T := hg.tangentMetric
  exact (hg.nondegenerate p).comp (U.iso p).symm.injective

theorem evaluate_bound (p : M) (z : X) (v : TangentSpace I p) :
    ‖evaluate hg U p z v‖ ≤ ‖z‖ * Real.sqrt (g p v v) := by
  letI : RiemannianBundle T := hg.tangentMetric
  have he (w : TangentSpace I p) : g p w v = ⟪w,v⟫ := by
    rw [← hg.bundleMetric_inner]
    rfl
  rw [← hg.tangent_norm, evaluate, he, Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

theorem d_zero {t : M → ℝ} {x : M} (hx : x ∉ tsupport t) : d hg U t x = 0 := by
  letI : RiemannianBundle T := hg.tangentMetric
  have he := notMem_tsupport_iff_eventuallyEq.mp hx
  have hz : mvfderiv I t x = 0 :=
    (he.mfderiv_eq («I» := I) (I' := R)).trans (mvfderiv_const («I» := I) (0:ℝ))
  rw [d, gradient, hz, map_zero, map_zero]

theorem d_comp (t : tests M) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (x : M) :
    d hg U (ψ ∘ t.val) x = deriv ψ (t.val x) • d hg U t.val x := by
  letI : RiemannianBundle T := hg.tangentMetric
  have hd : mvfderiv I (ψ ∘ t.val) x =
      deriv ψ (t.val x) • mvfderiv I t.val x := by
    have hc := mfderiv_comp x (hψ.contMDiff.mdifferentiable (by simp) (t.val x))
      ((smooth t).mdifferentiable (by simp) x)
    rw [mfderiv_eq_fderiv] at hc
    ext v
    exact (DFunLike.congr_fun hc v).trans (by
      change fderiv ℝ ψ (t.val x) (mvfderiv I t.val x v) =
        deriv ψ (t.val x) * mvfderiv I t.val x v
      exact fderiv_eq_deriv_mul)
  rw [d,gradient,hd,map_smul,map_smul]
  rfl

def differential : tests M →ₗ[ℝ] (M → X) where
  toFun t := d hg U t.val
  map_add' t t' := by
    letI : RiemannianBundle T := hg.tangentMetric
    funext x
    change d hg U (t.val + t'.val) x = d hg U t.val x + d hg U t'.val x
    rw [d,gradient,mvfderiv_add ((smooth t).mdifferentiable (by simp) x)
      ((smooth t').mdifferentiable (by simp) x),map_add,map_add]
    rfl
  map_smul' c t := by
    funext x
    have he := d_comp hg U t (ψ := fun r => c*r) (contDiff_const.mul contDiff_id) x
    rw [show deriv (fun r : ℝ => c*r) (t.val x) = c by
      simp] at he
    exact he

end Curvature.Hilbert.ManifoldEnergy
