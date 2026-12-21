import Curvature.Heat.FormDomain
import Curvature.Heat.WeakGradient.Rows

/-!
# Tests selecting a single coordinate derivative

Lemma 22.11(5) (`st:heat-a:form-domain`). The metric and density in a
test one-form cancel the inverse metric and area measure. This works
against every L² class in the derivative target.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Heat.Plane.BundleData

variable (B : BundleData) {c : ℝ} (P : Comparable c)

/-- A single coordinate component of the smooth derivative. -/
def testRow (s : B.tests) (i : Fin 2) : B.tests :=
  ⟨fun x => B.cov s.val x i,(B.testDeriv s).property i⟩

/-- Convert the designated coordinate vector into a test covector
using the base metric, with the density included. -/
def column (s : B.tests) (i : Fin 2) : B.formTests := by
  let a (j : Fin 2) (x : X) := (P.ρ x)⁻¹ * P.matrix x j i
  have ha (j : Fin 2) : ContDiff ℝ ∞ (a j) :=
    (P.density_smooth.inv fun x => (P.density_pos x).ne').mul (P.matrix_smooth j i)
  exact ⟨(fun x j => (a j x : ℂ) • s.val x),fun j => B.test_weight (ha j) s.property⟩

def inverseWeight (s : B.tests) : B.tests :=
  ⟨B.weight (fun x => (P.ρ x)⁻¹) s.val,
    B.test_weight (P.density_smooth.inv fun x => (P.density_pos x).ne') s.property⟩

theorem inverseWeight_pair (s : B.tests) (F : B.H P) :
    ⟪B.testClass P (B.inverseWeight P s),F⟫_ℂ =
      ∫ x, ⟪B.coords.encode s.val x,F x⟫_ℂ := by
  rw [L2.inner_def,← P.integral_inv_density]
  apply integral_congr_ae
  filter_upwards [B.testClassLp_ae P 2 (B.inverseWeight P s)] with x hx
  change B.testClass P (B.inverseWeight P s) x = _ at hx
  rw [hx,B.encode,B.encode]
  change ⟪B.iso x ((((P.ρ x)⁻¹ : ℝ) : ℂ) • s.val x),F x⟫_ℂ = _
  rw [map_smul,inner_smul_left,Complex.conj_ofReal,Complex.real_smul]

theorem column_pair (s : B.tests) (i : Fin 2) (G : B.G P) :
    ⟪B.formTestClass P (B.column P s i),G⟫_ℂ =
      ∫ x, ⟪B.coords.encode s.val x,P.row G i x⟫_ℂ := by
  rw [L2.inner_def,← P.integral_inv_density]
  apply integral_congr_ae
  filter_upwards [B.formTestClassLp_ae P 2 (B.column P s i)] with x hx
  change B.formTestClass P (B.column P s i) x = _ at hx
  rw [hx,B.encode]
  change ⟪P.orthogonal x B.ModelC (fun j => B.iso x
    ((((P.ρ x)⁻¹ * P.matrix x j i : ℝ) : ℂ) • s.val x)),G x⟫_ℂ = _
  simp only [map_smul,P.row_pair,Comparable.row]

theorem testRow_ae (s : B.tests) (i : Fin 2) :
    P.row ((B.testGraph P).grad s) i =ᵐ[volume] B.coords.encode (B.testRow s i).val := by
  apply P.volume_ac.ae_le
  filter_upwards [B.formTestClassLp_ae P 2 (B.testDeriv s)] with x hx
  change (B.testGraph P).grad s x = _ at hx
  rw [Comparable.row,hx]
  change (P.orthogonal x B.ModelC).symm
    (P.orthogonal x B.ModelC (fun j => B.iso x (B.cov s.val x j))) i = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem column_test (t s : B.tests) (i : Fin 2) :
    ⟪B.formTestClass P (B.column P t i),(B.testGraph P).grad s⟫_ℂ =
      ∫ x, ⟪t.val x,B.cov s.val x i⟫_ℂ := by
  rw [B.column_pair]
  apply integral_congr_ae
  filter_upwards [B.testRow_ae P s i] with x hx
  rw [hx,B.encode,B.encode,LinearIsometryEquiv.inner_map_map]
  rfl

theorem inverseWeight_test (t s : B.tests) :
    ⟪B.testClass P (B.inverseWeight P t),B.testClass P s⟫_ℂ =
      ∫ x, ⟪t.val x,s.val x⟫_ℂ := by
  rw [B.inverseWeight_pair]
  apply integral_congr_ae
  filter_upwards [P.volume_ac.ae_le (B.testClassLp_ae P 2 s)] with x hx
  change B.testClass P s x = _ at hx
  rw [hx,B.encode,B.encode,LinearIsometryEquiv.inner_map_map]

include P in
theorem component_mem (t : B.tests) {f : X → B.ModelC} (hf : MemLp f 2 volume) :
    MemLp (fun x => ⟪B.coords.encode t.val x,f x⟫_ℂ) 2 volume := by
  have hh : HasCompactSupport (fun x => ‖t.val x‖) := by
    obtain ⟨K,hK,h⟩ := t.property.2
    exact HasCompactSupport.of_support_subset_isCompact hK fun x hx =>
      by_contra fun hn => hx (by simp [h x hn])
  obtain ⟨C,hC⟩ := hh.exists_bound_of_continuous (B.norm_continuous t.property.1)
  have hc := (B.test_mem P 2 t).1.aestronglyMeasurable (μ := volume)
  refine hf.of_le_mul (c := C) (hc.inner hf.1) (.of_forall fun x => ?_)
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  simpa only [B.encode,LinearIsometryEquiv.norm_map,Real.norm_of_nonneg (norm_nonneg _)]
    using hC x

end Curvature.Heat.Plane.BundleData
