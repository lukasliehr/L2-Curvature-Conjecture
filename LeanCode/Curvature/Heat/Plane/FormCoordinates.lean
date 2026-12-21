import Curvature.Heat.Plane.MetricConnection
import Curvature.Heat.Plane.Covectors
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Measurable and smooth coordinates of bundle-valued one-forms

Definition 22.10(2)–(3) (`st:heat-a:plane`). Transform the two cotangent
components smoothly before using the Borel orthonormal frame in the
output fibre. Each transformation and its inverse preserve the relevant
class of sections.
-/

open Filter MeasureTheory Set Bundle
open scoped ENNReal Bundle ContDiff Manifold Topology
noncomputable section

namespace Curvature.Heat.Plane.BundleData

variable (B : BundleData) {c : ℝ} (P : Comparable c)

/-- A matrix operates on the covector slot alone. -/
def change (A : X → Mat) (z : B.Form) : B.Form := fun x => transform (A x) (z x)

theorem change_mul (A C : X → Mat) (z : B.Form) :
    B.change A (B.change C z) = B.change (fun x => A x * C x) z :=
  funext fun _ => transform_mul _ _ _

theorem read_coframe (z : B.Form) : B.change P.read (B.change P.coframe z) = z := by
  rw [B.change_mul]
  funext x
  rw [change,P.read_coframe,transform_one]

theorem coframe_read (z : B.Form) : B.change P.coframe (B.change P.read z) = z := by
  rw [B.change_mul]
  funext x
  rw [change,P.coframe_read,transform_one]

theorem change_section (A : X → Mat) (z : B.Form) (i : Fin 2) :
    (fun x => B.change A z x i) =
      ∑ j, B.weight (fun x => A x i j) (fun x => z x j) := by
  funext x
  rw [Finset.sum_apply]
  rfl

theorem change_test {A : X → Mat} (h : ∀ i j, ContDiff ℝ ∞ fun x => A x i j)
    {z : B.Form} (hz : z ∈ B.formTests) : B.change A z ∈ B.formTests := by
  intro i
  rw [B.change_section]
  exact B.tests.sum_mem fun j _ => B.test_weight (h i j) (hz j)

theorem read_test_iff (z : B.Form) : B.change P.read z ∈ B.formTests ↔ z ∈ B.formTests :=
  ⟨fun h => B.coframe_read P z ▸ B.change_test P.coframe_smooth h,
    B.change_test P.read_smooth⟩

def formCoords : Coordinates (fun x => Fin 2 → B.Fibre x) (Rows B.ModelC) where
  iso x := (LinearEquiv.piCongrRight fun _ : Fin 2 => (B.iso x).toLinearEquiv).trans
    (P.orthogonal x B.ModelC)

theorem change_encode (A : X → Mat) (z : B.Form) (x : X) (i : Fin 2) :
    B.coords.encode (fun y => B.change A z y i) x =
      ∑ j, (A x i j : ℂ) • B.coords.encode (fun y => z y j) x := by
  simp only [B.encode,change,transform,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul]

theorem form_encode (z : B.Form) (x : X) (i : Fin 2) :
    (B.formCoords P).encode z x i = B.coords.encode (fun y => B.change P.read z y i) x := by
  rw [B.change_encode]
  rfl

theorem form_encode_norm (z : B.Form) (x : X) :
    ‖(B.formCoords P).encode z x‖ = ‖P.orthogonal x (B.Fibre x) (z x)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [B.form_encode,B.encode,LinearIsometryEquiv.norm_map]
  rfl

theorem form_encode_pair (z w : B.Form) (x : X) :
    inner ℂ ((B.formCoords P).encode w x) ((B.formCoords P).encode z x) =
      P.formPair x (z x) (w x) := by
  rw [← P.orthogonal_pair,PiLp.inner_apply,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [B.form_encode,B.form_encode,B.encode,B.encode,LinearIsometryEquiv.inner_map_map]
  rfl

/-- Borel sections in the coordinate coframe. -/
def FormBorel (z : B.Form) : Prop := ∀ i, B.Borel (fun x => z x i)

theorem change_borel {A : X → Mat} (h : ∀ i j, ContDiff ℝ ∞ fun x => A x i j)
    {z : B.Form} (hz : B.FormBorel z) : B.FormBorel (B.change A z) := by
  intro i
  apply (B.measurable_iff _).mp
  simp_rw [show B.coords.encode (fun y => B.change A z y i) =
      (fun x => ∑ j, (A x i j : ℂ) • B.coords.encode (fun y => z y j) x)
    from funext fun x => B.change_encode A z x i]
  exact Finset.measurable_fun_sum _ fun j _ =>
    (Complex.continuous_ofReal.measurable.comp (h i j).continuous.measurable).smul
      ((B.measurable_iff _).mpr (hz j))

theorem form_measurable_iff (z : B.Form) :
    Measurable ((B.formCoords P).encode z) ↔ B.FormBorel z := by
  have he : Measurable ((B.formCoords P).encode z) ↔ B.FormBorel (B.change P.read z) := by
    constructor
    · intro h i
      apply (B.measurable_iff _).mp
      have hh := (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp h)
      simpa only [Function.comp_def,B.form_encode] using hh
    · intro h
      have hm : Measurable (fun x => ((B.formCoords P).encode z x).ofLp) := by
        refine measurable_pi_lambda _ fun i => ?_
        simp only [B.form_encode]
        exact (B.measurable_iff _).mpr (h i)
      exact (WithLp.measurable_toLp 2 _).comp hm
  rw [he]
  exact ⟨fun h => B.coframe_read P z ▸ B.change_borel P.coframe_smooth h,
    B.change_borel P.read_smooth⟩

/-- Transform a single test in one orthonormal row back to coordinate
components. This gives test sections with the requested exact Borel entries. -/
theorem form_single (i : Fin 2) (t : B.tests) :
    ∃ z : B.formTests, ∀ x, (B.formCoords P).encode z.val x =
      PiLp.single 2 i (B.coords.encode t.val x) := by
  let w : B.Form := fun x j => if i = j then t.val x else 0
  have hw : w ∈ B.formTests := by
    intro j
    by_cases h : i = j
    · simpa only [w,if_pos h] using t.property
    · simp only [w,if_neg h]
      exact B.tests.zero_mem
  refine ⟨⟨_,B.change_test P.coframe_smooth hw⟩,fun x => ?_⟩
  apply PiLp.ext
  intro j
  rw [B.form_encode,B.read_coframe,B.encode,B.encode,PiLp.single_apply]
  by_cases h : i = j <;> simp [w,h,Ne.symm]

end Curvature.Heat.Plane.BundleData
