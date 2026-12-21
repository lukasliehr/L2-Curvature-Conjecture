import Curvature.Heat.Plane.FormCoordinates

/-!
# Compact test sections as actual Lᵖ classes

Definition 22.10(3),(5) (`st:heat-a:plane`). Compactness is enough
for every exponent including infinity. A class determines a smooth
section pointwise since the volume is positive on every nonempty open set.
-/

open Filter MeasureTheory Set Bundle
open scoped ENNReal Bundle ContDiff Manifold Topology
noncomputable section

namespace Curvature.Heat.Plane.BundleData

variable (B : BundleData) {c : ℝ} (P : Comparable c) (p : ℝ≥0∞)

theorem mem_iff (s : B.Section) :
    B.coords.Mem p P.μ s ↔ B.Borel s ∧ MemLp (fun x => ‖s x‖) p P.μ := by
  rw [B.coords.mem_iff,B.measurable_iff]
  simp only [B.encode,LinearIsometryEquiv.norm_map]

theorem form_mem_iff (z : B.Form) :
    (B.formCoords P).Mem p P.μ z ↔ B.FormBorel z ∧
      MemLp (fun x => ‖P.orthogonal x (B.Fibre x) (z x)‖) p P.μ := by
  rw [(B.formCoords P).mem_iff,B.form_measurable_iff]
  simp only [B.form_encode_norm]

theorem test_mem (s : B.tests) : B.coords.Mem p P.μ s.val := by
  rw [B.mem_iff]
  refine ⟨B.borel_of_smooth s.property.1,
    (B.norm_continuous s.property.1).memLp_of_hasCompactSupport ?_⟩
  obtain ⟨K,hK,h⟩ := s.property.2
  exact HasCompactSupport.of_support_subset_isCompact hK fun x hx =>
    by_contra fun hn => hx (by simp [h x hn])

theorem form_test_mem (z : B.formTests) : (B.formCoords P).Mem p P.μ z.val := by
  refine ⟨(B.form_measurable_iff P _).mpr (fun i => B.borel_of_smooth (z.property i).1),
    memLp_piLp_iff.mpr fun i => ?_⟩
  have ht := B.change_test P.read_smooth z.property
  have he : (fun x => (B.formCoords P).encode z.val x i) =
      B.coords.encode (fun y => B.change P.read z.val y i) :=
    funext fun _ => B.form_encode _ _ _ _
  rw [he]
  exact (B.test_mem P p ⟨_,ht i⟩).2

def testClassLp : B.tests →ₗ[ℂ] Lp B.ModelC p P.μ where
  toFun t := B.coords.classOf (B.test_mem P p t)
  map_add' s t := B.coords.classOf_add (B.test_mem P p s) (B.test_mem P p t)
    (B.test_mem P p (s + t))
  map_smul' a s := B.coords.classOf_smul a (B.test_mem P p s) (B.test_mem P p (a • s))

def formTestClassLp : B.formTests →ₗ[ℂ] Lp (Rows B.ModelC) p P.μ where
  toFun t := (B.formCoords P).classOf (B.form_test_mem P p t)
  map_add' s t := (B.formCoords P).classOf_add (B.form_test_mem P p s) (B.form_test_mem P p t)
    (B.form_test_mem P p (s+t))
  map_smul' a s := (B.formCoords P).classOf_smul a (B.form_test_mem P p s)
    (B.form_test_mem P p (a • s))

theorem testClassLp_ae (s : B.tests) : ⇑(B.testClassLp P p s) =ᵐ[P.μ] B.coords.encode s.val :=
  B.coords.classOf_ae (B.test_mem P p s)

theorem formTestClassLp_ae (z : B.formTests) :
    ⇑(B.formTestClassLp P p z) =ᵐ[P.μ] (B.formCoords P).encode z.val :=
  (B.formCoords P).classOf_ae (B.form_test_mem P p z)

theorem test_injective : Function.Injective (B.testClassLp P p) := by
  intro s t h
  have he := (B.coords.classOf_eq_iff (B.test_mem P p s) (B.test_mem P p t)).mp h
  have he' : (fun x => ‖(s-t).val x‖) =ᵐ[P.μ] (0 : X → ℝ) := by
    filter_upwards [he] with x hx
    change ‖s.val x - t.val x‖ = 0
    rw [hx,sub_self,norm_zero]
  have hz := Measure.eq_of_ae_eq he' (B.norm_continuous (s-t).property.1) continuous_zero
  apply Subtype.ext
  funext x
  exact sub_eq_zero.mp (norm_eq_zero.mp (congrFun hz x))

abbrev H : Type := Lp B.ModelC 2 P.μ
abbrev G : Type := Lp (Rows B.ModelC) 2 P.μ

abbrev testClass := B.testClassLp P 2
abbrev formTestClass := B.formTestClassLp P 2

theorem test_pair (s t : B.tests) :
    Integrable (fun x => inner ℂ (t.val x) (s.val x)) P.μ ∧
      inner ℂ (B.testClass P t) (B.testClass P s) =
        ∫ x, inner ℂ (t.val x) (s.val x) ∂P.μ := by
  simpa only [B.encode,LinearIsometryEquiv.inner_map_map] using!
    B.coords.pairing (B.test_mem P 2 s) (B.test_mem P 2 t)

theorem form_test_pair (z w : B.formTests) :
    Integrable (fun x => P.formPair x (z.val x) (w.val x)) P.μ ∧
      inner ℂ (B.formTestClass P w) (B.formTestClass P z) =
        ∫ x, P.formPair x (z.val x) (w.val x) ∂P.μ := by
  simpa only [B.form_encode_pair] using!
    (B.formCoords P).pairing (B.form_test_mem P 2 z) (B.form_test_mem P 2 w)

end Curvature.Heat.Plane.BundleData
