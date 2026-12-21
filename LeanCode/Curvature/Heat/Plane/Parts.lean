import Curvature.Heat.Plane
import Curvature.Heat.Plane.Parts.Identity
import Curvature.Heat.Plane.Parts.Partial

/-!
# Covariant integration by parts on a comparable plane

Lemma 22.11(1) (`st:heat-a:form-domain`). One of the two sections may
be arbitrary smooth, with no global growth restriction. The coordinate
current has compact support if either section does.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Heat.Plane.BundleData
open Sobolev (axis)

variable (B : BundleData) {c : ℝ} (P : Comparable c)
    {s : B.Section} {z : B.Form}

theorem form_supported (z : B.formTests) : Supported z.val := by
  choose K hK h using fun i => (z.property i).2
  refine ⟨⋃ i, K i,isCompact_iUnion hK,fun x hx => ?_⟩
  funext i
  exact h i x (fun y => hx (mem_iUnion.mpr ⟨i,y⟩))

theorem current_support (hk : Supported s ∨ Supported z) (i j : Fin 2) :
    HasCompactSupport (B.current P s z i j) := by
  rcases hk with ⟨K,hK,h⟩|⟨K,hK,h⟩
  · exact HasCompactSupport.of_support_subset_isCompact hK fun x hx =>
      by_contra fun hn => hx (by simp [current,h x hn])
  · exact HasCompactSupport.of_support_subset_isCompact hK fun x hx =>
      by_contra fun hn => hx (by simp [current,h x hn])

theorem form_pair_support {w : B.Form} (hk : Supported w ∨ Supported z) :
    HasCompactSupport (fun x => P.formPair x (w x) (z x)) := by
  rcases hk with ⟨K,hK,h⟩|⟨K,hK,h⟩
  · exact HasCompactSupport.of_support_subset_isCompact hK fun x hx =>
      by_contra fun hn => hx (by simp [Comparable.formPair,h x hn])
  · exact HasCompactSupport.of_support_subset_isCompact hK fun x hx =>
      by_contra fun hn => hx (by simp [Comparable.formPair,h x hn])

theorem form_pair_smooth {w : B.Form} (hw : B.FormSmooth w) (hz : B.FormSmooth z) :
    ContDiff ℝ ∞ (fun x => P.formPair x (w x) (z x)) := by
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  exact (Complex.ofRealCLM.contDiff.comp (P.inverse_smooth i j)).mul
    (contDiffOn_univ.mp (B.smooth_pair (hw i) (hz j)))

theorem current_integral (hs : B.SmoothOn s univ) (hz : B.FormSmooth z)
    (hk : Supported s ∨ Supported z) :
    let d := fun x => ∑ i, ∑ j, fderiv ℝ (B.current P s z i j) x (axis i)
    Integrable d volume ∧ (∫ x, d x) = 0 := by
  have h (i j) := compact_partial (B.current_smooth P hs hz i j)
    (B.current_support P hk i j) i
  have hi (i) : Integrable (fun x => ∑ j, fderiv ℝ (B.current P s z i j) x (axis i)) volume :=
    integrable_finsetSum _ fun j _ => (h i j).1
  refine ⟨integrable_finsetSum _ fun i _ => hi i,?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (h i j).1)]
  exact Finset.sum_eq_zero fun j _ => (h i j).2

/-- Full integration by parts with only one compact support hypothesis. -/
theorem parts_integral (hs : B.SmoothOn s univ) (hz : B.FormSmooth z)
    (hk : Supported s ∨ Supported z) :
    (∫ x, P.formPair x (B.cov s x) (z x) ∂P.μ) =
      ∫ x, inner ℂ (B.formalAdjoint P z x) (s x) ∂P.μ := by
  have hc := (B.form_pair_smooth P (B.smooth_cov isOpen_univ hs) hz).continuous
  have hK := B.form_pair_support P (hk.imp_left (B.cov_supported hs))
  have hc' := ((Complex.continuous_ofReal.comp P.density_smooth.continuous).mul hc)
  have hl := hc'.integrable_of_hasCompactSupport (μ := volume) hK.mul_left
  have H := B.current_integral P hs hz hk
  dsimp only at H
  simp only [B.current_divergence P hs hz] at H
  have hr : Integrable (fun x => (P.ρ x : ℂ) * inner ℂ (B.formalAdjoint P z x) (s x)) volume :=
    (hl.sub H.1).congr (.of_forall fun x => sub_sub_cancel _ _)
  rw [P.integral,P.integral,← sub_eq_zero]
  exact (integral_sub hl hr).symm.trans H.2

/-- The same identity for test classes in the two Hilbert spaces. -/
theorem parts (s : B.tests) (z : B.formTests) :
    inner ℂ (B.formTestClass P z) ((B.testGraph P).grad s) =
      inner ℂ ((B.testGraph P).val (B.adjoint P z)) ((B.testGraph P).val s) :=
  (B.form_test_pair P (B.testDeriv s) z).2.trans
    ((B.parts_integral P s.property.1 (fun i => (z.property i).1) (.inl s.property.2)).trans
      (B.test_pair P s (B.adjoint P z)).2.symm)

end Curvature.Heat.Plane.BundleData
