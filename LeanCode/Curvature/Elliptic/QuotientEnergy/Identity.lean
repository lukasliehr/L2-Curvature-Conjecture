import Curvature.Elliptic.QuotientEnergy.Tests

/-!
# Differentiated equation on the energy completion

The scalar source times the selected axis is one L² field. Combining
it with the other fluxes yields a single continuous functional on the
closure of the test gradients.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius RealInnerProductSpace

noncomputable section

namespace Curvature.Elliptic.QuotientEnergy

open Sobolev DifferenceQuotient

variable {q : Field Mat} {a b M : ℝ} {k : Index} {U V G F : Field Point} {r : Field ℝ}

theorem extend_test_identity (hu : MemLp U 2 volume)
    (ht : ∀ φ : Test ⊤, (∫ x, ⟪U x,classicalGradient φ x⟫) = 0)
    (v : DotH1 ℝ ℝ) :
    (∫ x, ⟪U x,v.gradient x⟫) = 0 := by
  let A := hu.toLp U
  have he (w : Homogeneous.Space ℝ ℝ) : ⟪A,w.val⟫ = 0 := by
    refine (Homogeneous.ι_dense (E := ℝ) ℝ).induction_on w
      (isClosed_eq (continuous_const.inner continuous_subtype_val) continuous_const) ?_
    intro φ
    rw [Homogeneous.ι_val, L2.inner_def]
    refine Eq.trans ?_ (ht φ)
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp, Homogeneous.testGradient_ae ℝ φ] with x hx hx'
    rw [show A x = U x from hx, hx']
  rw [← he (Homogeneous.toCompletion ℝ ℝ v), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with x hx
  rw [show A x = U x from hx]
  rfl

theorem differentiated_energy (h : Ellipticity q a b M) (hg : MemLp G 2 volume)
    (hr : MemLp r 2 volume) (he : Equation q G r F)
    {D J : Field Point} (hd : MemLp D 2 volume) (hj : MemLp J 2 volume)
    (hG : Partial ⊤ k G D) (hF : Partial ⊤ k F J) (v : DotH1 ℝ ℝ) :
    (∫ x, ⟪act q D x, v.gradient x⟫) = -(∫ x, r x * (v.gradient x) k) -
      ∫ x, ⟪J x + act (coord k q) G x, v.gradient x⟫ := by
  have ha := mem_action h hd
  have hb := hj.add (mem_partial_action h hg k)
  have hc := mem_along k hr
  have he' := extend_test_identity ((ha.add hb).add hc)
    (differentiated_tests h hg hr he hd hj hG hF) v
  rw [pair_add (ha.add hb) hc (Lp.memLp v.gradient), pair_add ha hb (Lp.memLp v.gradient)] at he'
  simp only [along_inner, Pi.add_apply] at he'
  linarith

theorem mixed_gradient {u : Field ℝ} (hu : WeakGradient ⊤ u G)
    {D : Field Point} (hd : Partial ⊤ k G D) :
    WeakGradient ⊤ (fun x => G x k) D := by
  refine ⟨(hu.2 k).target, fun j => ?_⟩
  have h := hd.postcomp (EuclideanSpace.proj j : Point →L[ℝ] ℝ)
  exact (hu.2 k).of_append (((hu.2 j).append h).perm (List.Perm.swap _ _ []))

theorem test_as_energy {u : Field ℝ} (hu : WeakGradient ⊤ u G) (hg : MemLp G 2 volume)
    {D : Field Point} (hd : Partial ⊤ k G D) (hm : MemLp D 2 volume) :
    ∃ v : DotH1 ℝ ℝ, ⇑v.value =ᵐ[volume] (fun x => G x k) ∧ ⇑v.gradient =ᵐ[volume] D :=
  (Homogeneous.h1_l6 ℝ (G := D) (hg.eval_piLp k)
    (mixed_gradient hu hd).2 (fun i => hm.eval_piLp i)).2.2

end Curvature.Elliptic.QuotientEnergy
