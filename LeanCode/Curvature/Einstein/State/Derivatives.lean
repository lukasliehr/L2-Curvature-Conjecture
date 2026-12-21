import Curvature.Einstein.State.Time

/-!
# Within-time differentiation of all Hilbert lifts and spatial evaluations

Definition 27.33 and Lemma 27.34. Real time derivatives of a spatial jet
agree with evaluation of the same derivative of its Hilbert lift.
This includes the two endpoints and the zeroth order.

See `st:fd029-3:state`.
-/

open Filter MeasureTheory Set Module
open scoped BoundedContinuousFunction ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration

open Sobolev (axis MultiIndex Hs L2Class)

theorem linear_derivative {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {I : Set ℝ} {k : ℕ∞} {f : ℝ → X} {g : ℝ → Y}
    (hI : UniqueDiffOn ℝ I) (hf : ContDiffOn ℝ k f I) (A : X →L[ℝ] Y)
    (he : ∀ t ∈ I, A (f t) = g t) (j : ℕ) (hj : (j:ℕ∞) ≤ k) {t : ℝ} (ht : t ∈ I) :
    A (iteratedDerivWithin j f I t) = iteratedDerivWithin j g I t := by
  obtain ⟨v,hv⟩ := (Time.contDiffOn_iff_jet hI).mp hf
  have H : Time.IsJet I k g (fun i r => A (v i r)) := by
    refine ⟨fun r hr => (congrArg A (hv.base hr)).trans (he r hr),fun i hi =>
      A.continuous.comp_continuousOn (hv.continuous i hi),?_⟩
    exact fun i hi r hr => A.hasFDerivAt.comp_hasDerivWithinAt r (hv.derivative i hi r hr)
  exact (congrArg A (hv.eq_iterated hI j hj ht)).symm.trans (H.eq_iterated hI j hj ht)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {I : Set ℝ} {k : ℕ∞} {u : Field V}
namespace Curve

variable (h : Curve I k u) (hI : UniqueDiffOn ℝ I)

theorem physical_eq (m n : ℕ) {t : ℝ} (ht : t ∈ I) :
    Hs.realPhysical (Nat.cast_nonneg m) (h.atOrder m t) =
      Hs.realPhysical (Nat.cast_nonneg n) (h.atOrder n t) :=
  Lp.ext ((h.represents m ht).trans (h.represents n ht).symm)

include hI in
theorem compatible_derivative (m n : ℕ) (j : ℕ) (hj : (j:ℕ∞) ≤ k) {t : ℝ} (ht : t ∈ I) :
    Hs.realPhysical (Nat.cast_nonneg m) (iteratedDerivWithin j (h.atOrder m) I t) =
      Hs.realPhysical (Nat.cast_nonneg n) (iteratedDerivWithin j (h.atOrder n) I t) := by
  let f := fun r => Hs.realPhysical (Nat.cast_nonneg n) (h.atOrder n r)
  exact (linear_derivative (g := f) hI (h.regular m) _
    (fun _ hr => h.physical_eq m n hr) j hj ht).trans
    (linear_derivative (g := f) hI (h.regular n) _ (fun _ _ => rfl) j hj ht).symm

include hI in
theorem evaluate_derivative (α : MultiIndex 3) (m : ℕ) (hm : (∑ i,α i)+2 ≤ m)
    (j : ℕ) (hj : (j:ℕ∞) ≤ k) {t : ℝ} (ht : t ∈ I) (x : Domain) :
    jetMap α m hm (iteratedDerivWithin j (h.atOrder m) I t) x =
      iteratedDerivWithin j (fun s => jets α u s x) I t := by
  let A := (BoundedContinuousFunction.evalCLM ℝ x : (Domain →ᵇ V) →L[ℝ] V).comp
    (jetMap (V := V) α m hm)
  exact linear_derivative hI (h.regular m) A
    (fun _ hr => congrFun (h.jetMap_eq α m hm hr) x) j hj ht

end Curve
end Curvature.Einstein.Iteration
