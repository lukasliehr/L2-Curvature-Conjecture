import Curvature.Connection.Buffer.Bounded
import Curvature.Einstein.State.Product.Basic
import Curvature.Sobolev.Multipliers.Bounded

/-!
# Classical bounded fields as elements of `W^{m,∞}`

For Lemma 7.27 (`st:fm007-2:multipliers`) and its use on smooth coefficients. A field with
bounded continuous derivatives through order `m` represents a class in `W^{m,∞}` whose weak
derivatives are the classical ones.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section

namespace Curvature.Sobolev.Multipliers

open Weighted (X Index JetIndex degree)
open Connection.Buffer (zero Cb)
open Mixed (derivs)
open Einstein.Iteration (boundedClass boundedClass_ae)

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem boundedClass_norm_le (f : X →ᵇ E) : ‖boundedClass f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, eLpNorm_exponent_top]
  refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg f) (eLpNormEssSup_le_of_ae_bound ?_)
  filter_upwards [boundedClass_ae f] with x hx
  rw [hx]
  exact f.norm_coe_le_norm x

private theorem classes_mem (u : Cb m E) :
    (fun α : JetIndex m => boundedClass (Cb.read α u)) ∈ W m E := by
  intro α
  have h : ContDiffOn ℝ m (Cb.field u) (⊤ : Weighted.Region) := (Cb.regular u).contDiffOn
  have hw := (classical_weak h α.val (Weighted.mem_indices.mp α.property)).1
  rw [← Mixed.derivs_axis] at hw
  refine hw.congr (ae_restrict_of_ae ?_) (ae_restrict_of_ae ?_)
  · exact (boundedClass_ae (Cb.read (zero m) u)).symm
  · rw [← Cb.represents u α]
    exact (boundedClass_ae (Cb.read α u)).symm

/-- The class of a field with bounded classical derivatives. -/
def W.ofCb (m : ℕ) : Cb m E →L[ℝ] W m E :=
  (ContinuousLinearMap.pi fun α : JetIndex m => boundedClass.comp (Cb.read α)).codRestrict (W m E)
    classes_mem

theorem W.read_ofCb (u : Cb m E) (α : JetIndex m) :
    ⇑(W.read α (W.ofCb m u)) =ᵐ[volume] derivs axis α.val (Cb.field u) := by
  rw [← Cb.represents u α]
  exact boundedClass_ae (Cb.read α u)

theorem W.value_ofCb (u : Cb m E) : ⇑(W.value m (W.ofCb m u)) =ᵐ[volume] Cb.field u :=
  boundedClass_ae (Cb.read (zero m) u)

theorem W.ofCb_norm_le (u : Cb m E) : ‖W.ofCb m u‖ ≤ ‖u‖ := by
  rw [W.norm_eq]
  refine Finset.sup'_le _ _ fun α _ => ?_
  exact (boundedClass_norm_le (Cb.read α u)).trans (PiLp.norm_apply_le u.val α)

end Curvature.Sobolev.Multipliers
