import Curvature.Bel.Conventions.Fibre
import Curvature.Geometry.MetricDefinitions.Pairing
import Mathlib.Analysis.RCLike.Basic

/-!
# Real and complex observer lengths on one fibre

Definition 122.1 (`st:cartan-wave:conventions`). The underlying
multilinearity is over the real tangent space. The complex norm
counts real and imaginary parts with identical slot order.
-/

open Module
noncomputable section

namespace Curvature.Cartan
open Observer Tensor

abbrev Form (𝕜 V : Type*) [RCLike 𝕜] [AddCommGroup V] [Module ℝ V] (k : ℕ) :=
  MultilinearMap ℝ (fun _ : Fin k => V) 𝕜

variable {V 𝕜 : Type*} [AddCommGroup V] [Module ℝ V] [RCLike 𝕜] {k : ℕ}
    {L : V ≃ₗ[ℝ] Dual ℝ V} {T : V} {b : Basis Slot ℝ V}

def includeReal (𝕜 : Type*) [RCLike 𝕜] (F : Form ℝ V k) : Form 𝕜 V k :=
  (RCLike.ofRealLI : ℝ →ₗᵢ[ℝ] 𝕜).toLinearMap.compMultilinearMap F

theorem includeReal_apply (F : Form ℝ V k) (v : Fin k → V) :
    includeReal 𝕜 F v = ↑(F v) := rfl

def squareSum (b : Basis Slot ℝ V) (F : Form 𝕜 V k) : ℝ :=
  ∑ J : Fin k → Slot, ‖F (b ∘ J)‖ ^ 2

def realPart (F : Form 𝕜 V k) : Form ℝ V k := RCLike.reLm.compMultilinearMap F

def imagPart (F : Form 𝕜 V k) : Form ℝ V k := RCLike.imLm.compMultilinearMap F

theorem squareSum_split (b : Basis Slot ℝ V) (F : Form 𝕜 V k) :
    squareSum b F = squareSum b (realPart F) + squareSum b (imagPart F) := by
  simp only [squareSum,Real.norm_eq_abs,sq_abs,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun J _ => by rw [RCLike.norm_sq_eq_def,sq,sq]; rfl

theorem adapted (hb : LorentzFrame L.toLinearMap b 0) (ht : L T T = -1) :
    ∃ c : Basis Slot ℝ V, c 0 = T ∧ LorentzFrame L.toLinearMap c 0 ∧
      OrthoFrame (form L.toLinearMap T) c := by
  obtain ⟨c,hc,he⟩ := hb.adapt (Bel.symmetric hb) ht
  exact ⟨c,hc,he,hc ▸ he.ortho⟩

variable [FiniteDimensional ℝ V]

private theorem real_sum (A : V ≃ₗ[ℝ] Dual ℝ V) (he : OrthoFrame A.toLinearMap b)
    (F : Form ℝ V k) :
    let U := (covariantEquiv V k).symm F
    squareSum b F = metricPair A 0 k U U := by
  dsimp only
  rw [metricPair_ortho he,Fintype.sum_prod_type,Fintype.sum_subsingleton _ Fin.elim0]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [components_eq_evaluate,← covariant_apply,LinearEquiv.apply_symm_apply,Real.norm_eq_abs,sq_abs,sq]

theorem squareSum_independent {c : Basis Slot ℝ V} (hb : LorentzFrame L.toLinearMap b 0)
    (hc : LorentzFrame L.toLinearMap c 0) (ht : b 0 = c 0) (F : Form 𝕜 V k) :
    squareSum b F = squareSum c F := by
  have hn : (form L.toLinearMap (b 0)).Nondegenerate := by
    constructor
    · intro u hu
      exact by_contra fun h => (hb.ortho.pos h).ne' (hu u)
    · intro u hu
      exact by_contra fun h => (hb.ortho.pos h).ne' (hu u)
  let A := (form L.toLinearMap (b 0)).toDual hn
  have he : OrthoFrame A.toLinearMap c := by
    change OrthoFrame (form L.toLinearMap (b 0)) c
    rw [ht]
    exact hc.ortho
  have eq (U : Form ℝ V k) : squareSum b U = squareSum c U :=
    (real_sum A hb.ortho U).trans (real_sum A he U).symm
  rw [squareSum_split,squareSum_split c,eq,eq]

end Curvature.Cartan
