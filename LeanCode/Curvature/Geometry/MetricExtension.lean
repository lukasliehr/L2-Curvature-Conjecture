import Curvature.Geometry.Curvature
import Curvature.Geometry.LocalInverse

/-!
# Open metric extensions preserving signature

Part of `st:zp-s208:cap-jets`. A local inverse in the vector space of **all**
bilinear forms gives a direct congruence to the metric at the base point.
This argument works simultaneously in every signature.
-/

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Real continuous bilinear forms in an open chart. -/
abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := Lin E (Lin E ℝ)

namespace Form

variable {B X : Form E}

/-- Quadratic remainder for the perturbation of a symmetric form by congruence. -/
def remainder (B X : Form E) : Form E :=
  X.flip.comp (B.inverse.comp X)

theorem remainder_apply (B X : Form E) (u v : E) :
    remainder B X u v = X v (B.inverse (X u)) := rfl

theorem remainder_symm (hB : B.IsInvertible) (hs : ∀ u v, B u v = B v u)
    (X : Form E) (u v : E) :
    remainder B X u v = remainder B X v u := by
  have he := hs (B.inverse (X v)) (B.inverse (X u))
  rw [hB.self_apply_inverse, hB.self_apply_inverse] at he
  exact he

/-- On symmetric `X` this is the pullback of `B` by `1 + B⁻¹ X / 2`. -/
def perturb (B X : Form E) : Form E :=
  B + X + (1 / 4 : ℝ) • remainder B X

theorem perturb_apply (B X : Form E) (u v : E) :
    perturb B X u v = B u v + X u v + (1 / 4 : ℝ) * remainder B X u v := rfl

@[simp] theorem perturb_zero (B : Form E) : perturb B 0 = B := by
  ext u v
  simp [perturb_apply, remainder_apply]

theorem smooth_perturb (B : Form E) : ContDiff ℝ ∞ (perturb B) := by
  let L : Lin (Form E) (Lin E E) := ContinuousLinearMap.compL ℝ E (Lin E ℝ) E B.inverse
  have hQ : ContDiff ℝ ∞ (remainder B) :=
    (flipOp (E := E) (F := ℝ)).contDiff.clm_comp L.contDiff
  exact (contDiff_const.add contDiff_id).add (hQ.const_smul (1 / 4 : ℝ))

theorem perturb_deriv_zero (B : Form E) :
    fderiv ℝ (perturb B) 0 = ContinuousLinearMap.id ℝ (Form E) := by
  let L : Lin (Form E) (Lin E E) := ContinuousLinearMap.compL ℝ E (Lin E ℝ) E B.inverse
  have hQ : HasFDerivAt (remainder B) (0 : Lin (Form E) (Form E)) 0 := by
    have hd := ((flipOp (E := E) (F := ℝ)).hasFDerivAt (x := 0)).clm_comp L.hasFDerivAt
    convert! hd using 1
    ext X u v
    simp
  have hid : HasFDerivAt (fun X => B + X) (ContinuousLinearMap.id ℝ (Form E)) (0 : Form E) :=
    (hasFDerivAt_id (𝕜 := ℝ) (0 : Form E)).const_add B
  have hh := hid.add (hQ.const_smul (1 / 4 : ℝ))
  rw [smul_zero, add_zero] at hh
  exact hh.fderiv

theorem perturb_symm_iff (hB : B.IsInvertible) (hs : ∀ u v, B u v = B v u) (X : Form E) :
    (∀ u v, perturb B X u v = perturb B X v u) ↔ (∀ u v, X u v = X v u) := by
  constructor <;> intro h u v
  · have H := h u v
    rw [perturb_apply, perturb_apply, hs u v, remainder_symm hB hs X u v] at H
    exact add_left_cancel (add_right_cancel H)
  · rw [perturb_apply, perturb_apply, hs u v, h u v, remainder_symm hB hs X u v]

/-- The factor in the congruence for a symmetric perturbation. -/
def factor (B X : Form E) : Lin E E :=
  ContinuousLinearMap.id ℝ E + (1 / 2 : ℝ) • B.inverse.comp X

theorem perturb_congruent (hB : B.IsInvertible) (hs : ∀ u v, B u v = B v u)
    (hX : ∀ u v, X u v = X v u) (u v : E) :
    perturb B X u v = B (factor B X u) (factor B X v) := by
  change _ = B (u + (1 / 2 : ℝ) • B.inverse (X u)) (v + (1 / 2 : ℝ) • B.inverse (X v))
  rw [perturb_apply, remainder_apply, map_add B, map_smul B, hB.self_apply_inverse]
  simp only [add_apply, smul_apply, map_add, map_smul, smul_eq_mul]
  rw [hs u, hs u (B.inverse (X v)), hB.self_apply_inverse, hX v u]
  rw [← hs u v, show X u (B.inverse (X v)) = X v (B.inverse (X u)) from
    remainder_symm hB hs X v u]
  ring

/-- The signature is locally constant amongst nondegenerate symmetric forms.
The proof produces an explicit congruence to the original form. -/
theorem eventually_congruent [FiniteDimensional ℝ E]
    (hB : B.IsInvertible) (hs : ∀ u v, B u v = B v u) :
    ∀ᶠ Y in 𝓝 B, Y.IsInvertible ∧ ((∀ u v, Y u v = Y v u) →
      ∃ P : E ≃ₗ[ℝ] E, ∀ u v, Y u v = B (P u) (P v)) := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨e, he, h0, _, _, _⟩ := smoothLocalInverse isOpen_univ (mem_univ 0)
    (smooth_perturb B).contDiffOn (by simp)
    (L := ContinuousLinearEquiv.refl ℝ _) (perturb_deriv_zero B)
  have he0 : e 0 = B := by rw [he, perturb_zero]
  have hI : ∀ᶠ Y in 𝓝 B, Y.IsInvertible :=
    (ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := E) (F := Lin E ℝ)).mem_nhds hB
  have ht : B ∈ e.target := he0 ▸ e.map_source h0
  filter_upwards [hI, e.open_target.mem_nhds ht] with Y hY hy
  refine ⟨hY, fun hsymm => ?_⟩
  let X := e.symm Y
  have hXY : perturb B X = Y := by rw [← he]; exact e.right_inv hy
  have hX : ∀ u v, X u v = X v u := (perturb_symm_iff hB hs X).mp (hXY.symm ▸ hsymm)
  have hP (u v : E) : Y u v = B (factor B X u) (factor B X v) :=
    (congrArg (fun A : Form E => A u v) hXY.symm).trans (perturb_congruent hB hs hX u v)
  have hi : Function.Injective (factor B X) := by
    intro u v huv
    apply hY.injective
    ext w
    rw [hP, hP, huv]
  exact ⟨LinearEquiv.ofInjectiveEndo (factor B X).toLinearMap hi, hP⟩

end Form

/-- Starting with a smooth local extension of bilinear components, symmetrize and
shrink to obtain a smooth metric of the same signature as the original at `x`.
The original values on the entire allowed side of the new domain are preserved. -/
theorem exists_metric_extension [FiniteDimensional ℝ E]
    {g : E → Form E} {s U : Set E} {x : E}
    (hU : IsOpen U) (hx : x ∈ s ∩ U) (hg : ContDiffOn ℝ ∞ g U)
    (hs : ∀ y ∈ s ∩ U, ∀ u v, g y u v = g y v u) (hinv : (g x).IsInvertible) :
    ∃ (V : Set E) (G : E → Form E), x ∈ V ∧ V ⊆ U ∧ IsMetricOn G V ∧
      EqOn G g (s ∩ V) ∧ ∀ y ∈ V, ∃ P : E ≃ₗ[ℝ] E, ∀ u v, G y u v = g x (P u) (P v) := by
  let G : E → Form E := fun y => (1 / 2 : ℝ) • (g y + (g y).flip)
  have hG : ContDiffOn ℝ ∞ G U :=
    (hg.add ((flipOp (E := E) (F := ℝ)).contDiff.comp_contDiffOn hg)).const_smul (1 / 2 : ℝ)
  have hG' (y u v : E) : G y u v = 1 / 2 * (g y u v + g y v u) := rfl
  have hsymm (y u v : E) : G y u v = G y v u := by rw [hG', hG', add_comm (g y u v)]
  have he : EqOn G g (s ∩ U) := by
    intro y hy
    ext u v
    rw [hG', hs y hy u v]
    ring
  have hlim : Tendsto G (𝓝 x) (𝓝 (g x)) := by
    rw [← he hx]
    exact (hG.continuousOn.continuousAt (hU.mem_nhds hx.2)).tendsto
  obtain ⟨W, hW, ho, hw⟩ := mem_nhds_iff.mp
    (hlim.eventually (Form.eventually_congruent hinv (hs x hx)))
  refine ⟨U ∩ W, G, ⟨hx.2, hw⟩, inter_subset_left,
    ⟨hU.inter ho, hG.mono inter_subset_left, fun y _ => hsymm y, fun _ hy => (hW hy.2).1⟩,
    fun _ hy => he ⟨hy.1, hy.2.1⟩, fun y hy => ?_⟩
  exact (hW hy.2).2 (hsymm y)

end Curvature.Chart
