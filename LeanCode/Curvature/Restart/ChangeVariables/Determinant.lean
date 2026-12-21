import Curvature.Analysis.GlobalInverse
import Curvature.Measure.Substitution
import Curvature.Restart.Norms

/-!
# Sharp Jacobian bound on a three-dimensional chart

In `st:fm198-1:change-variables` the derivative is continuous
on the source, so its essential bound holds everywhere there.
The inverse derivative supplies a positive lower bound at each
point for the matrix determinant comparison.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Restart.ChangeVariables
variable {F : OpenPartialHomeomorph X X} {L : ℝ}
    (hF : ContDiffOn ℝ ∞ F F.source) (hG : ContDiffOn ℝ ∞ F.symm F.target)

theorem everywhere (hF : ContDiffOn ℝ ∞ F F.source) (hL : 0 < L)
    (hb : eLpNorm (fderiv ℝ F) ⊤ (volume.restrict F.source) ≤ ENNReal.ofReal L) :
    ∀ x ∈ F.source, ‖fderiv ℝ F x‖ ≤ L := by
  have ha := ENNReal.ae_le_essSup (μ := volume.restrict F.source)
    (fun x => ‖fderiv ℝ F x‖ₑ)
  have he : ∀ᵐ x ∂volume.restrict F.source, ‖fderiv ℝ F x‖ ≤ L := by
    rw [eLpNorm_exponent_top] at hb
    filter_upwards [ha] with x hx
    apply (ENNReal.ofReal_le_ofReal_iff hL.le).mp
    rw [ofReal_norm]
    exact hx.trans hb
  intro x hx
  by_contra! h
  let U := F.source ∩ (fderiv ℝ F) ⁻¹' {A | L < ‖A‖}
  have ho : IsOpen U := (hF.continuousOn_fderiv_of_isOpen F.open_source (by simp)
    ).isOpen_inter_preimage F.open_source (isOpen_lt continuous_const continuous_norm)
  have hz : volume.restrict F.source U = 0 :=
    measure_mono_null (fun _ hy => not_le.mpr hy.2) (ae_iff.mp he)
  rw [Measure.restrict_apply' F.open_source.measurableSet,
    inter_eq_self_of_subset_left (show U ⊆ F.source from inter_subset_left)] at hz
  exact (ho.measure_pos volume ⟨x,hx,h⟩).ne' hz

theorem det_le (hL : 0 < L) {A B : X →L[ℝ] X} (h : ∀ v, B (A v) = v)
    (ha : ‖A‖ ≤ L) : |A.det| ≤ L ^ 3 := by
  have hb : 0 < 1+‖B‖ := by positivity
  let c := min (1+‖B‖)⁻¹ L
  have hc : 0 < c := lt_min (inv_pos.mpr hb) hL
  refine (euclidean_det_bounds A hc (min_le_right _ _) (fun v =>
    ⟨?_,A.le_of_opNorm_le ha v⟩)).2
  refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg v)).trans ?_
  rw [inv_mul_le_iff₀ hb]
  calc
    ‖v‖ = ‖B (A v)‖ := congrArg norm (h v).symm
    _ ≤ ‖B‖ * ‖A v‖ := B.le_opNorm _
    _ ≤ (1+‖B‖) * ‖A v‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)

include hF hG

theorem derivative_inverse {x : X} (hx : x ∈ F.source) (v : X) :
    fderiv ℝ F.symm (F x) (fderiv ℝ F x v) = v := by
  have he : F.symm ∘ F =ᶠ[𝓝 x] id :=
    (F.open_source.eventually_mem hx).mono fun _ hy => F.left_inv hy
  have h := fderiv_comp x
    ((hG.contDiffAt (F.open_target.mem_nhds (F.map_source hx))).differentiableAt (by simp))
    ((hF.contDiffAt (F.open_source.mem_nhds hx)).differentiableAt (by simp))
  rw [he.fderiv_eq (𝕜 := ℝ),fderiv_id] at h
  exact DFunLike.congr_fun h.symm v

theorem jacobian (hL : 0 < L)
    (hb : eLpNorm (fderiv ℝ F) ⊤ (volume.restrict F.source) ≤ ENNReal.ofReal L) :
    ∀ x ∈ F.source, |(fderiv ℝ F x).det| ≤ L ^ 3 :=
  fun x hx => det_le hL (derivative_inverse hF hG hx) (everywhere hF hL hb x hx)

end Curvature.Restart.ChangeVariables
