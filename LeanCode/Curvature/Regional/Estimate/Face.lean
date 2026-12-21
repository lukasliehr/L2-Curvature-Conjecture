import Curvature.Regional.Estimate.Multiplier
import Curvature.Registration.UnitAtoms.Faces

/-!
# Testing the multiplier against the actual cut measure

For `st:global-maximal:regional-estimate`, a masked face and a full
level of the phase have different carriers. Transfer the Borel
length by their ambient inclusion measures. Equality of the null
directions is used only in the open time cut.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Regional

open Registration DivCurl
open Angular (Sphere)
local notation "A" => 𝓡∂ 4

variable {terminal : Bool} {R : UnitSlab terminal} {D : Set R.M} {W : Field R 4}

theorem null_coord (P : UnitPhase R) (θ : Sphere) (p : R.M) (m : Spatial) :
    R.g p (P.L θ p) (R.C.e m.succ p) = Bel.spatialCoords (R.C.frame p) (P.N θ p) m := by
  have he : R.g p (R.T p) (R.C.e m.succ p) = 0 := by
    rw [UnitSlab.T,← R.C.e_zero,R.C.gram,if_neg (Ne.symm (Fin.succ_ne_zero m))]
  rw [(frame R p).space_coordinate,UnitPhase.L,map_add (R.g p),add_apply,he,zero_add]
  rfl

theorem null_column (P : UnitPhase R) (θ : Sphere) (p : R.M) (hw : Weyl R p (W p))
    (a i : Spatial) :
    |∑ k, R.g p (P.L θ p) (R.C.e k p) * coeff R W a i k p| ≤
      4 * √5 * faceLength P W θ p := by
  let C := Bel.NullCancellation.transverse (q R W p) (Bel.spatialCoords (R.C.frame p) (P.N θ p))
  have he : (∑ k, R.g p (P.L θ p) (R.C.e k p) * coeff R W a i k p) =
      C a i / length R W p := by
    rw [Fin.sum_univ_succ,coeff_zero,mul_zero,zero_add]
    simp only [coeff_succ,null_coord,numerator,Finset.mul_sum,← mul_div_assoc,← Finset.sum_div]
    refine congrArg (· / length R W p) ?_
    rw [Finset.sum_comm (f := fun m j =>
      Bel.spatialCoords (R.C.frame p) (P.N θ p) m *
        (WeylArray.epsilon j m a * block R W p j i))]
    simp only [C,Bel.NullCancellation.transverse,Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
    unfold block pressure
    rw [Matrix.of_apply]
    ring
  have hb : |C a i| ≤ 4 * √5 * length R W p * faceLength P W θ p :=
    (block_entry_le C a i).trans ((regional_algebra R W p hw _ (P.unit θ p) (P.normal θ p)).2.2)
  rw [he,abs_div,abs_of_nonneg (length_nonneg _ _ _)]
  rcases (length_nonneg R W p).eq_or_lt with hz|hz
  · rw [← hz,div_zero]
    exact mul_nonneg (by positivity) (length_nonneg _ _ _)
  exact (div_le_iff₀ hz).mpr (hb.trans_eq (by ring))

variable {n : ℕ} {ph : Fin n → UnitPhase R} {G : UnitSources ph} {C₀ : ℝ}
    {P : Cartan.PhaseFamily R.cartan C₀ G.ν}

theorem retained_norm (h : G.Retains P) (γ : G.Γ) (θ : Sphere) (v : ℝ)
    (hw : ContinuousFieldOn R W D) (hd : MeasurableSet D) :
    eLpNorm (fun z : P.faceSet γ θ v => faceLength (G.phase γ) W θ z.val) 2
      ((P.faceMeasure γ θ v).restrict (Subtype.val ⁻¹' D)) = masked G W D γ θ v := by
  let f := D.indicator (faceLength (G.phase γ) W θ)
  have hf : Measurable f := measurable_mask hd (hw.insert (G.phase γ) θ).norm
  rw [masked,← eLpNorm_indicator_eq_eLpNorm_restrict (hd.preimage measurable_subtype_coe),
    ← eLpNorm_indicator_eq_eLpNorm_restrict (hd.preimage measurable_subtype_coe)]
  change eLpNorm (f ∘ Subtype.val) 2 (P.faceMeasure γ θ v) =
    eLpNorm (f ∘ Subtype.val) 2 (G.faceMeasure γ θ v)
  rw [← eLpNorm_map_measure hf.aestronglyMeasurable measurable_subtype_coe.aemeasurable,
    ← eLpNorm_map_measure hf.aestronglyMeasurable measurable_subtype_coe.aemeasurable,
    h.face_measure]

theorem face_test (h : G.Retains P) (hw : ContinuousFieldOn R W D) (hd : MeasurableSet D)
    (hW : ∀ p ∈ D, Weyl R p (W p)) (a i : Spatial) (γ : G.Γ) (θ : Sphere) (v : ℝ) :
    eLpNorm (fun z : P.faceSet γ θ v =>
        ∑ k, R.g z.val (P.L γ θ z.val) (R.C.e k z.val) * coeff R W a i k z.val) 2
      ((P.faceMeasure γ θ v).restrict (Subtype.val ⁻¹' D)) ≤
      ENNReal.ofReal (4 * √5) * flux ph W D := by
  have hcut : ∀ᵐ z ∂P.faceMeasure γ θ v, R.τ z.val ∈ interior (G.cut γ) := by
    rw [← h.cut_eq]
    exact ae_iff.mpr (P.face_ends γ θ v)
  refine le_trans ?_ (mul_le_mul_right (masked_le_flux G W D γ θ v) _)
  rw [← retained_norm h γ θ v hw hd,
    show ENNReal.ofReal (4 * √5) = ‖4 * √5‖ₑ by rw [Real.enorm_eq_ofReal_abs,abs_of_pos (by positivity)],
    ← eLpNorm_const_smul]
  apply eLpNorm_mono_ae
  filter_upwards [ae_restrict_of_ae hcut,ae_restrict_mem (hd.preimage measurable_subtype_coe)]
    with z hz hz'
  rw [h.L _ _ _ hz,Real.norm_eq_abs,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ 4 * √5 * faceLength (G.phase γ) W θ z.val from
      mul_nonneg (by positivity) (length_nonneg _ _ _))]
  exact null_column _ _ _ (hW z.val hz') _ _

end Curvature.Regional
