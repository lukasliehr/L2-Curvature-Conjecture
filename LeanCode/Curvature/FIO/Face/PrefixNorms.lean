import Curvature.FIO.Face.Prefix
import Curvature.FIO.Face.SourceBounds

/-!
# The coefficients on the faces of a signed prefix

For `st:p1-source:derivative`, step 1. The hypotheses at one angle are the pointwise bound of `τ`
and the bounds of `χ, d, k, ζ, ∇_NN` in `L^s(dt dA_t)`, `s = 2,4,6`. With the ordinary face data
they bound `χ+k_P`, `∇N`, `∇log n` in the same norms, and `∇χ̃`, `∇τ`, `∇d` in `L²`. The section
bound of `∇n` is integrated in time over `S ≤ 1` and interpolated with its supremum.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.FIO.Face

open Aggregation
open Angular (Space Sphere)
open Dispersive.Rays (joint_d)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (BufferSlab function_contDiff ordinaryLength ordinaryLength_nonneg)
open Optical.MassiveShear (zeta_screen)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {S η : ℝ}

/-- The hypotheses of `st:p1-source:derivative` at one angle. The expansion satisfies `|τ| ≤ K₀η` on
the slab, and on every face the norms of `χ, d, k, ζ, ∇_NN` in `L^s(dt dA_t)`, `s = 2,4,6`, are at
most `K₀η`. -/
structure AngleBounds (X : SignedPrefix C S η) (K₀ : ℝ) (θ : Sphere) : Prop where
  trace : ∀ q : ℝ × Space, q.1 ∈ Icc 0 S → |X.tau q θ| ≤ K₀ * η
  chi : ∀ (v : ℝ), ∀ s ∈ ({2,4,6} : Set ℝ≥0∞),
    eLpNorm (ordinaryLength X.phase θ .chi) s (X.faceMeasure v θ) ≤ ENNReal.ofReal (K₀ * η)
  d : ∀ (v : ℝ), ∀ s ∈ ({2,4,6} : Set ℝ≥0∞),
    eLpNorm (ordinaryLength X.phase θ .d) s (X.faceMeasure v θ) ≤ ENNReal.ofReal (K₀ * η)
  k : ∀ (v : ℝ), ∀ s ∈ ({2,4,6} : Set ℝ≥0∞),
    eLpNorm (ordinaryLength X.phase θ .k) s (X.faceMeasure v θ) ≤ ENNReal.ofReal (K₀ * η)
  zeta : ∀ (v : ℝ), ∀ s ∈ ({2,4,6} : Set ℝ≥0∞),
    eLpNorm (ordinaryLength X.phase θ .zeta) s (X.faceMeasure v θ) ≤ ENNReal.ofReal (K₀ * η)
  turn : ∀ (v : ℝ), ∀ s ∈ ({2,4,6} : Set ℝ≥0∞),
    eLpNorm (turnLength X.phase θ) s (X.faceMeasure v θ) ≤ ENNReal.ofReal (K₀ * η)

variable {X : SignedPrefix C S η} {Kf Raff : ℝ} (h : X.FaceInput Kf Raff)

section Measurable
include h

/-- A function which is continuous on the closed slab is measurable on every face. -/
theorem prefix_measurable {f : ℝ × Space → ℝ} (hf : ContinuousOn f (Icc 0 S ×ˢ univ)) (v : ℝ)
    (θ : Sphere) : AEStronglyMeasurable f (X.faceMeasure v θ) :=
  Buffer.BufferSlab.face_measurable (B := prefixSlab h) hf v

omit h in
/-- Almost every point of a face lies on the slab. -/
theorem prefix_ae (v : ℝ) (θ : Sphere) : ∀ᵐ q ∂X.faceMeasure v θ, q.1 ∈ Icc 0 S :=
  (PhaseSlab.face_ae X.phase (mem_univ θ) v).mono fun _ hq => hq.1

/-- The gradient of the logarithm of the lapse on a face. -/
theorem prefix_acc (v : ℝ) (θ : Sphere) {n : ℕ} (hn : 2 ≤ n) :
    NormBound (X.faceMeasure v θ) n (ordinaryLength X.phase θ .acc) (2 * (Kf * η)) := by
  have hη : 0 ≤ Kf * η := mul_nonneg h.pos.le X.size.1.le
  have hs : SmoothFunction X.time Space X.datum.slab.n := X.datum.slab.smooth_lapse
  have hc : ContinuousOn X.lapseSlope (Icc 0 S ×ˢ univ) :=
    (prefixSlab h).gradLength_continuous (function_contDiff hs)
  have hsup (q : ℝ × Space) (hq : q.1 ∈ Icc 0 S) : |X.lapseSlope q| ≤ Kf * η := by
    have h₁ := (le_iSup₂ (f := fun x (_ : x ∈ Icc (0:ℝ) S ×ˢ (univ : Set Space)) =>
      ‖X.lapseSlope x‖ₑ) q ⟨hq,mem_univ _⟩).trans (le_self_add.trans (h.lapse v θ))
    rw [Real.enorm_eq_ofReal_abs] at h₁
    exact (ENNReal.ofReal_le_ofReal_iff hη).mp h₁
  have h₂ : (prefixSlab h).SliceBound θ X.lapseSlope (Kf * η) := fun t ht v =>
    (le_iSup₂ (f := fun t (_ : t ∈ Icc 0 S) =>
      eLpNorm (fun x => X.lapseSlope (t,x)) 2 (X.area t v θ)) t ht).trans
        (le_add_self.trans (h.lapse v θ))
  have h₃ : NormBound (X.faceMeasure v θ) 2 X.lapseSlope (Kf * η) :=
    ⟨hη,prefix_measurable h hc v θ,h₂.face hc v⟩
  have h₄ := (h₃.power ((prefix_ae v θ).mono hsup) hn).scale zero_le_two
  refine h₄.dom (prefix_measurable h
    ((prefixSlab h).gradLength_continuous (prefixSlab h).log_contDiff) v θ)
      ((prefix_ae v θ).mono fun q hq => ?_)
  rw [abs_of_nonneg (ordinaryLength_nonneg X.phase θ .acc q)]
  exact acc_le X.phase θ hq (X.lapse q.1 hq q.2).1

end Measurable

section Angle
variable {K₀ : ℝ} {θ : Sphere} (hθ : AngleBounds X K₀ θ) (v : ℝ)
include hθ

theorem AngleBounds.nonneg : 0 ≤ K₀ * η :=
  (abs_nonneg _).trans (hθ.trace (0,0) ⟨le_rfl,X.datum.pos.le⟩)

variable {s : ℝ≥0∞} (hs : s ∈ ({2,4,6} : Set ℝ≥0∞))
include h hs

omit h hθ in
theorem one_le_exponent : 1 ≤ s := by
  rcases hs with rfl | rfl | rfl <;> norm_num

theorem prefix_chi :
    NormBound (X.faceMeasure v θ) s (ordinaryLength X.phase θ .chi) (K₀ * η) :=
  ⟨hθ.nonneg,prefix_measurable h (at_angle (continuous_chiLength (prefixSlab h)) θ) v θ,
    hθ.chi v s hs⟩

theorem prefix_d : NormBound (X.faceMeasure v θ) s (ordinaryLength X.phase θ .d) (K₀ * η) :=
  ⟨hθ.nonneg,prefix_measurable h (at_angle (continuous_dLength (prefixSlab h)) θ) v θ,
    hθ.d v s hs⟩

theorem prefix_k : NormBound (X.faceMeasure v θ) s (ordinaryLength X.phase θ .k) (K₀ * η) :=
  ⟨hθ.nonneg,prefix_measurable h (at_angle (second_size (prefixSlab h)) θ) v θ,hθ.k v s hs⟩

theorem prefix_zeta :
    NormBound (X.faceMeasure v θ) s (ordinaryLength X.phase θ .zeta) (K₀ * η) := by
  have hc := screen_size (prefixSlab h) (zeta_screen (prefixSlab h).phase)
  exact ⟨hθ.nonneg,prefix_measurable h (at_angle hc θ) v θ,hθ.zeta v s hs⟩

/-- `‖∇N‖_s ≤ 4K₀η`. -/
theorem prefix_turn :
    NormBound (X.faceMeasure v θ) s (ordinaryLength X.phase θ .gradN) (4 * (K₀ * η)) := by
  have hq := one_le_exponent hs
  have h₁ := ((prefix_chi h hθ v hs).add ((prefix_k h hθ v hs).scale zero_le_two) hq).add
    (prefix_zeta h hθ v hs) hq
  have hm : AEStronglyMeasurable (ordinaryLength X.phase θ .gradN) (X.faceMeasure v θ) :=
    prefix_measurable h (at_angle (turn_size (prefixSlab h)) θ) v θ
  refine (h₁.dom hm ((prefix_ae v θ).mono fun q hq => ?_)).weaken (le_of_eq (by ring))
  rw [abs_of_nonneg (ordinaryLength_nonneg X.phase θ .gradN q)]
  exact gradN_le_coefficients X.phase θ hq

/-- `‖χ+k_P‖_s ≤ 2K₀η`. -/
theorem prefix_theta :
    eLpNorm (thetaLength X.phase θ) s (X.faceMeasure v θ) ≤ ENNReal.ofReal (2 * (K₀ * η)) := by
  have h₁ := (prefix_chi h hθ v hs).add (prefix_k h hθ v hs) (one_le_exponent hs)
  refine (eLpNorm_mono_ae_real ((prefix_ae v θ).mono fun q hq => ?_)).trans
    (h₁.le.trans_eq (congrArg ENNReal.ofReal (by ring)))
  rw [Real.norm_of_nonneg (thetaLength_nonneg X.phase θ q)]
  exact thetaLength_le X.phase θ hq

end Angle

/-! ### The derivatives -/

section Derivatives
variable {K₀ : ℝ} {θ : Sphere} (hθ : AngleBounds X K₀ θ) (v : ℝ)
include h hθ

/-- The constant of `st:fd140-1:shear` for the constant `K_f`. -/
def shearConstant {Kf : ℝ} (hK : 1 ≤ Kf) : ℝ := (shear_gradient hK).choose

omit h hθ in
theorem shearConstant_pos (hK : 1 ≤ Kf) : 0 < shearConstant hK :=
  (shear_gradient hK).choose_spec.1

/-- `‖∇χ̃‖₂ + ‖∇τ‖₂ ≤ c(1+16K₀²)η` by `st:fd140-1:shear`. -/
theorem prefix_shear :
    NormBound (X.faceMeasure v θ) 2 (gradChiLength (prefixSlab h) θ)
        (shearConstant h.one_le * (1 + (4 * K₀) ^ 2) * η) ∧
      NormBound (X.faceMeasure v θ) 2 (ordinaryLength X.phase θ .gradtau)
        (shearConstant h.one_le * (1 + (4 * K₀) ^ 2) * η) := by
  have hη := X.size.1
  have hη₁ : η ≤ 1 := X.size.2.trans (by norm_num)
  have hK₀ : 0 ≤ K₀ := nonneg_of_mul_nonneg_left hθ.nonneg hη
  have hc := shearConstant_pos h.one_le
  have h₁ : norm (prefixSlab h) θ v 2 (ordinaryLength (prefixSlab h).phase θ .nablaChi) +
      norm (prefixSlab h) θ v 2 (ordinaryLength (prefixSlab h).phase θ .Lchi) ≤
        ENNReal.ofReal (Kf * η) := by
    refine le_trans ?_ (h.first .chi v θ)
    exact (add_le_add le_add_self le_rfl).trans le_self_add
  have h₂ : norm (prefixSlab h) θ v 2 (ordinaryLength (prefixSlab h).phase θ .BchiHat) +
      (prefixFace h θ).normS v (ordinaryLength (prefixSlab h).phase θ .Btau) ≤
        ENNReal.ofReal (Kf * η) := by
    refine le_trans ?_ (h.curvature v θ)
    rw [prefix_normS]
    exact add_le_add le_add_self le_rfl
  have h₃ : norm (prefixSlab h) θ v 4 (ordinaryLength (prefixSlab h).phase θ .gradN) ≤
      ENNReal.ofReal (4 * K₀ * η) :=
    (prefix_turn h hθ v (by simp)).le.trans_eq (congrArg ENNReal.ofReal (by ring))
  have h₄ : norm (prefixSlab h) θ v 4 (ordinaryLength (prefixSlab h).phase θ .chi) ≤
      ENNReal.ofReal (4 * K₀ * η) :=
    (prefix_chi h hθ v (by simp)).le.trans (ENNReal.ofReal_le_ofReal (by nlinarith))
  have h₅ := (shear_gradient h.one_le).choose_spec.2 (prefixSlab h) θ (prefixFace h θ) v
    (η := η) (M := 4 * K₀) hη hη₁ (by positivity) h₁ h₂ h₃ h₄
  exact ⟨⟨by positivity,prefix_measurable h
      (at_angle (continuous_gradChiLength (prefixSlab h)) θ) v θ,
        (le_add_self.trans le_self_add).trans h₅⟩,
    ⟨by positivity,prefix_measurable h
      (at_angle (continuous_gradtauLength (prefixSlab h)) θ) v θ,le_add_self.trans h₅⟩⟩

omit hθ in
/-- The section differential of `d` on a face. -/
theorem prefix_sectionD : X.faceNorm v θ (fun q => X.phase.size q θ
      (X.phase.nabla θ (CutField.d.tensor X.phase θ) q)) =
    norm (prefixSlab h) θ v 2 (sectionDLength (prefixSlab h) θ) := by
  refine eLpNorm_congr_ae ((prefix_ae v θ).mono fun q hq => ?_)
  have h₁ := nabla_rank_zero (prefixSlab h) θ
    (f := fun p θ => ((prefixSlab h).phase.jet p θ).d) joint_d hq
  change (prefixSlab h).phase.size q θ ((prefixSlab h).phase.nabla θ (fun q =>
    Dispersive.Rays.scalar (ℝ × Space) ((prefixSlab h).phase.jet q θ).d) q) = _
  rw [h₁]
  rfl

omit hθ in
/-- The derivative `Ld` on a face. -/
theorem prefix_rateD : X.faceNorm v θ (fun q => X.phase.size q θ
      (X.phase.DP θ (CutField.d.tensor X.phase θ) q (X.L q θ))) =
    norm (prefixSlab h) θ v 2 (fun q => diff (Time.Domain.closedInterval (prefixSlab h).pos)
      (fun q => ((prefixSlab h).phase.jet q θ).d) q ((prefixSlab h).phase.L q θ)) := by
  refine Eq.trans ?_ (eLpNorm_norm _)
  refine eLpNorm_congr_ae ((prefix_ae v θ).mono fun q hq => ?_)
  exact (congrArg (X.phase.size q θ) (DP_rank_zero (prefixSlab h) θ joint_d hq _)).trans
    (size_rank_zero (prefixSlab h) θ _)

omit hθ in
/-- The sum of the derivatives of `d, ν₀` and of `ρ` in `st:fd140-1:d-gradient`. -/
theorem prefix_derivatives : norm (prefixSlab h) θ v 2 (sectionDLength (prefixSlab h) θ) +
      norm (prefixSlab h) θ v 2 (fun q => diff (Time.Domain.closedInterval (prefixSlab h).pos)
        (fun q => ((prefixSlab h).phase.jet q θ).d) q ((prefixSlab h).phase.L q θ)) +
      norm (prefixSlab h) θ v 2 (fun q => diff (Time.Domain.closedInterval (prefixSlab h).pos)
        (fun q => ((prefixSlab h).phase.jet q θ).nu) q ((prefixSlab h).phase.L q θ)) +
      norm (prefixSlab h) θ v 2 (fun q => (prefixSlab h).phase.rho q θ) ≤
    ENNReal.ofReal (2 * (Kf * η)) := by
  have hη : 0 ≤ Kf * η := mul_nonneg h.pos.le X.size.1.le
  rw [← prefix_sectionD h v (θ := θ),← prefix_rateD h v (θ := θ),add_assoc,two_mul,
    ENNReal.ofReal_add hη hη]
  refine add_le_add ?_ ?_
  · exact ((add_le_add le_add_self le_rfl).trans le_self_add).trans (h.first .d v θ)
  · exact (le_self_add.trans le_self_add).trans (h.curvature v θ)

/-- `‖∇d‖₂ ≤ 7(M+M²)η` with `M = 2K_f+4K₀` by `st:fd140-1:d-gradient`. -/
theorem prefix_nonaffinity : NormBound (X.faceMeasure v θ) 2 (gradDLength (prefixSlab h) θ)
    (7 * ((2 * Kf + 4 * K₀) + (2 * Kf + 4 * K₀) ^ 2) * η) := by
  have hη := X.size.1
  have hη₁ : η ≤ 1 := X.size.2.trans (by norm_num)
  have hK₀ : 0 ≤ K₀ := nonneg_of_mul_nonneg_left hθ.nonneg hη
  have hK := h.pos
  have hp₁ := mul_nonneg hK₀ hη.le
  have hp₂ := mul_nonneg hK.le hη.le
  have hb {a : ℝ} (ha : a ≤ (2 * Kf + 4 * K₀) * η) :
      ENNReal.ofReal a ≤ ENNReal.ofReal ((2 * Kf + 4 * K₀) * η) := ENNReal.ofReal_le_ofReal ha
  have h₁ := (prefix_derivatives h v (θ := θ)).trans (hb (by nlinarith))
  have h₂ := (prefix_acc h v θ (n := 4) (by norm_num)).le.trans (hb (by nlinarith))
  have h₃ := (prefix_k h hθ v (s := 4) (by simp)).le.trans (hb (by nlinarith))
  have h₄ := (prefix_zeta h hθ v (s := 4) (by simp)).le.trans (hb (by nlinarith))
  have h₅ := (prefix_turn h hθ v (s := 4) (by simp)).le.trans (hb (by nlinarith))
  exact ⟨by positivity,prefix_measurable h
    (at_angle (continuous_gradDLength (prefixSlab h)) θ) v θ,
    nonaffinity_gradient (prefixSlab h) θ v (η := η) (M := 2 * Kf + 4 * K₀) hη hη₁
      (by positivity) h₁ (max_le (max_le h₂ h₃) (max_le h₄ h₅))⟩

end Derivatives
end Curvature.FIO.Face
