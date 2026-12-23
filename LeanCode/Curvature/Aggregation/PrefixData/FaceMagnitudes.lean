import Curvature.Aggregation.PrefixData.Coefficients
import Curvature.Aggregation.PrefixData.FacePlane
import Curvature.Strategy.Provisional.Ordinary.OrdinaryBounds

/-!
# Own and section norms of the first face coefficients

For `st:fd147-3:magnitudes`. On a graph face the own norms in `L^q(dt dA_t)` for `2 ≤ q ≤ 6` and the
norms in `L⁴(dA_t)` of all sections of a smooth screen field are bounded by its first energy, with
one constant for the comparison of the graph metric. The ordinary bounds then control the nine
first coefficients, the sections of `G_b` and its two projected derivatives.
-/

open Filter MeasureTheory Module Set
open scoped Curvature.Optical.Slab ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Aggregation.PrefixData

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum joint_nu nablaL nablaP)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event Sign minus)
open Strategy.Provisional

/-! ### The own measure and the bulk measure -/

section Measures
variable {S Λ : ℝ} {T : TransportedDatum S} (h : UniformDatum T Λ) (σ : Sign) (θ : Sphere) (c : ℝ)

theorem ownFace_ae (T : TransportedDatum S) (σ : Sign) (θ : Sphere) (c : ℝ) :
    ∀ᵐ p ∂ownFace T σ θ c S, p ∈ Icc 0 S ×ˢ (univ : Set Space) :=
  ae_restrict_mem (measurableSet_Icc.prod .univ)

include h

/-- `dt dA_t ≤ 2n dt dA_t`. -/
theorem ownFace_le : ownFace T σ θ c S ≤ (2:ℝ≥0∞) • faceMeasure T σ θ c S := by
  rw [faceMeasure_own,← withDensity_smul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤)]
  conv_lhs => rw [← withDensity_one (μ := ownFace T σ θ c S)]
  refine withDensity_mono ((ownFace_ae T σ θ c).mono fun q hq => ?_)
  have hn : 1/2 ≤ T.slab.n q := (h.lapse q.1 hq.1 q.2).1
  have h₂ : ENNReal.ofReal (2 * T.slab.n q) = 2 * ENNReal.ofReal (T.slab.n q) := by
    rw [ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat]
  exact (ENNReal.one_le_ofReal.mpr (by linarith)).trans_eq h₂

theorem eLpNorm_own_le (m : Event → ℝ) {q : ℝ≥0∞} (hq : 1 ≤ q) (hq' : q ≠ ⊤) :
    eLpNorm m q (ownFace T σ θ c S) ≤ 2 * eLpNorm m q (faceMeasure T σ θ c S) := by
  refine (eLpNorm_mono_measure _ (ownFace_le h σ θ c)).trans ?_
  rw [eLpNorm_smul_measure_of_ne_top hq',smul_eq_mul]
  refine mul_le_mul_left ?_ _
  refine (ENNReal.rpow_le_rpow_of_exponent_le one_le_two ?_).trans_eq (ENNReal.rpow_one 2)
  refine (ENNReal.toReal_mono ENNReal.one_ne_top ?_).trans_eq ENNReal.toReal_one
  exact ENNReal.div_le_of_le_mul (by rwa [one_mul])

end Measures

/-! ### Screen fields -/

/-- The norms of a smooth screen field on the graph faces of a prefix. The constant depends only on
the comparison of the graph metric, and is chosen before the prefix, its labels and the field. -/
theorem exists_screen_bounds {K : ℝ} (hK : 2 ≤ K) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {S Λ D : ℝ} {T : TransportedDatum S} {h : UniformDatum T Λ} {o : T.slab.Oriented}
      (L : PrefixLabels h o), L.Comparison D → ∀ (σ : Sign) (θ : Sphere),
        (L.graphChart σ θ).Comparison K → ∀ (c : ℝ) {k : ℕ} {F : SlotField k},
          (T.phase σ).ScreenTensor θ F →
      (∀ q : ℝ≥0∞, 2 ≤ q → q ≤ 6 → eLpNorm (fieldLength T σ θ F) q (ownFace T σ θ c S) ≤
        ENNReal.ofReal C * faceEnergy T σ θ c S F) ∧
      ∀ t ∈ Icc 0 S, eLpNorm (fun x => fieldLength T σ θ F (t,x)) 4 (faceArea T σ θ c t) ≤
        ENNReal.ofReal C * faceEnergy T σ θ c S F := by
  obtain ⟨C,hC,hb⟩ := exists_plane_bounds (one_le_two.trans hK)
  refine ⟨2 * C,by linarith,?_⟩
  intro S Λ D T h o L H σ θ hG c k F hF
  have hs := (L.graphChart σ θ).planeField_smooth c hF
  obtain ⟨h₁,h₂⟩ := hb (graphPlane L H σ θ c hG hK) hs
  rw [graphPlane_energy L H σ θ c hG hK hF] at h₁ h₂
  have hc : ENNReal.ofReal (2 * C) = 2 * ENNReal.ofReal C := by
    rw [ENNReal.ofReal_mul zero_le_two]
    norm_num
  refine ⟨fun q hq hq' => ?_,fun t ht => ?_⟩
  · have hi : q ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hq'
    refine (eLpNorm_own_le h σ θ c _ (one_le_two.trans hq) hi).trans ?_
    rw [hc,mul_assoc]
    refine mul_le_mul_right ?_ 2
    have h₃ := h₁ q hq hq'
    rw [graphPlane_bulk_field L H σ θ c hG hK F q] at h₃
    exact h₃
  · have h₃ := h₂ t ht
    rw [graphPlane_section_field L H σ θ c hG hK F ht 4] at h₃
    refine h₃.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    linarith

/-! ### The ordinary fields -/

section Six
variable {S : ℝ} (T : TransportedDatum S) (σ : Sign) (θ : Sphere)

theorem nu_joint : (T.phase σ).ScreenField fun p θ => nuField T σ θ p :=
  scalar_joint T σ joint_nu

/-- The lengths of the six fields `χ,ζ,k₁,d,ν,k_P` of the ordinary bounds. -/
def sixLength (i : Fin 6) (q : Event) : ℝ :=
  ![fieldLength T σ θ (chiField T σ θ) q,fieldLength T σ θ (zetaField T σ θ) q,
    fieldLength T σ θ (kappaField T σ θ) q,fieldLength T σ θ (defectField T σ θ) q,
    fieldLength T σ θ (nuField T σ θ) q,fieldLength T σ θ (secondField T σ θ) q] i

theorem sixLength_nonneg (i : Fin 6) (q : Event) : 0 ≤ sixLength T σ θ i q := by
  fin_cases i <;> exact (T.phase σ).size_nonneg _

theorem sixLength_continuousOn (i : Fin 6) :
    ContinuousOn (sixLength T σ θ i) (Icc 0 S ×ˢ univ) := by
  fin_cases i
  · exact joint_length (chi_joint T σ) θ
  · exact joint_length (zeta_joint T σ) θ
  · exact joint_length (kappa_joint T σ) θ
  · exact joint_length (defect_joint T σ) θ
  · exact joint_length (nu_joint T σ) θ
  · exact joint_length (second_joint T σ) θ

theorem coefficient_six (i : Fin 9) {q : Event} (hq : q.1 ∈ Icc 0 S) :
    coefficientLength (T.phase σ) θ i q ≤ 2 * ∑ j, sixLength T σ θ j q := by
  refine (coefficientLength_le (T.phase σ) θ i hq).trans_eq ?_
  have h₁ : sixLength T σ θ 3 q = |((T.phase σ).jet q θ).d| := size_scalar _
  have h₂ : sixLength T σ θ 4 q = |((T.phase σ).jet q θ).nu| := size_scalar _
  rw [Fin.sum_univ_six,h₁,h₂]
  rfl

variable {T σ θ}

/-- Each of the six energies is one of the seven terms of the ordinary sum. -/
theorem six_energies {c a : ℝ} (h : sevenEnergies T σ θ c S ≤ ENNReal.ofReal a) :
    faceEnergy T σ θ c S (chiField T σ θ) ≤ ENNReal.ofReal a ∧
    faceEnergy T σ θ c S (zetaField T σ θ) ≤ ENNReal.ofReal a ∧
    faceEnergy T σ θ c S (kappaField T σ θ) ≤ ENNReal.ofReal a ∧
    faceEnergy T σ θ c S (defectField T σ θ) ≤ ENNReal.ofReal a ∧
    faceEnergy T σ θ c S (nuField T σ θ) ≤ ENNReal.ofReal a ∧
    faceEnergy T σ θ c S (secondField T σ θ) ≤ ENNReal.ofReal a := by
  unfold sevenEnergies at h
  refine ⟨le_trans ?_ h,le_trans ?_ h,le_trans ?_ h,le_trans ?_ h,le_trans ?_ h,le_trans ?_ h⟩
  · exact (((((le_self_add.trans le_self_add).trans le_self_add).trans le_self_add).trans
      le_self_add).trans le_self_add)
  · exact ((((le_add_self.trans le_self_add).trans le_self_add).trans le_self_add).trans
      le_self_add).trans le_self_add
  · exact (((le_add_self.trans le_self_add).trans le_self_add).trans le_self_add).trans le_self_add
  · exact (le_add_self.trans le_self_add).trans le_self_add
  · exact le_add_self.trans le_self_add
  · exact le_add_self

end Six

/-! ### The first coefficients -/

/-- The own and section norms of the first coefficients of `u_-` under the ordinary bounds. The
constant is chosen after the comparison K of the graph metric, before the prefix, its labels and the
constant of the ordinary bounds. -/
theorem exists_face_magnitudes {K : ℝ} (hK : 2 ≤ K) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {S Λ D Co η : ℝ} {T : TransportedDatum S} {h : UniformDatum T Λ} {o : T.slab.Oriented}
      {L : PrefixLabels h o}, L.Comparison D → (∀ θ, (L.graphChart minus θ).Comparison K) →
        OrdinaryBounds L Co η →
      (∀ (i : Fin 9) (q : ℝ≥0∞), 2 ≤ q → q ≤ 6 →
        ownNorm T univ q (fun p θ => coefficientLength (T.phase minus) θ i p) ≤
          ENNReal.ofReal (C * (Co*η))) ∧
      sectionNorm T univ 4 (fun p θ => slopeLength (T.phase minus) θ p) ≤
        ENNReal.ofReal (C * (Co*η)) ∧
      ownNorm T univ 2 (fun p θ => slopeScreen (T.phase minus) θ p) +
        ownNorm T univ 2 (fun p θ => slopeNull (T.phase minus) θ p) ≤
          ENNReal.ofReal (C * (Co*η)) := by
  obtain ⟨C,hC,hb⟩ := exists_screen_bounds hK
  refine ⟨24 * C,by linarith,?_⟩
  intro S Λ D Co η T h o L H hG B
  have h₀ : 0 ≤ C := zero_le_one.trans hC
  set e : ℝ≥0∞ := ENNReal.ofReal (Co*η) with he
  have h₆ : ENNReal.ofReal (24 * C * (Co*η)) = 24 * (ENNReal.ofReal C * e) := by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat,mul_assoc]
  have hbox : MeasurableSet (Icc 0 S ×ˢ (univ : Set Space)) := measurableSet_Icc.prod .univ
  have hm (θ : Sphere) (c : ℝ) {m : Event → ℝ} (hm : ContinuousOn m (Icc 0 S ×ˢ univ)) :
      AEStronglyMeasurable m (ownFace T minus θ c S) := by
    have h₁ : AEStronglyMeasurable m ((ownFace T minus θ c S).restrict (Icc 0 S ×ˢ univ)) :=
      (hm.aestronglyMeasurable (μ := ownFace T minus θ c S) hbox)
    rwa [ownFace,Measure.restrict_restrict hbox,inter_self] at h₁
  have hs (θ : Sphere) (c : ℝ) {k : ℕ} {G : Event → Sphere → (ℝ × Space) [×k]→L[ℝ] ℝ}
      (hj : (T.phase minus).ScreenField G)
      (h₁ : faceEnergy T minus θ c S (fun p => G p θ) ≤ e) :
      (∀ q : ℝ≥0∞, 2 ≤ q → q ≤ 6 → eLpNorm (fieldLength T minus θ fun p => G p θ) q
        (ownFace T minus θ c S) ≤ ENNReal.ofReal C * e) ∧
      ∀ t ∈ Icc 0 S, eLpNorm (fun x => fieldLength T minus θ (fun p => G p θ) (t,x)) 4
        (faceArea T minus θ c t) ≤ ENNReal.ofReal C * e := by
    have h₂ := hb L H minus θ (hG θ) c (MassiveShear.screen_tensor hj (mem_univ θ))
    exact ⟨fun q hq hq' => (h₂.1 q hq hq').trans (mul_le_mul_right h₁ _),
      fun t ht => (h₂.2 t ht).trans (mul_le_mul_right h₁ _)⟩
  have hE (θ : Sphere) (c : ℝ) := six_energies (B.energies minus θ c)
  have hsix (θ : Sphere) (c : ℝ) (j : Fin 6) (q : ℝ≥0∞) (hq : 2 ≤ q) (hq' : q ≤ 6) :
      eLpNorm (sixLength T minus θ j) q (ownFace T minus θ c S) ≤ ENNReal.ofReal C * e := by
    obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆⟩ := hE θ c
    fin_cases j
    · exact (hs θ c (chi_joint T minus) e₁).1 q hq hq'
    · exact (hs θ c (zeta_joint T minus) e₂).1 q hq hq'
    · exact (hs θ c (kappa_joint T minus) e₃).1 q hq hq'
    · exact (hs θ c (defect_joint T minus) e₄).1 q hq hq'
    · exact (hs θ c (nu_joint T minus) e₅).1 q hq hq'
    · exact (hs θ c (second_joint T minus) e₆).1 q hq hq'
  refine ⟨fun i q hq hq' => ?_,?_,?_⟩
  · rw [ownNorm_signed,h₆]
    refine iSup₂_le fun θ _ => iSup_le fun c => ?_
    have h₁ : eLpNorm (fun p => coefficientLength (T.phase minus) θ i p) q
        (ownFace T minus θ c S) ≤ eLpNorm ((2:ℝ) • ∑ j, sixLength T minus θ j) q
          (ownFace T minus θ c S) := by
      refine eLpNorm_mono_ae ((ownFace_ae T minus θ c).mono fun p hp => ?_)
      rw [Real.norm_of_nonneg (coefficientLength_nonneg _ θ i p),Pi.smul_apply,Finset.sum_apply]
      exact (coefficient_six T minus θ i hp.1).trans (Real.le_norm_self _)
    have h₂ : eLpNorm (∑ j, sixLength T minus θ j) q (ownFace T minus θ c S) ≤
        ∑ j, eLpNorm (sixLength T minus θ j) q (ownFace T minus θ c S) :=
      eLpNorm_sum_le (fun j _ => hm θ c (sixLength_continuousOn T minus θ j))
        (one_le_two.trans hq)
    refine h₁.trans (eLpNorm_const_smul_le.trans ((mul_le_mul_right
      (h₂.trans (Finset.sum_le_sum fun j _ => hsix θ c j q hq hq')) _).trans ?_))
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Real.enorm_of_nonneg zero_le_two,ENNReal.ofReal_ofNat,← mul_assoc]
    exact mul_le_mul_left (by norm_num) _
  · rw [sectionNorm_signed,h₆]
    refine iSup₂_le fun θ _ => iSup₂_le fun t ht => iSup_le fun c => ?_
    have hc {G : Event → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ} (hj : (T.phase minus).ScreenField G) :
        AEStronglyMeasurable (fun x => fieldLength T minus θ (fun p => G p θ) (t,x))
          (faceArea T minus θ c t) :=
      ((joint_length hj θ).comp_continuous (Continuous.prodMk_right t)
        fun x => ⟨ht,mem_univ x⟩).aestronglyMeasurable
    have h₁ : eLpNorm (fun x => slopeLength (T.phase minus) θ (t,x)) 4 (faceArea T minus θ c t) ≤
        eLpNorm ((fun x => fieldLength T minus θ (zetaField T minus θ) (t,x)) +
          fun x => fieldLength T minus θ (kappaField T minus θ) (t,x)) 4
            (faceArea T minus θ c t) := by
      refine eLpNorm_mono fun x => ?_
      have h₀ : 0 ≤ slopeLength (T.phase minus) θ (t,x) := (T.phase minus).size_nonneg _
      rw [Real.norm_of_nonneg h₀]
      exact (slopeLength_le (T.phase minus) θ (t,x)).trans (Real.le_norm_self _)
    obtain ⟨-,e₂,e₃,-⟩ := hE θ c
    refine h₁.trans ((eLpNorm_add_le (hc (zeta_joint T minus)) (hc (kappa_joint T minus))
      (by norm_num)).trans ((add_le_add ((hs θ c (zeta_joint T minus) e₂).2 t ht)
        ((hs θ c (kappa_joint T minus) e₃).2 t ht)).trans ?_))
    rw [← two_mul]
    exact mul_le_mul_left (by norm_num) _
  · have hd (θ : Sphere) (c : ℝ) {m : Event → ℝ} {k : ℕ} {G G' : SlotField k}
        (h₁ : ∀ p : Event, p.1 ∈ Icc 0 S → |m p| ≤
          (T.phase minus).size p θ (G p) + (T.phase minus).size p θ (G' p))
        (c₁ : ContinuousOn (fun p => (T.phase minus).size p θ (G p)) (Icc 0 S ×ˢ univ))
        (c₂ : ContinuousOn (fun p => (T.phase minus).size p θ (G' p)) (Icc 0 S ×ˢ univ))
        (b₁ : bulkNorm T minus θ c S 2 G ≤ e) (b₂ : bulkNorm T minus θ c S 2 G' ≤ e) :
        eLpNorm m 2 (ownFace T minus θ c S) ≤ 4 * e := by
      have h₂ : eLpNorm m 2 (ownFace T minus θ c S) ≤
          eLpNorm ((fun p => (T.phase minus).size p θ (G p)) +
            fun p => (T.phase minus).size p θ (G' p)) 2 (ownFace T minus θ c S) :=
        eLpNorm_mono_ae ((ownFace_ae T minus θ c).mono fun p hp =>
          (h₁ p hp.1).trans (Real.le_norm_self _))
      refine h₂.trans ((eLpNorm_add_le (hm θ c c₁) (hm θ c c₂) one_le_two).trans ?_)
      refine (add_le_add ((eLpNorm_own_le h minus θ c _ one_le_two (by norm_num)).trans
        (mul_le_mul_right b₁ 2)) ((eLpNorm_own_le h minus θ c _ one_le_two (by norm_num)).trans
          (mul_le_mul_right b₂ 2))).trans_eq ?_
      rw [← two_mul,← mul_assoc]
      norm_num
    have hB (θ : Sphere) (c : ℝ) {k : ℕ} {F : SlotField k} (hF : faceEnergy T minus θ c S F ≤ e) :
        bulkNorm T minus θ c S 2 (nablaP (T.phase minus) θ F) ≤ e ∧
          bulkNorm T minus θ c S 2 (nablaL (T.phase minus) θ F) ≤ e := by
      unfold faceEnergy at hF
      exact ⟨(((le_add_self.trans le_self_add).trans le_self_add).trans le_self_add).trans hF,
        ((le_add_self.trans le_self_add).trans le_self_add).trans hF⟩
    have hz := joint_derivatives (zeta_joint T minus)
    have hk := joint_derivatives (kappa_joint T minus)
    have a₁ : ownNorm T univ 2 (fun p θ => slopeScreen (T.phase minus) θ p) ≤ 4 * e := by
      rw [ownNorm_signed]
      refine iSup₂_le fun θ _ => iSup_le fun c => ?_
      obtain ⟨-,e₂,e₃,-⟩ := hE θ c
      refine hd θ c (fun p hp => ?_) (joint_length hz.1 θ) (joint_length hk.1 θ) (hB θ c e₂).1
        (hB θ c e₃).1
      have h₀ : 0 ≤ slopeScreen (T.phase minus) θ p := (T.phase minus).size_nonneg _
      rw [abs_of_nonneg h₀]
      exact (slope_derivatives θ hp).1
    have a₂ : ownNorm T univ 2 (fun p θ => slopeNull (T.phase minus) θ p) ≤ 4 * e := by
      rw [ownNorm_signed]
      refine iSup₂_le fun θ _ => iSup_le fun c => ?_
      obtain ⟨-,e₂,e₃,-⟩ := hE θ c
      refine hd θ c (fun p hp => ?_) (joint_length hz.2 θ) (joint_length hk.2 θ) (hB θ c e₂).2
        (hB θ c e₃).2
      have h₀ : 0 ≤ slopeNull (T.phase minus) θ p := (T.phase minus).size_nonneg _
      rw [abs_of_nonneg h₀]
      exact (slope_derivatives θ hp).2
    refine (add_le_add a₁ a₂).trans ?_
    have hC' : (1:ℝ≥0∞) ≤ ENNReal.ofReal C := ENNReal.one_le_ofReal.mpr hC
    rw [h₆,← two_mul,← mul_assoc]
    refine mul_le_mul' (by norm_num) ?_
    exact (one_mul e).symm.trans_le (mul_le_mul_left hC' e)

end Curvature.Aggregation.PrefixData
