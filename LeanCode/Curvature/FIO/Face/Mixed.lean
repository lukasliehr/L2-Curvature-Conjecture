import Curvature.FIO.Face.Density
import Curvature.Optical.AngularGeometry.MixedProduct

/-!
# Mixed products on an optical face

Lemma `st:fd140-1:mixed-products`. In the transported chart the face measure is `J dt dy` with
`J ≤ K`. The transported product lemma bounds `‖XZ‖₂` by `K^{1/2}` times the two mixed norms. For
`X = 1` the norm in `L^∞_y L²_t` is `S^{1/2} ≤ 1`. The functions are Borel on the face with values
in `[0,∞]`, so finiteness of the mixed norms is not needed for the inequalities.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.FIO.Face

open Angular (Space Sphere)
open Optical Optical.AngularGeometry
open Optical.Buffer (BufferSlab)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

/-- The level `H_z = u⁻¹(z)` in the closed slab. -/
def levelSet {S K : ℝ} (B : BufferSlab S K) (θ : Sphere) (z : ℝ) : Set (ℝ × Space) :=
  PhaseSlab.sheet B.phase z θ

/-- A Borel function on the level has a Borel extension. -/
theorem levelSet_indicator {S K : ℝ} (B : BufferSlab S K) (θ : Sphere) (z : ℝ)
    {F : ℝ × Space → ℝ≥0∞} (hF : Measurable ((levelSet B θ z).restrict F)) :
    Measurable ((levelSet B θ z).indicator F) := by
  refine measurable_of_restrict_of_restrict_compl (s := levelSet B θ z)
    (PhaseSlab.sheet_measurable B.phase (mem_univ θ) z) ?_ ?_
  · have he : (levelSet B θ z).restrict ((levelSet B θ z).indicator F) =
        (levelSet B θ z).restrict F := funext fun x => indicator_of_mem x.property F
    rwa [he]
  · have he : (levelSet B θ z)ᶜ.restrict ((levelSet B θ z).indicator F) = fun _ => 0 :=
      funext fun x => indicator_of_notMem x.property F
    rw [he]
    exact measurable_const

namespace OpticalFace

variable {S K : ℝ} {B : BufferSlab S K} {θ : Sphere} (C : OpticalFace B θ) (z : ℝ)
  {F X Z : ℝ × Space → ℝ≥0∞} {w : ℝ × R₂}

theorem chart_mem (hw : w.1 ∈ Icc 0 S) : C.chart z w ∈ levelSet B θ z :=
  ⟨hw,C.level w.1 hw (z,w.2)⟩

/-- A Borel function on the level is a Borel function in the transported chart. -/
theorem exists_pullback (hF : Measurable ((levelSet B θ z).restrict F)) :
    ∃ G : ℝ × R₂ → ℝ≥0∞, Measurable G ∧
      ∀ w ∈ Icc 0 S ×ˢ (univ : Set R₂), G w = F (C.chart z w) := by
  let q : ℝ × R₂ → ℝ × R₂ := fun w => ((projIcc 0 S B.pos.le w.1).val,w.2)
  have hq : ∀ w, q w ∈ Icc 0 S ×ˢ (univ : Set R₂) := fun w =>
    ⟨(projIcc 0 S B.pos.le w.1).property,mem_univ _⟩
  have hc : Continuous fun w => C.chart z (q w) :=
    (C.chart_continuous z).comp_continuous
      ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
        continuous_snd) hq
  refine ⟨fun w => (levelSet B θ z).indicator F (C.chart z (q w)),
    (levelSet_indicator B θ z hF).comp hc.measurable,fun w hw => ?_⟩
  have he : q w = w := by
    change ((projIcc 0 S B.pos.le w.1).val,w.2) = w
    rw [projIcc_of_mem B.pos.le hw.1]
  change (levelSet B θ z).indicator F (C.chart z (q w)) = _
  rw [he]
  exact indicator_of_mem (C.chart_mem z hw.1) F

/-- The norm of `L²(H_z,dt dA_t)` is the norm of `L²(J dt dy)` in the transported chart. -/
theorem norm_two (hF : Measurable ((levelSet B θ z).restrict F)) : norm B θ z 2 F =
    ChartNorm.two.eval S (C.density z) fun w => F (C.chart z w) := by
  have h1 : F =ᵐ[measure B θ z] (levelSet B θ z).indicator F :=
    (PhaseSlab.face_ae B.phase (mem_univ θ) z).mono fun p hp => (indicator_of_mem hp F).symm
  have hm := levelSet_indicator B θ z hF
  have hc : AEMeasurable (C.chart z) (weighted S (C.density z)) :=
    (C.chart_aemeasurable z).mono_ac (withDensity_absolutelyContinuous _ _)
  have h2 : (levelSet B θ z).indicator F ∘ C.chart z =ᵐ[weighted S (C.density z)]
      fun w => F (C.chart z w) :=
    ae_weighted (ChartNorm.ae_chart fun w hw => indicator_of_mem (C.chart_mem z hw.1) F)
  rw [norm,eLpNorm_congr_ae h1,C.face_measure z,eLpNorm_map_measure hm.aestronglyMeasurable hc,
    eLpNorm_congr_ae h2,ChartNorm.eval,power_two]

/-- **Lemma** `st:fd140-1:mixed-products`, second estimate. For nonnegative Borel functions on the
level, `‖XZ‖₂ ≤ K^{1/2} ‖X‖_{L^∞_y L²_t} ‖Z‖_{L²_y L^∞_t}`. -/
theorem mixed_product (hX : Measurable ((levelSet B θ z).restrict X))
    (hZ : Measurable ((levelSet B θ z).restrict Z)) : norm B θ z 2 (fun p => X p * Z p) ≤
      ENNReal.ofReal K ^ (1/2:ℝ) * (C.normQ z X * C.normS z Z) := by
  obtain ⟨a,ha,he⟩ := C.exists_pullback z hX
  obtain ⟨b,hb,hf⟩ := C.exists_pullback z hZ
  have h := Optical.AngularGeometry.mixed_product (J := C.density z) (M := K)
    (fun w hw => (C.density_bounds z hw.1 w.2).2.2) hb ha
  have h1 : ChartNorm.S.eval S (C.density z) b = C.normS z Z :=
    ChartNorm.congr _ (ChartNorm.ae_chart fun w hw => (hf w hw).trans (enorm_eq_self _).symm)
  have h2 : ChartNorm.Q.eval S (C.density z) a = C.normQ z X :=
    ChartNorm.congr _ (ChartNorm.ae_chart fun w hw => (he w hw).trans (enorm_eq_self _).symm)
  have h3 : norm B θ z 2 (fun p => X p * Z p) =
      ChartNorm.two.eval S (C.density z) fun w => b w * a w := by
    rw [C.norm_two z (F := fun p => X p * Z p) (hX.mul hZ)]
    refine ChartNorm.congr _ (ChartNorm.ae_chart fun w hw => ?_)
    change X (C.chart z w) * Z (C.chart z w) = b w * a w
    rw [he w hw,hf w hw,mul_comm]
  rw [h3,mul_comm (C.normQ z X),← h1,← h2]
  exact h

theorem normQ_one : C.normQ z (fun _ => (1:ℝ≥0∞)) ≤ 1 := by
  refine essSup_le_of_ae_le _ (.of_forall fun y => ?_)
  change (∫⁻ _ : ℝ, ‖(1:ℝ≥0∞)‖ₑ ^ (2:ℝ) ∂Sharp.time S) ^ (1/2:ℝ) ≤ 1
  rw [enorm_eq_self,ENNReal.one_rpow,lintegral_one,Sharp.time,Measure.restrict_apply_univ,
    Real.volume_Icc,sub_zero]
  exact ENNReal.rpow_le_one (ENNReal.ofReal_le_one.mpr B.S_le) (by norm_num)

/-- **Lemma** `st:fd140-1:mixed-products`, first estimate. For a nonnegative Borel function on the
level, `‖Z‖₂ ≤ K^{1/2} ‖Z‖_{L²_y L^∞_t}`. -/
theorem mixed_bound (hZ : Measurable ((levelSet B θ z).restrict Z)) :
    norm B θ z 2 Z ≤ ENNReal.ofReal K ^ (1/2:ℝ) * C.normS z Z := by
  have h := C.mixed_product z (X := fun _ => 1) measurable_const hZ
  simp only [one_mul] at h
  exact h.trans (mul_le_mul_right (mul_le_of_le_one_left' (C.normQ_one z)) _)

/-- With finite mixed norms the norms in `L²(H_z)` are finite. -/
theorem mixed_finite (hX : Measurable ((levelSet B θ z).restrict X))
    (hZ : Measurable ((levelSet B θ z).restrict Z)) (h₁ : C.normS z Z < ⊤) (h₂ : C.normQ z X < ⊤) :
    norm B θ z 2 Z < ⊤ ∧ norm B θ z 2 (fun p => X p * Z p) < ⊤ := by
  have hK : ENNReal.ofReal K ^ (1/2:ℝ) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  exact ⟨(C.mixed_bound z hZ).trans_lt (ENNReal.mul_lt_top hK h₁),
    (C.mixed_product z hX hZ).trans_lt (ENNReal.mul_lt_top hK (ENNReal.mul_lt_top h₂ h₁))⟩

end OpticalFace
end Curvature.FIO.Face
