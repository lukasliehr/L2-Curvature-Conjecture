import Curvature.Optical.Buffer.FaceCompare

/-!
# Transferring section estimates to faces

Lemma `st:fd115-1:face-norm`. The norms at one angle are suprema over all levels, on the faces with
`dt dA_t` and on the sections with `dA_t`. Tonelli's formula and `S ≤ 1` bound the first by the
second for every finite exponent. The balls of integer radius have finite measure on every face,
since their area on the sections is bounded uniformly in time.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Buffer.BufferSlab

open Angular (Space Sphere)
open PhaseSlab (face sectionArea)

variable {S Λ A : ℝ} (B : BufferSlab S Λ) (p : ℝ≥0∞) (θ : Sphere)

/-- The supremum over all levels of the `Lᵖ(dt dA_t)` norms on the faces at the angle ω. -/
def ownNorm (F : ℝ × Space → ℝ≥0∞) : ℝ≥0∞ := ⨆ v, eLpNorm F p (face B.phase v θ)

/-- The supremum over all times and levels of the `Lᵖ(dA_t)` norms on the sections. -/
def secNorm (F : ℝ × Space → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ t ∈ Icc 0 S, ⨆ v, eLpNorm (fun x => F (t,x)) p (sectionArea B.phase t v θ)

variable {B p θ} {F ℓ ℓ₁ ℓ₂ : ℝ × Space → ℝ≥0∞} {U : Set (ℝ × Space)}

/-- A function that is Borel on the slab has a Borel restriction to every Borel subset. -/
theorem indicator_measurable (hU : MeasurableSet U) (hs : U ⊆ Icc 0 S ×ˢ univ)
    (hF : Measurable ((Icc (0:ℝ) S ×ˢ (univ : Set Space)).restrict F)) :
    Measurable (U.indicator F) := by
  refine measurable_of_restrict_of_restrict_compl hU ?_ ?_
  · have h1 : U.restrict (U.indicator F) =
        (Icc (0:ℝ) S ×ˢ (univ : Set Space)).restrict F ∘ inclusion hs :=
      funext fun q => indicator_of_mem q.2 F
    rw [h1]
    exact hF.comp (measurable_inclusion hs)
  · have h1 : Uᶜ.restrict (U.indicator F) = fun _ => 0 := funext fun q => indicator_of_notMem q.2 F
    rw [h1]
    exact measurable_const

theorem face_mem (v : ℝ) (θ : Sphere) :
    ∀ᵐ q ∂face B.phase v θ, q ∈ Icc 0 S ×ˢ (univ : Set Space) := by
  filter_upwards [PhaseSlab.face_ae B.phase (mem_univ θ) v] with q hq using ⟨hq.1,mem_univ _⟩

/-- The face norms are bounded by the section norms for every finite exponent. -/
theorem ownNorm_le_secNorm (hp : p ≠ 0) (hp' : p ≠ ⊤) (hF : Measurable F) :
    B.ownNorm p θ F ≤ B.secNorm p θ F := by
  refine iSup_le fun v => ?_
  have h0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  have hm : Measurable fun q => ‖F q‖ₑ ^ p.toReal := hF.enorm.pow_const _
  have h1 : ∫⁻ q, ‖F q‖ₑ ^ p.toReal ∂face B.phase v θ ≤ B.secNorm p θ F ^ p.toReal := by
    rw [PhaseSlab.lintegral_face B.phase hm v θ]
    calc _ ≤ ∫⁻ _ in Icc 0 S, B.secNorm p θ F ^ p.toReal := by
          refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
          have h2 : eLpNorm (fun x => F (t,x)) p (sectionArea B.phase t v θ) ≤ B.secNorm p θ F :=
            (le_iSup (fun v => eLpNorm (fun x => F (t,x)) p (sectionArea B.phase t v θ)) v).trans
              (le_iSup₂ (f := fun t (_ : t ∈ Icc 0 S) => ⨆ v,
                eLpNorm (fun x => F (t,x)) p (sectionArea B.phase t v θ)) t ht)
          have h3 := ENNReal.rpow_le_rpow h2 h0.le
          rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp',← ENNReal.rpow_mul,
            one_div_mul_cancel h0.ne',ENNReal.rpow_one] at h3
      _ = B.secNorm p θ F ^ p.toReal * ENNReal.ofReal S := by
          rw [setLIntegral_const,Real.volume_Icc,sub_zero]
      _ ≤ _ := by
          refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal B.S_le) _).trans_eq ?_
          rw [ENNReal.ofReal_one,mul_one]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp']
  refine (ENNReal.rpow_le_rpow h1 (one_div_nonneg.mpr h0.le)).trans_eq ?_
  rw [← ENNReal.rpow_mul,mul_one_div_cancel h0.ne',ENNReal.rpow_one]

/-- `st:fd115-1:face-norm`, the transfer for `p = 2,4`, for a Borel set `D ⊂ ℳ` and a Borel function
on the slab. -/
theorem face_norm (hp : p = 2 ∨ p = 4) (hU : MeasurableSet U) (hs : U ⊆ Icc 0 S ×ˢ univ)
    (hF : Measurable ((Icc (0:ℝ) S ×ˢ (univ : Set Space)).restrict F)) :
    B.ownNorm p θ (U.indicator F) ≤ B.secNorm p θ (U.indicator F) := by
  have h := indicator_measurable hU hs hF
  rcases hp with rfl | rfl
  · exact ownNorm_le_secNorm (by norm_num) (by norm_num) h
  · exact ownNorm_le_secNorm (by norm_num) (by norm_num) h

/-- Every section measure is sigma-finite, also at times outside the slab where it is zero. -/
theorem section_sigmaFinite (B : BufferSlab S Λ) (t v : ℝ) (θ : Sphere) :
    SigmaFinite (sectionArea B.phase t v θ) := (PhaseSlab.sectionArea_properties B.phase t v θ).2

/-- Every face measure is sigma-finite. -/
theorem face_sigmaFinite (h : B.Charts A) (v : ℝ) (θ : Sphere) :
    SigmaFinite (face B.phase v θ) := by
  let f : Face := ⟨v,θ,PhaseSlab.planeBasis θ⟩
  have hb (n : ℕ) : face B.phase v θ {q | ‖q.2‖ ≤ n} < ⊤ := by
    have hm : MeasurableSet {q : ℝ × Space | ‖q.2‖ ≤ n} :=
      measurableSet_le measurable_snd.norm measurable_const
    rw [← lintegral_indicator_one hm,
      PhaseSlab.lintegral_face B.phase (measurable_one.indicator hm) v θ]
    refine lt_of_le_of_lt (b := ∫⁻ _ in Icc 0 S, ENNReal.ofReal (4 * A^4 * Λ * (n:ℝ)^2)) ?_ ?_
    · refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
      have hm' : MeasurableSet {x : Space | ‖x‖ ≤ n} :=
        measurableSet_le measurable_norm measurable_const
      refine le_trans (le_of_eq ?_) (f.area_ball h ht (Nat.cast_nonneg n))
      rw [← lintegral_indicator_one hm']
      rfl
    · rw [setLIntegral_const,Real.volume_Icc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  exact ⟨⟨{ set := fun n => {q | ‖q.2‖ ≤ n}
            set_mem := fun _ => mem_univ _
            finite := hb
            spanning := eq_univ_of_forall fun q => mem_iUnion.mpr (exists_nat_ge ‖q.2‖) }⟩⟩

/-- Monotonicity under pointwise comparison of the lengths on the slab. -/
theorem norms_mono (h : ∀ q ∈ Icc 0 S ×ˢ (univ : Set Space), ℓ₁ q ≤ ℓ₂ q) :
    B.ownNorm p θ ℓ₁ ≤ B.ownNorm p θ ℓ₂ ∧ B.secNorm p θ ℓ₁ ≤ B.secNorm p θ ℓ₂ := by
  refine ⟨iSup_mono fun v => eLpNorm_mono_enorm_ae ?_,iSup₂_mono fun t ht => iSup_mono fun v =>
    eLpNorm_mono_enorm fun x => h (t,x) ⟨ht,mem_univ _⟩⟩
  filter_upwards [face_mem v θ] with q hq using h q hq

/-- The triangle inequality for lengths with `ℓ ≤ ℓ₁ + ℓ₂` on the slab. -/
theorem norms_add_le (hp : 1 ≤ p) (h₁ : Measurable ℓ₁) (h₂ : Measurable ℓ₂)
    (h : ∀ q ∈ Icc 0 S ×ˢ (univ : Set Space), ℓ q ≤ ℓ₁ q + ℓ₂ q) :
    B.ownNorm p θ ℓ ≤ B.ownNorm p θ ℓ₁ + B.ownNorm p θ ℓ₂ ∧
      B.secNorm p θ ℓ ≤ B.secNorm p θ ℓ₁ + B.secNorm p θ ℓ₂ := by
  obtain ⟨h3,h4⟩ := norms_mono (B := B) (p := p) (θ := θ) h
  refine ⟨h3.trans (iSup_le fun v => ?_),h4.trans (iSup₂_le fun t ht => iSup_le fun v => ?_)⟩
  · exact (eLpNorm_add_le h₁.aestronglyMeasurable h₂.aestronglyMeasurable hp).trans
      (add_le_add (le_iSup (fun v => eLpNorm ℓ₁ p (face B.phase v θ)) v)
        (le_iSup (fun v => eLpNorm ℓ₂ p (face B.phase v θ)) v))
  · have k₁ : Measurable fun x => ℓ₁ (t,x) := h₁.comp measurable_prodMk_left
    have k₂ : Measurable fun x => ℓ₂ (t,x) := h₂.comp measurable_prodMk_left
    exact (eLpNorm_add_le k₁.aestronglyMeasurable k₂.aestronglyMeasurable hp).trans
      (add_le_add
        (le_iSup₂_of_le (f := fun t (_ : t ∈ Icc 0 S) => ⨆ v,
          eLpNorm (fun x => ℓ₁ (t,x)) p (sectionArea B.phase t v θ)) t ht
            (le_iSup (fun v => eLpNorm (fun x => ℓ₁ (t,x)) p (sectionArea B.phase t v θ)) v))
        (le_iSup₂_of_le (f := fun t (_ : t ∈ Icc 0 S) => ⨆ v,
          eLpNorm (fun x => ℓ₂ (t,x)) p (sectionArea B.phase t v θ)) t ht
            (le_iSup (fun v => eLpNorm (fun x => ℓ₂ (t,x)) p (sectionArea B.phase t v θ)) v)))

/-- `st:fd115-1:face-norm` for arrays. The length of a field at a point is the Euclidean norm of its
components `c_q(F(q))` in the orthonormal frames of its slots. For Borel components the suprema at
`p = 2` satisfy the triangle inequality and are monotone in the lengths. -/
theorem array_norms {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]
    (c : ℝ × Space → V →ₗ[ℝ] EuclideanSpace ℝ ι) {F G : ℝ × Space → V}
    (hU : MeasurableSet U) (hs : U ⊆ Icc 0 S ×ˢ univ)
    (hF : Measurable ((Icc (0:ℝ) S ×ˢ (univ : Set Space)).restrict fun q => c q (F q)))
    (hG : Measurable ((Icc (0:ℝ) S ×ˢ (univ : Set Space)).restrict fun q => c q (G q))) :
    (B.ownNorm 2 θ (U.indicator fun q => ‖c q (F q + G q)‖ₑ) ≤
        B.ownNorm 2 θ (U.indicator fun q => ‖c q (F q)‖ₑ) +
          B.ownNorm 2 θ (U.indicator fun q => ‖c q (G q)‖ₑ) ∧
      B.secNorm 2 θ (U.indicator fun q => ‖c q (F q + G q)‖ₑ) ≤
        B.secNorm 2 θ (U.indicator fun q => ‖c q (F q)‖ₑ) +
          B.secNorm 2 θ (U.indicator fun q => ‖c q (G q)‖ₑ)) ∧
    ((∀ q ∈ U, ‖c q (F q)‖ ≤ ‖c q (G q)‖) →
      B.ownNorm 2 θ (U.indicator fun q => ‖c q (F q)‖ₑ) ≤
          B.ownNorm 2 θ (U.indicator fun q => ‖c q (G q)‖ₑ) ∧
        B.secNorm 2 θ (U.indicator fun q => ‖c q (F q)‖ₑ) ≤
          B.secNorm 2 θ (U.indicator fun q => ‖c q (G q)‖ₑ)) := by
  refine ⟨norms_add_le (by norm_num)
    (indicator_measurable (F := fun q => ‖c q (F q)‖ₑ) hU hs hF.enorm)
    (indicator_measurable (F := fun q => ‖c q (G q)‖ₑ) hU hs hG.enorm) fun q _ => ?_,
    fun h => norms_mono fun q _ => ?_⟩
  · by_cases hq : q ∈ U
    · rw [indicator_of_mem hq,indicator_of_mem hq,indicator_of_mem hq,map_add]
      exact enorm_add_le _ _
    · rw [indicator_of_notMem hq]
      exact zero_le
  · by_cases hq : q ∈ U
    · rw [indicator_of_mem hq,indicator_of_mem hq]
      exact enorm_le_iff_norm_le.mpr (h q hq)
    · rw [indicator_of_notMem hq]
      exact zero_le

end Curvature.Optical.Buffer.BufferSlab
