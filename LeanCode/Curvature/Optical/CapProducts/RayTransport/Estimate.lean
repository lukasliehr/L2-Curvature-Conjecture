import Curvature.Optical.CapProducts.RayTransport.Amplitudes
import Curvature.Optical.CapProducts.RayTransport.Coefficient
import Curvature.Optical.CapProducts.RayTransport.Remainder
import Curvature.Optical.CapProducts.WeightedSources.Estimate

/-!
# The centre coefficient and the combined remainder

Lemma `st:fd136-5:transport-coefficients`. The operator norm of the endomorphism `𝖡_ν` is at most
`|χ_ν| + |d_ν| + √2(|d_ν| + |κ̄_ν|)`, and the area norms of the three lengths add up to `H_ray η`.
The combined remainder `𝓔_{J,k}` costs `E_J δ M^k(1+k)` on the own faces of the cap. One application
of the coarea estimate costs `C_co Λδ`, and `Λδ² = c_*²`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.CapProducts

open Aggregation (transportEnd)
open Aggregation.PhaseTransport (cx remainder)
open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open Buffer Buffer.BufferSlab Buffer.FixedData
open Dispersive.Rays (joint_d joint_kappaBar)
open PhaseSlab (size size_nonneg vsize cutWeight)

section Size

variable {q : FixedChoices} {S η : ℝ} (D : FixedData q S η) {r : ℕ}

theorem frame_continuousOn (i : Fin 4) : ContinuousOn (D.frame.vec i) (region S) :=
  (vector_contDiff (D.frame.vec_smooth i)).continuousOn

/-- The observer length of a continuous tensor field is continuous on the slab. -/
theorem size_continuousOn {T : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℂ}
    (hT : ContinuousOn T (region S)) :
    ContinuousOn (fun p => size D.slab p (T p)) (region S) := by
  have h1 : ContinuousOn (fun p => √(∑ I : Fin r → Fin 4,
      ‖T p fun i => D.frame.vec (I i) p‖^2)) (region S) :=
    (continuousOn_finsetSum _ fun I _ => ((hT.eval (continuousOn_pi.mpr fun i =>
      frame_continuousOn D (I i))).norm).pow 2).sqrt
  refine h1.congr fun p hp => ?_
  rw [← frameArray_norm D hp,EuclideanSpace.norm_eq]
  rfl

theorem real_size_continuousOn {T : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ}
    (hT : ContinuousOn T (region S)) :
    ContinuousOn (fun p => size D.slab p (T p)) (region S) :=
  (size_continuousOn D (cx.continuous.comp_continuousOn hT)).congr fun p hp =>
    (size_cx D.slab hp.1 (T p)).symm

theorem enorm_measurable {f : ℝ × Space → ℝ} (hf : ContinuousOn f (region S)) :
    Measurable ((region S).restrict fun p => ‖f p‖ₑ) :=
  (continuousOn_iff_continuous_restrict.mp hf).enorm.measurable

theorem ofReal_measurable {f : ℝ × Space → ℝ} (hf : ContinuousOn f (region S)) :
    Measurable ((region S).restrict fun p => ENNReal.ofReal (f p)) :=
  (ENNReal.continuous_ofReal.comp (continuousOn_iff_continuous_restrict.mp hf)).measurable

end Size

section Rays

variable {S Λ₀ : ℝ} {B : BufferSlab S Λ₀} {ν : Sphere} {F G : ℝ × Space → ℝ≥0∞}

/-- The mixed norms along the centre rays only see the slab. -/
theorem rayMixed_mono (h : ∀ p ∈ region S, F p ≤ G p) (q r : ℝ≥0∞) :
    B.rayMixed ν q r F ≤ B.rayMixed ν q r G := by
  refine eLpNorm_mono_enorm fun z => ?_
  refine eLpNorm_mono_enorm_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using h _ ⟨ht,mem_univ _⟩

/-- The triangle inequality for the area norm of Borel lengths. -/
theorem areaQ_add (hB : B.Charts 2) (hF : Measurable ((region S).restrict F))
    (hG : Measurable ((region S).restrict G)) :
    B.areaQ ν (fun p => F p + G p) ≤ B.areaQ ν F + B.areaQ ν G := by
  obtain ⟨F',hF',eF,-⟩ := slab_extension B hF
  obtain ⟨G',hG',eG,-⟩ := slab_extension B hG
  have h1 : B.areaQ ν (fun p => F p + G p) = B.areaQ ν (fun p => F' p + G' p) :=
    rayMixed_congr (fun p hp => by rw [eF p hp,eG p hp]) ⊤ 2
  have h2 : B.areaQ ν F' = B.areaQ ν F := rayMixed_congr eF ⊤ 2
  have h3 : B.areaQ ν G' = B.areaQ ν G := rayMixed_congr eG ⊤ 2
  rw [h1,← h2,← h3]
  simp only [areaQ,rayMixed,eLpNorm_exponent_top]
  refine le_trans (essSup_mono_ae (Eventually.of_forall fun z => ?_)) (ENNReal.essSup_add_le _ _)
  exact eLpNorm_add_le (hB.ray_aemeasurable hF' z.2).aestronglyMeasurable
    (hB.ray_aemeasurable hG' z.2).aestronglyMeasurable one_le_two

end Rays

section Coefficient

variable {q : RayChoices} {S η : ℝ} (D : RayData q S η) (ν : Sphere)

theorem d_continuous : ContinuousOn (D.dScalar ν) (region S) :=
  PhaseSlab.smooth_continuousOn (PhaseSlab.joint_slab (joint_d (P := D.phase)) (mem_univ ν))

omit D in
/-- A continuous field on the slab and all angles is continuous at one angle. -/
theorem angle_on {F : Type*} [TopologicalSpace F] {f : (ℝ × Space) × Sphere → F}
    (hf : ContinuousOn f (region S ×ˢ univ)) : ContinuousOn (fun p => f (p,ν)) (region S) := by
  have h : ContinuousOn (fun p : ℝ × Space => (p,ν)) (region S) :=
    continuousOn_id.prodMk continuousOn_const
  exact ContinuousOn.comp (g := f) (f := fun p : ℝ × Space => (p,ν)) (s := region S)
    (t := region S ×ˢ univ) hf h fun p hp => ⟨hp,mem_univ ν⟩

theorem kappa_joint : ContinuousOn (fun z : (ℝ × Space) × Sphere => one (D.phase.jet z.1 z.2).U)
    (region S ×ˢ univ) := joint_tensor_on D.toBufferSlab joint_kappaBar

theorem kappa_continuous : ContinuousOn (fun p => D.covLength p (D.kappaBar ν p)) (region S) := by
  have h := angle_on ν (kappa_joint D)
  exact real_size_continuousOn D.toFixedData h

theorem endBound_continuous : ContinuousOn (endBound D.toBufferSlab ν) (region S) :=
  ((D.chi_length_continuous D.frame ν).add (d_continuous D ν).abs).add
    (continuousOn_const.mul ((d_continuous D ν).abs.add (kappa_continuous D ν)))

/-- The area norm of the bound of the endomorphism `𝖡_ν` along the centre rays. -/
theorem endBound_area : D.areaQ ν (fun p => ENNReal.ofReal (endBound D.toBufferSlab ν p)) ≤
    ENNReal.ofReal (5*q.Hray*η) := by
  let f (p : ℝ × Space) : ℝ≥0∞ := ‖D.formLength p (D.chi ν p)‖ₑ
  let g (p : ℝ × Space) : ℝ≥0∞ := ‖D.dScalar ν p‖ₑ
  let h (p : ℝ × Space) : ℝ≥0∞ := ‖D.covLength p (D.kappaBar ν p)‖ₑ
  let F (p : ℝ × Space) : ℝ≥0∞ := f p + g p + h p
  have hf : Measurable ((region S).restrict f) :=
    enorm_measurable (D.chi_length_continuous D.frame ν)
  have hg : Measurable ((region S).restrict g) := enorm_measurable (d_continuous D ν)
  have hh : Measurable ((region S).restrict h) := enorm_measurable (kappa_continuous D ν)
  have hfg : Measurable ((region S).restrict fun p => f p + g p) := hf.add hg
  have hF : Measurable ((region S).restrict F) := hfg.add hh
  have hFF : Measurable ((region S).restrict fun p => F p + F p) := hF.add hF
  have hx : 0 ≤ q.Hray*η := mul_nonneg (zero_le_one.trans q.one_le_Hray) D.η_mem.1.le
  have h1 : D.areaQ ν F ≤ ENNReal.ofReal (q.Hray*η) :=
    ((areaQ_add D.charts hfg hh).trans (add_le_add (areaQ_add D.charts hf hg) le_rfl)).trans
      (D.ray_le ν)
  have h2 : D.areaQ ν (fun p => ENNReal.ofReal (endBound D.toBufferSlab ν p)) ≤
      D.areaQ ν fun p => F p + (F p + F p) := by
    refine rayMixed_mono (fun p _ => ?_) ⊤ 2
    have a1 : 0 ≤ D.formLength p (D.chi ν p) := size_nonneg _ _
    have a2 : 0 ≤ |D.dScalar ν p| := abs_nonneg _
    have a3 : 0 ≤ D.covLength p (D.kappaBar ν p) := size_nonneg _ _
    have a4 : F p = ENNReal.ofReal (D.formLength p (D.chi ν p) + |D.dScalar ν p| +
        D.covLength p (D.kappaBar ν p)) := by
      rw [ENNReal.ofReal_add (add_nonneg a1 a2) a3,ENNReal.ofReal_add a1 a2,
        ← Real.enorm_eq_ofReal_abs,← Real.enorm_eq_ofReal a1,← Real.enorm_eq_ofReal a3]
    have a5 : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    rw [a4,← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have a6 := mul_le_mul_of_nonneg_right a5 (add_nonneg a2 a3)
    rw [endBound]
    linarith
  refine h2.trans ((areaQ_add D.charts hF hFF).trans ((add_le_add h1
    ((areaQ_add D.charts hF hF).trans (add_le_add h1 h1))).trans ?_))
  rw [← ENNReal.ofReal_add hx hx,← ENNReal.ofReal_add hx (add_nonneg hx hx)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The first claim, `Q^area_ν(‖𝖡_ν‖_op) ≤ K_T η` with `K_T = 5H_ray`. -/
theorem coefficient_area : D.areaQ ν (fun p =>
    ENNReal.ofReal (opSize D.slab p (transportEnd D.phase ν p))) ≤ ENNReal.ofReal (5*q.Hray*η) :=
  (rayMixed_mono (fun _ hp => ENNReal.ofReal_le_ofReal
    (opSize_transportEnd D.toBufferSlab hp.1 ν)) ⊤ 2).trans (endBound_area D ν)

end Coefficient

/-! ### The symbols -/

section Symbols

variable {q : RayChoices} {S η : ℝ}

/-- The symbols `J = 1` and `J = b^a f_p`, `a ∈ F`, with the sizes `E_J = 1` and `E_J = e_p`. -/
inductive RaySymbol (D : FixedData q.toFixedChoices S η) (F : Finset ℝ) :
    (ℝ × Space → Sphere → ℝ) → ℝ → Prop
  | one : RaySymbol D F (fun _ _ => 1) 1
  | weight {a : ℝ} (ha : a ∈ F) (n : ℕ) : RaySymbol D F (weightSymbol D a n) (cutSize D n)

/-- The constant of the symbols and of their gradients. -/
def rayConst (q : FixedChoices) (F : Finset ℝ) : ℝ := 1 + ∑ a ∈ F, weightConst q a

theorem one_le_rayConst (q : FixedChoices) (F : Finset ℝ) : 1 ≤ rayConst q F :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => weightConst_pos q a)

theorem weightConst_le {F : Finset ℝ} {a : ℝ} (q : FixedChoices) (ha : a ∈ F) :
    weightConst q a ≤ rayConst q F :=
  (Finset.single_le_sum (fun b _ => weightConst_pos q b) ha).trans
    (le_add_of_nonneg_left zero_le_one)

namespace RaySymbol

variable {D : FixedData q.toFixedChoices S η} {F : Finset ℝ} {J : ℝ × Space → Sphere → ℝ} {e : ℝ}
  (h : RaySymbol D F J e)
include h

theorem smooth : D.phase.JointFunction J := by
  cases h with
  | one => exact joint_spatial (f := fun _ => 1) contDiff_const
  | weight ha n => exact weightSymbol_smooth D _ n

theorem pos : 0 < e := by
  cases h with
  | one => exact one_pos
  | weight ha n => exact cutSize_pos D n

theorem bound {p : ℝ × Space} (hp : p ∈ region S) (θ : Sphere) :
    |J p θ| ≤ rayConst q.toFixedChoices F * e := by
  cases h with
  | one =>
    rw [abs_one,mul_one]
    exact one_le_rayConst _ F
  | @weight a ha n =>
    have h1 := ((PhaseSlab.cut_weights a q.C₀ q.CK).choose_spec.2 D.toOpticalSlab D.cut n).1
      p.1 hp.1 p.2 θ
    rw [weightSymbol,cutSymbol_power]
    exact h1.trans (mul_le_mul_of_nonneg_right (weightConst_le _ ha) (cutSize_pos D n).le)

theorem gradient (θ : Sphere) : D.toOpticalSlab.ownNorm 2 θ (fun p =>
    ‖D.toOpticalSlab.gradLength (fun p => J p θ) p‖ₑ) ≤
      ENNReal.ofReal (rayConst q.toFixedChoices F * e) := by
  have hm : ContinuousOn (D.toOpticalSlab.gradLength fun p => J p θ) (region S) :=
    D.gradLength_continuous (function_contDiff (PhaseSlab.joint_slab h.smooth (mem_univ θ)))
  cases h with
  | one =>
    have h1 (p : ℝ × Space) : D.toOpticalSlab.gradLength (fun _ => (1:ℝ)) p = 0 := by
      have h2 : D.slab.grad p (fun _ => (1:ℝ)) = 0 := by
        rw [PhaseSlab.grad_eq]
        simp
      rw [PhaseSlab.OpticalSlab.gradLength]
      change D.slab.length p (D.slab.grad p fun _ => (1:ℝ)) = 0
      rw [h2]
      exact Real.sqrt_eq_zero'.mpr (le_of_eq (map_zero _))
    simp only [h1,enorm_zero]
    refine iSup_le fun v => ?_
    rw [eLpNorm_zero']
    exact bot_le
  | @weight a ha n =>
    refine (PhaseSlab.OpticalSlab.ownNorm_le_secNorm D.S_le two_ne_zero ENNReal.ofNat_ne_top
      (enorm_measurable hm)).trans (PhaseSlab.OpticalSlab.secNorm_le fun t ht v => ?_)
    have h1 := (((PhaseSlab.cut_weights a q.C₀ q.CK).choose_spec.2 D.toOpticalSlab D.cut n).2.2
      θ t ht v).1
    have h2 : (fun p => weightSymbol D a n p θ) =
        fun p => cutWeight D.toOpticalSlab q.ι a n p θ :=
      funext fun p => cutSymbol_power D a n p θ
    rw [eLpNorm_enorm,h2]
    exact h1.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (weightConst_le _ ha) (cutSize_pos D n).le))

end RaySymbol
end Symbols

/-! ### One application of the coarea estimate -/

section Remainder

variable {q : RayChoices} {S η : ℝ} (D : RayData q S η) (E : CapDatum D.toFixedData)
  {F : Finset ℝ} {J : ℝ × Space → Sphere → ℝ} {e : ℝ}

/-- The constant of the volume bound of the remainder. -/
def volumeConst (q : RayChoices) (F : Finset ℝ) : ℝ :=
  coareaConst * ((q.H + remConst q) * rayConst q.toFixedChoices F)

theorem volumeConst_nonneg (q : RayChoices) (F : Finset ℝ) : 0 ≤ volumeConst q F := by
  have h1 := remConst_nonneg q
  have h2 := zero_le_one.trans (one_le_rayConst q.toFixedChoices F)
  have h3 := zero_le_one.trans q.one_le_H
  have h4 := coareaConst_pos.le
  unfold volumeConst
  positivity

theorem remainder_amplitude (h : RaySymbol D.toFixedData F J e) (k : ℕ) :
    D.Amplitude fun p θ => cx (remainder (r := k) D.phase (2^D.j) D.ν J p θ) :=
  continuous_amplitude D.toFixedData (remainder_on D.toBufferSlab (2^D.j) D.ν h.smooth)

/-- The second claim, `‖A^ν_{𝓔_{J,k}}h‖_vol ≤ C E_J c_*² D_k`. -/
theorem remainder_volume (h : RaySymbol D.toFixedData F J e) (k : ℕ) :
    D.volNorm (fun p => ENNReal.ofReal (size D.slab p
      (E.op _ (fun p θ => cx (remainder (r := k) D.phase (2^D.j) D.ν J p θ)) p))) ≤
        ENNReal.ofReal (volumeConst q F * e * D.cs^2 * E.level k) := by
  have hA := remainder_amplitude D h k
  have hδ := (δ_pos D.toFixedData).le
  have hK := zero_le_one.trans (one_le_rayConst q.toFixedChoices F)
  have h1 := combined_face D h.smooth hK h.pos.le (fun p hp θ => h.bound hp θ) h.gradient k
  obtain ⟨-,h2,h3⟩ := (tensor_cap_coarea D.toFixedData hA).2.2.2 E.class'
  have h4 : D.volNorm (fun p => ENNReal.ofReal (size D.slab p
      (E.op _ (fun p θ => cx (remainder (r := k) D.phase (2^D.j) D.ν J p θ)) p))) =
        D.bulkNorm (fun p => ENNReal.ofReal (size D.slab p
          (D.op (fun p θ => cx (remainder (r := k) D.phase (2^D.j) D.ν J p θ)) E.class' p))) :=
    volNorm_congr fun p hp => by rw [(E.op_class hA ⟨hp,mem_univ _⟩).2]
  have hc : 0 ≤ coareaConst * 2^D.j * D.δ :=
    mul_nonneg (mul_nonneg coareaConst_pos.le (by positivity)) hδ
  have hL : 0 ≤ (q.H + remConst q) * rayConst q.toFixedChoices F * e * D.δ *
      (base D.toFixedData ^ k * (1+k)) := by
    have a1 := remConst_nonneg q
    have a2 := zero_le_one.trans q.one_le_H
    have a3 := h.pos.le
    have a4 := (base_pos D.toFixedData).le
    positivity
  have h5 : ‖E.class'‖ₑ ≤ ENNReal.ofReal E.γ := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal E.class_norm
  rw [h4]
  refine h2.trans (h3.trans ((mul_le_mul' (mul_le_mul' le_rfl h1) h5).trans_eq ?_))
  rw [← ENNReal.ofReal_mul hc,← ENNReal.ofReal_mul (mul_nonneg hc hL)]
  refine congrArg ENNReal.ofReal ?_
  have h6 : D.toFixedData.cs^2 = 2^D.j * D.δ^2 := by
    rw [← scale_width D.toFixedData,mul_pow,Real.sq_sqrt (by positivity)]
  rw [CapDatum.level,h6,volumeConst]
  ring

end Remainder

/-- Lemma `st:fd136-5:transport-coefficients`. The observer operator norm of the endomorphism `𝖡_ν`
has the area norm at most `5H_ray η` on the centre rays, and the integral of the combined remainder
of `J w^{⊗k}` with `J = 1` or `J = b^a f_p`, `a ∈ F`, is at most `C E_J c_*² D_k` in volume. The
constant only depends on the choices and on the list F. -/
theorem transport_coefficients (q : RayChoices) (F : Finset ℝ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {S η : ℝ} (D : RayData q S η) (E : CapDatum D.toFixedData),
      D.areaQ D.ν (fun p => ENNReal.ofReal (opSize D.slab p (transportEnd D.phase D.ν p))) ≤
        ENNReal.ofReal (5*q.Hray*η) ∧
      ∀ J e, RaySymbol D.toFixedData F J e → ∀ k : ℕ,
        D.volNorm (fun p => ENNReal.ofReal (size D.slab p
          (E.op _ (fun p θ => cx (remainder (r := k) D.phase (2^D.j) D.ν J p θ)) p))) ≤
            ENNReal.ofReal (C * e * D.cs^2 * E.level k) := by
  refine ⟨max 1 (volumeConst q F),le_max_left _ _,fun {S η} D E =>
    ⟨coefficient_area D D.ν,fun J e h k => (remainder_volume D E h k).trans
      (ENNReal.ofReal_le_ofReal ?_)⟩⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_right _ _) h.pos.le) (sq_nonneg _)) (E.level_nonneg k)

end Curvature.Optical.CapProducts
