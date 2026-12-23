import Curvature.ProductSlab.CapBalance
import Curvature.ProductSlab.Norms

/-!
# Compact differential support and finite flux

Lemma `st:fd156-1:cap-balance`. For a test on a cut whose faces satisfy the energy balance, the
slice energies are finite and continuous in time, and they and the face fluxes are bounded by the
energy at any time and the integral of `|B_f|`. Applying the face bound to the frame derivatives
`e_if`, which are tests, shows that the norms of `st:fd156-1:norms` are finite.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Atoms (arraySq Test differentialSupport)
open TransportCap (square_norm)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S : ℝ}

namespace Data

variable (D : Data S) (W : Window S) {f : W.J × Space → ℝ}

theorem realEnergy_nonneg (r : W.J) : 0 ≤ D.realEnergy W f r :=
  integral_nonneg fun _ => energyForm_nonneg _ _ _

theorem energy_real (hf : Test A f) (r : W.J) :
    D.energy W f r = ENNReal.ofReal (D.realEnergy W f r) := D.energy_eq W hf r

theorem work_real (hf : Test A f) :
    D.work W f = ENNReal.ofReal (∫ q, ‖workForm (D.setting W) f q‖ ∂D.vol W) :=
  (ofReal_integral_norm_eq_lintegral_enorm (D.work_integrable W hf)).symm

theorem regional_work (hf : Test A f) (s : Set (W.J × Space)) :
    |∫ q in s, workForm (D.setting W) f q ∂D.vol W| ≤
      ∫ q, ‖workForm (D.setting W) f q‖ ∂D.vol W :=
  (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral (D.work_integrable W hf).norm (.of_forall fun _ => norm_nonneg _))

variable (hb : D.Balance W) (hf : Test A f)
include hb hf

/-- The energies at two times of the cut differ by at most `∫ |B_f| dV`. -/
theorem energy_le (s t : W.J) : D.energy W f t ≤ D.energy W f s + D.work W f := by
  rw [D.energy_real W hf,D.energy_real W hf,D.work_real W hf,
    ← ENNReal.ofReal_add (D.realEnergy_nonneg W s) (integral_nonneg fun _ => norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases lt_trichotomy s.val t.val with h | h | h
  · have hs := D.strip_balance W hb hf h
    have hw := abs_le.mp (D.regional_work W hf {q | q.1.val ∈ Icc s.val t.val})
    linarith [hw.1]
  · rw [Subtype.ext h]
    exact le_add_of_nonneg_right (integral_nonneg fun _ => norm_nonneg _)
  · have hs := D.strip_balance W hb hf h
    have hw := abs_le.mp (D.regional_work W hf {q | q.1.val ∈ Icc t.val s.val})
    linarith [hw.2]

/-- The flux through a face is bounded by the initial cap and the bulk. -/
theorem flux_le (H : Face D W) (s : W.J) :
    H.flux f ≤ D.energy W f s + 2 * D.work W f := by
  have hs : H.flux f ≤ ENNReal.ofReal (D.cap W H.region f H.first - D.source W H.region f) := by
    have h := hb H f hf
    have hc : 0 ≤ D.cap W H.region f H.last := integral_nonneg fun x => by
      rw [stress_form]
      exact energyForm_nonneg _ _ _
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff,EReal.coe_ennreal_ofReal]
    refine le_trans ?_ (EReal.coe_le_coe_iff.mpr (le_max_left _ _))
    rw [← h]
    exact le_add_of_nonneg_left (EReal.coe_nonneg.mpr hc)
  have hcap : D.cap W H.region f H.first ≤ D.realEnergy W f H.first := by
    obtain ⟨R,hR⟩ := test_cylinder W hf
    refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun x => stress_form _ _ _)))
      (setIntegral_le_integral (D.slice_integrable W
        (scalar_continuous (energyForm_smooth _ _ hf.smooth))
          (fun q hq => energyForm_zero _ (hR q hq)) _)
        (.of_forall fun x => energyForm_nonneg _ _ _))
  have hsrc : -D.source W H.region f ≤ ∫ q, ‖workForm (D.setting W) f q‖ ∂D.vol W := by
    have he : D.source W H.region f = ∫ q in H.region, workForm (D.setting W) f q ∂D.vol W :=
      integral_congr_ae (.of_forall fun q => bulk_eq _ _ _)
    rw [he]
    exact (neg_le_abs _).trans (D.regional_work W hf _)
  calc H.flux f ≤ ENNReal.ofReal (D.realEnergy W f H.first +
        ∫ q, ‖workForm (D.setting W) f q‖ ∂D.vol W) :=
        hs.trans (ENNReal.ofReal_le_ofReal (by linarith))
    _ = D.energy W f H.first + D.work W f := by
      rw [ENNReal.ofReal_add (D.realEnergy_nonneg W _) (integral_nonneg fun _ => norm_nonneg _),
        ← D.energy_real W hf,← D.work_real W hf]
    _ ≤ D.energy W f s + D.work W f + D.work W f := add_le_add_left (D.energy_le W hb hf _ _) _
    _ = _ := by rw [add_assoc,two_mul]

/-- The bound for the tangential derivatives on every face. -/
theorem face_bound (H : Face D W) (s : W.J) :
    H.norm 2 (H.screen f) ^ 2 + H.norm 2 (H.ray f) ^ 2 ≤
      2 * D.energy W f s + 4 * D.work W f := by
  have hm : Measurable fun q => ‖H.ray f q‖ₑ ^ 2 :=
    (H.ray_continuous hf.smooth).measurable.enorm.pow_const 2
  have he : H.norm 2 (H.screen f) ^ 2 + H.norm 2 (H.ray f) ^ 2 = 2 * H.flux f := by
    rw [Face.norm,Face.norm,square_norm,square_norm,Face.flux,← mul_assoc,one_div,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,one_mul,add_comm,
      ← lintegral_add_left hm]
    refine lintegral_congr fun q => ?_
    rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _),← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  rw [he]
  refine (mul_le_mul_right (D.flux_le W hb hf H s) _).trans_eq ?_
  rw [mul_add,← mul_assoc]
  norm_num

end Data

section Finite

variable {W : Window S} {f : W.J × Space → ℝ}

/-- The differential of `□f` vanishes off the differential support of f. -/
theorem gradLen_box_zero (D : Framed S) (hf : Test A f) {q : W.J × Space}
    (hq : q ∉ differentialSupport A f) : gradLen (D.setting W) ((D.setting W).box f) q = 0 := by
  have h : ∀ᶠ p in 𝓝 q, (D.setting W).box f p = 0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hq] with p hp
    exact image_eq_zero_of_notMem_tsupport fun h =>
      hp ((Atoms.box_support (D.setting W) hf).1 h)
  have hd : mvfderiv A ((D.setting W).box f) q = 0 :=
    (Filter.EventuallyEq.mfderiv_eq (I := A) (I' := 𝓘(ℝ,ℝ)) h).trans mfderiv_const
  have he : (D.setting W).d ((D.setting W).box f) q = 0 := by
    funext i
    rw [Connection.Setting.d,Connection.D,hd,zero_apply]
    rfl
  rw [gradLen,he]
  simp [arraySq]

theorem le_one_add_sq (x : ℝ≥0∞) : x ≤ 1 + x ^ 2 := by
  rcases le_total x 1 with h | h
  · exact h.trans le_self_add
  · exact (by rw [sq]; exact le_mul_of_one_le_left' h : x ≤ x ^ 2).trans le_add_self

/-- The norms of an array on a face are at most the sums of the norms of its entries. -/
theorem array_norm_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {u : Fin 3 → X → ℝ}
    (hu : ∀ i, AEStronglyMeasurable (u i) μ) :
    eLpNorm (fun q => √(∑ i, u i q ^ 2)) 2 μ ≤ ∑ i, eLpNorm (u i) 2 μ := by
  have h : eLpNorm (fun q => √(∑ i, u i q ^ 2)) 2 μ ≤ eLpNorm (∑ i, fun q => ‖u i q‖) 2 μ := by
    refine eLpNorm_mono fun q => ?_
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Finset.sum_apply]
    exact (length_le_sum fun i => u i q).trans (le_abs_self _)
  refine h.trans ((eLpNorm_sum_le (fun i _ => (hu i).norm) (by norm_num)).trans_eq ?_)
  exact Finset.sum_congr rfl fun i _ => eLpNorm_norm _

end Finite

namespace Data

variable (D : Data S) (W : Window S) {f : W.J × Space → ℝ} (hf : Test A f)
include hf

/-- The slice and volume norms of a test are finite. -/
theorem slice_norms_finite : (⨆ t, D.secondNorm W f t + D.gradTimeNorm W f t) < ⊤ ∧
    D.Z W f < ⊤ ∧ (∀ s, D.D₂ W f s < ⊤ ∧ D.Z₀ W f s < ⊤) ∧ D.JF W f < ⊤ := by
  obtain ⟨R,hR⟩ := test_cylinder W hf
  have h₁ : (⨆ t, D.secondNorm W f t) < ⊤ := by
    simp only [Framed.secondNorm,herm_secondLen_real]
    exact D.iSup_norm_finite W (secondLen_continuous _ hf.smooth)
      (fun q hq => secondLen_zero _ (hR q hq)) 2
  have h₂ : (⨆ t, D.gradTimeNorm W f t) < ⊤ := by
    simp only [Framed.gradTimeNorm,herm_gradT_real]
    exact D.iSup_norm_finite W (gradLen_continuous _ (smooth_T _ hf.smooth))
      (fun q hq => gradLen_T_zero _ (hR q hq)) 2
  have h₃ : (⨆ t, D.gradNorm W f t) < ⊤ := by
    simp only [Framed.gradNorm,herm_gradLen_real]
    exact D.iSup_norm_finite W (gradLen_continuous _ hf.smooth)
      (fun q hq => gradLen_zero _ (hR q hq)) 2
  have h₄ : (⨆ t, D.hessNorm W f t) < ⊤ := by
    simp only [Framed.hessNorm,herm_hessLen_real]
    exact D.iSup_norm_finite W (hessLen_continuous _ hf.smooth)
      (fun q hq => hessLen_zero _ (hR q hq)) 2
  have h₅ : D.JF W f < ⊤ := by
    simp only [Framed.JF,herm_gradBox_real]
    exact D.total_finite W (gradLen_continuous _ (Atoms.smooth_box _ hf.smooth))
      (fun q hq => gradLen_box_zero D.toFramed hf (hR q hq)) 2
  have hs {F : W.J → ℝ≥0∞} (h : (⨆ t, F t) < ⊤) (s : W.J) : F s < ⊤ := (le_iSup F s).trans_lt h
  exact ⟨(iSup_le fun t => add_le_add (le_iSup _ t) (le_iSup _ t)).trans_lt
    (ENNReal.add_lt_top.mpr ⟨h₁,h₂⟩),h₃,
    fun s => ⟨ENNReal.add_lt_top.mpr ⟨hs h₄ s,hs h₂ s⟩,hs h₃ s⟩,h₅⟩

variable (hb : D.Balance W)
include hb

/-- The face norms of the differentiated first derivatives are uniformly bounded. -/
theorem face_norms_finite : (⨆ H : Face D W, H.derivNorm f) < ⊤ := by
  let s : W.J := ⟨W.a,left_mem_Icc.mpr W.lt.le⟩
  let u (i : Fin 3) : W.J × Space → ℝ := fun q => (D.setting W).d f q i
  have hu (i : Fin 3) : Test A (u i) := (Atoms.test_derivative (D.setting W) hf i.succ).1
  let B (i : Fin 3) : ℝ≥0∞ := 1 + (2 * D.energy W (u i) s + 4 * D.work W (u i))
  have hB (i : Fin 3) : B i < ⊤ := by
    refine ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,ENNReal.add_lt_top.mpr ⟨?_,?_⟩⟩
    · exact ENNReal.mul_lt_top (by finiteness) (D.energy_finite W (hu i) s)
    · exact ENNReal.mul_lt_top (by finiteness) (D.work_finite W (hu i))
  have h₁ (H : Face D W) (i : Fin 3) : H.norm 2 (H.screen (u i)) ≤ B i :=
    (le_one_add_sq _).trans (add_le_add_right
      (le_self_add.trans (D.face_bound W hb (hu i) H s)) _)
  have h₂ (H : Face D W) (i : Fin 3) : H.norm 2 (H.ray (u i)) ≤ B i :=
    (le_one_add_sq _).trans (add_le_add_right
      (le_add_self.trans (D.face_bound W hb (hu i) H s)) _)
  have hs : ∑ i, B i < ⊤ := ENNReal.sum_lt_top.mpr fun i _ => hB i
  refine (iSup_le (a := ∑ i, B i + ∑ i, B i) fun H => ?_).trans_lt (ENNReal.add_lt_top.mpr ⟨hs,hs⟩)
  rw [Face.derivNorm,H.herm_screen_real,H.herm_ray_real]
  refine add_le_add ?_ ?_
  · exact (array_norm_le fun i => (H.screen_continuous (hu i).smooth).aestronglyMeasurable).trans
      (Finset.sum_le_sum fun i _ => h₁ H i)
  · exact (array_norm_le fun i => (H.ray_continuous (hu i).smooth).aestronglyMeasurable).trans
      (Finset.sum_le_sum fun i _ => h₂ H i)

/-- Lemma `st:fd156-1:cap-balance`. -/
theorem cap_balance : D.work W f < ⊤ ∧ (∀ t, D.energy W f t < ⊤) ∧ Continuous (D.energy W f) ∧
    (∀ s t, D.energy W f t ≤ D.energy W f s + D.work W f) ∧
    (∀ (s : W.J) (H : Face D W), H.norm 2 (H.screen f) ^ 2 + H.norm 2 (H.ray f) ^ 2 ≤
      2 * D.energy W f s + 4 * D.work W f) ∧
    D.Y W f < ⊤ ∧ D.Z W f < ⊤ ∧ (∀ s, D.D₂ W f s < ⊤ ∧ D.Z₀ W f s < ⊤) ∧ D.JF W f < ⊤ := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := D.slice_norms_finite W hf
  exact ⟨D.work_finite W hf,D.energy_finite W hf,D.energy_continuous W hf,D.energy_le W hb hf,
    fun s H => D.face_bound W hb hf H s,
    ENNReal.add_lt_top.mpr ⟨h₁,D.face_norms_finite W hf hb⟩,h₂,h₃,h₄⟩

end Data
end Curvature.ProductSlab
