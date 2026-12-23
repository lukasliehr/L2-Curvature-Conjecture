import Curvature.Optical.CapProducts.Comparison

/-!
# The symbols of the tensor estimate

For Lemma `st:fd136-4:tensor`. The symbols are `1` and `b⁻¹` with `E_G = 1`, the amplitude `c`
with `E_G = η` and the cut weights `ι b^a τ β^n` with `E_G = ηκ₀^n` for a in a finite list. The
comparison symbol is the value at the centre, except for `b⁻¹`, where it is the value at the centre
in the inner region and `b⁻¹` itself outside. One constant, depending only on the choices and the
list, serves for all symbols.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.CapProducts

open Angular (Space Sphere)
open Buffer Buffer.FixedData
open Initial.CapArea (Frame Plane chart)
open PhaseSlab (joint_continuous joint_b joint_tau joint_amplitude amplitude cutWeight cut_weights)

variable {q : FixedChoices} {S η : ℝ} (D : FixedData q S η) {F : Finset ℝ}

/-- The symbols G of Lemma `st:fd136-4:tensor` with their sizes `E_G`. The list F contains the
powers of the lapse in the cut weights. -/
inductive Symbol (F : Finset ℝ) : (ℝ × Space → Sphere → ℝ) → ℝ → Prop
  | one : Symbol F (fun _ _ => 1) 1
  | lapse : Symbol F (fun p θ => (D.b p θ)⁻¹) 1
  | amplitude : Symbol F (fun p θ => amplitude D.phase p θ) η
  | weight {a : ℝ} (ha : a ∈ F) (n : ℕ) :
      Symbol F (fun p θ => cutWeight D.toOpticalSlab q.ι a n p θ) (η*(1/64)^n)

/-- The constant of the cut weights with the power a of the lapse. -/
def weightConst (q : FixedChoices) (a : ℝ) : ℝ := (cut_weights a q.C₀ q.CK).choose

theorem weightConst_pos (q : FixedChoices) (a : ℝ) : 0 ≤ weightConst q a :=
  zero_le_one.trans (cut_weights a q.C₀ q.CK).choose_spec.1

/-- The constant of all symbols. -/
def symbolConst (q : FixedChoices) (F : Finset ℝ) : ℝ :=
  jetConst + 2 + q.H + ∑ a ∈ F, weightConst q a

theorem symbolConst_le (q : FixedChoices) (F : Finset ℝ) : jetConst ≤ symbolConst q F ∧
    2 ≤ symbolConst q F ∧ q.H ≤ symbolConst q F ∧ ∀ a ∈ F, weightConst q a ≤ symbolConst q F := by
  have h1 := one_le_jetConst
  have h2 := FixedInput.H_pos q
  have h3 : 0 ≤ ∑ a ∈ F, weightConst q a := Finset.sum_nonneg fun a _ => weightConst_pos q a
  refine ⟨?_,?_,?_,fun a ha => ?_⟩
  · rw [symbolConst]; linarith
  · rw [symbolConst]; linarith
  · rw [symbolConst]; linarith
  · have h4 := Finset.single_le_sum (fun a _ => weightConst_pos q a) ha
    rw [symbolConst]; linarith

/-- The null lapse is at least `1/2`. -/
theorem lapse_inverse {p : ℝ × Space} (hp : p ∈ region S) (θ : Sphere) : |(D.b p θ)⁻¹| ≤ 2 := by
  have h1 := abs_le.mp (D.b_near hp.1 p.2 θ)
  have h2 : (1:ℝ)/2 ≤ D.b p θ := by linarith [h1.1]
  rw [abs_of_pos (inv_pos.mpr (by linarith))]
  exact (inv_anti₀ (by norm_num) h2).trans_eq (by norm_num)

theorem amplitude_measurable :
    Measurable fun z : ↥(region S) × Sphere => amplitude D.phase z.1 z.2 :=
  (joint_continuous (joint_amplitude D.phase)).measurable

theorem weight_measurable (a : ℝ) (n : ℕ) : Measurable fun z : ↥(region S) × Sphere =>
    cutWeight D.toOpticalSlab q.ι a n z.1 z.2 := by
  have h1 : Continuous fun z : ↥(region S) × Sphere => D.b z.1 z.2 :=
    joint_continuous (P := D.phase) joint_b
  have h2 : Continuous fun z : ↥(region S) × Sphere => PhaseSlab.tau D.phase z.1 z.2 :=
    joint_continuous (joint_tau D.phase)
  have h3 : Continuous fun z : ↥(region S) × Sphere => q.ι z.1.val.2 :=
    D.cut.ι_smooth.continuous.comp
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
  exact (((h3.mul (h1.rpow_const fun z => Or.inl
    (D.phase.b_pos z.1.2.1 (mem_univ z.2)).ne')).mul h2).mul
      ((h1.sub continuous_const).pow n)).measurable

/-! ### Comparisons -/

variable {D} {K E : ℝ}

/-- The value at the centre is a comparison symbol. -/
theorem Comparison.of_centre {G : ℝ × Space → Sphere → ℝ} (hK : jetConst ≤ K) (hE : 0 ≤ E)
    (hG : Measurable fun z : ↥(region S) × Sphere => G z.1 z.2)
    (hb : ∀ p ∈ region S, ∀ θ, |G p θ| ≤ K*E)
    (he : D.sectionNorm (fun p θ => ‖G p θ - G p D.ν‖ₑ) ≤ ENNReal.ofReal (K*E*D.δ)) :
    Comparison D K E G fun p _ => G p D.ν where
  order := hK
  size := hE
  borel := hG
  borel₀ := centre_measurable hG D.ν
  bound p hp θ _ := hb p hp θ
  error := he
  jet p hp _ := ⟨DiskJet.const (by rw [Complex.norm_real]; exact hb p hp D.ν)
    (zero_le_one.trans (one_le_jetConst.trans hK))⟩

/-- The comparison symbol for `b⁻¹`. -/
def lapseCentre (D : FixedData q S η) (p : ℝ × Space) (θ : Sphere) : ℝ :=
  if ‖p.2‖ ≤ 2*q.R then (D.b p D.ν)⁻¹ else (D.b p θ)⁻¹

theorem lapse_comparison (F : Finset ℝ) :
    Comparison D (symbolConst q F) 1 (fun p θ => (D.b p θ)⁻¹) (lapseCentre D) := by
  obtain ⟨k1,k2,k3,-⟩ := symbolConst_le q F
  have hH := (FixedInput.H_pos q).le
  have hη := D.η_mem
  have hδ := δ_pos D
  have hm : Measurable fun z : ↥(region S) × Sphere => (D.b z.1 z.2)⁻¹ := (lapse_measurable D).inv
  refine ⟨k1,zero_le_one,hm,?_,fun p hp θ _ => ?_,?_,fun p hp b => ?_⟩
  · exact Measurable.ite (inner_measurable (2*q.R))
      (centre_measurable (f := fun p θ => (D.b p θ)⁻¹) hm D.ν) hm
  · rw [mul_one]
    exact (lapse_inverse D hp θ).trans k2
  · refine iSup₂_le fun θ hθ => ?_
    have h1 := D.increments θ D.ν D.δ hδ (D.mem_cap.mp hθ) ((δ_le D).trans D.cs_le.2.1)
    refine le_trans (secNorm_mono D fun p hp => ?_) ((le_self_add.trans h1).trans
      (ENNReal.ofReal_le_ofReal ?_))
    · beta_reduce
      by_cases h : ‖p.2‖ ≤ 2*q.R
      · have h2 : p ∈ innerRegion S q.R := ⟨hp.1,mem_closedBall_zero_iff.mpr h⟩
        rw [lapseCentre,if_pos h,indicator_of_mem h2]
      · rw [lapseCentre,if_neg h,sub_self,enorm_zero]
        exact zero_le
    · rw [mul_one]
      refine mul_le_mul_of_nonneg_right ?_ hδ.le
      exact (mul_le_of_le_one_right hH hη.2).trans k3
  · by_cases h : ‖p.2‖ ≤ 2*q.R
    · refine ⟨(DiskJet.const (c := (((D.b p D.ν)⁻¹ : ℝ) : ℂ)) ?_
        (zero_le_one.trans (one_le_jetConst.trans k1))).congr (funext fun z => ?_)⟩
      · rw [Complex.norm_real,mul_one]
        exact (lapse_inverse D hp D.ν).trans k2
      · rw [lapseCentre,if_pos h]
    · have hs : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ fun θ : Sphere => (D.b p θ)⁻¹ := fun θ =>
        (contDiffAt_inv ℝ (D.phase.b_pos hp.1 (mem_univ θ)).ne').contMDiffAt.comp θ
          (PhaseSlab.lapse_smooth D.phase hp.1 (mem_univ θ))
      have h2 (θ : Sphere) := (D.outside p.1 hp.1 p.2 (not_le.mp h) θ).1
      have h3 (x : ℝ) : ContinuousLinearMap.id ℝ ℝ x ^ 2 ≤ ContinuousLinearMap.mul ℝ ℝ x x := by
        rw [ContinuousLinearMap.mul_apply',ContinuousLinearMap.id_apply,sq]
      have h4 : 2*D.δ ≤ 1 := by linarith [δ_le D,D.cs_le.1]
      have h5 : jetConst * (2*D.δ*q.H) ≤ symbolConst q F * (symbolConst q F * 1) := by
        rw [mul_one]
        exact mul_le_mul k1 ((mul_le_of_le_one_left hH h4).trans k3) (by positivity)
          (zero_le_two.trans k2)
      obtain ⟨d⟩ := sphere_jet.choose_spec.2 b hs (h := 2*D.δ) (s := q.H) (m := symbolConst q F)
        (B := symbolConst q F * 1) (by positivity) h4 (one_le_jetConst.trans k1)
        (fun θ _ => ((lapse_inverse D hp θ).trans k2).trans_eq (mul_one _).symm)
        (fun θ => ContinuousLinearMap.opNorm_le_bound _ hH fun v =>
          (functional_first h3 _ v).trans (mul_le_mul_of_nonneg_right (h2 θ).1 (norm_nonneg _)))
        (fun θ => ContinuousLinearMap.opNorm_le_bound₂ _ hH fun v w =>
          (functional_second h3 _ v w).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (h2 θ).2 (norm_nonneg _)) (norm_nonneg _))) h5
      refine ⟨d.congr (funext fun z => ?_)⟩
      rw [lapseCentre,if_neg h]

/-- Every symbol has a comparison symbol with a constant depending only on the choices and the
list. -/
theorem Symbol.comparison {G : ℝ × Space → Sphere → ℝ} (h : Symbol D F G E) :
    ∃ G₀, Comparison D (symbolConst q F) E G G₀ := by
  obtain ⟨k1,k2,k3,k4⟩ := symbolConst_le q F
  have hH := (FixedInput.H_pos q).le
  have hη := D.η_mem
  have hδ := δ_pos D
  have hd : D.δ ≤ q.cF := (δ_le D).trans D.cs_le.2.1
  cases h with
  | one =>
    refine ⟨_,.of_centre k1 zero_le_one measurable_const (fun p _ θ => ?_) ?_⟩
    · rw [abs_one,mul_one]
      linarith
    · refine iSup₂_le fun θ _ => ?_
      refine (PhaseSlab.OpticalSlab.secNorm_le fun t ht v => ?_).trans zero_le
      simp only [sub_self,enorm_zero]
      exact eLpNorm_zero'.le
  | lapse => exact ⟨_,lapse_comparison F⟩
  | amplitude =>
    refine ⟨_,.of_centre k1 hη.1.le (amplitude_measurable D) (fun p hp θ => ?_) ?_⟩
    · exact (D.amplitude_le p.1 hp.1 p.2 θ).trans (mul_le_mul_of_nonneg_right k3 hη.1.le)
    · refine iSup₂_le fun θ hθ => ?_
      refine (le_add_self.trans (D.increments θ D.ν D.δ hδ (D.mem_cap.mp hθ) hd)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have := hη.1.le
      gcongr
  | @weight a ha n =>
    have hE : 0 ≤ η*(1/64)^n := mul_nonneg hη.1.le (by positivity)
    obtain ⟨h1,h2,-⟩ := (cut_weights a q.C₀ q.CK).choose_spec.2 D.toOpticalSlab D.cut n
    refine ⟨_,.of_centre k1 hE (weight_measurable D a n) (fun p hp θ => ?_) ?_⟩
    · exact (h1 p.1 hp.1 p.2 θ).trans (mul_le_mul_of_nonneg_right (k4 a ha) hE)
    · refine iSup₂_le fun θ hθ => ?_
      refine (le_add_self.trans (h2 D.ν θ D.δ (D.mem_cap.mp hθ) hd)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (k4 a ha) hE) hδ.le

theorem Symbol.size_nonneg {G : ℝ × Space → Sphere → ℝ} (h : Symbol D F G E) : 0 ≤ E :=
  h.comparison.choose_spec.size

end Curvature.Optical.CapProducts
