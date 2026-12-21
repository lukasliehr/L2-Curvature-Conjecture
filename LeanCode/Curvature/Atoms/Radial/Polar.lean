import Curvature.Atoms.Radial.Weight
import Curvature.Atoms.FourierScale

/-!
# The positive-radius isometry

Lemma 109.4 (`st:fm161-2:radial`). The Jacobian contributes radius
squared to the squared norm. The input contributes radius to the fourth.
This gives the power three on the positive half-line, with zero elsewhere.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Real ComplexConjugate
noncomputable section

namespace Curvature.Atoms.Radial
open Angular (Space Sphere σ)

/-- A Borel representative of the positive-radius data. -/
def raw (f : Space → ℂ) (z : Sphere × ℝ) : ℂ :=
  if 0 < z.2 then z.2 ^ 3 • f (z.2 • (z.1 : Space)) else 0

variable {f g : Space → ℂ}

theorem measurable_raw (hf : Measurable f) : Measurable (raw f) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    ((measurable_snd.pow_const 3).smul (hf.comp
      (continuous_snd.smul (continuous_subtype_val.comp continuous_fst)).measurable))
    measurable_const

private theorem angular_weight (f : Space → ℂ) (w : Sphere) (r : ℝ) :
    ‖raw f (w,r)‖ₑ ^ 2 = (Ioi (0 : ℝ)).indicator
      (fun t => Coarea.Polar.weight (fun ξ => ‖W.weight f ξ‖ₑ ^ 2) (t,w)) r := by
  by_cases hr : 0 < r
  · rw [indicator_of_mem (show r ∈ Ioi (0:ℝ) from hr)]
    have hw : ‖(w : Space)‖ = 1 := by simp
    simp only [raw,if_pos hr,Coarea.Polar.weight,W.weight,enorm_smul,norm_smul,
      Real.norm_of_nonneg hr.le,hw,mul_one,Real.enorm_of_nonneg (pow_nonneg hr.le _),
      ENNReal.ofReal_pow hr.le]
    ring
  · rw [indicator_of_notMem (show r ∉ Ioi (0:ℝ) from hr)]
    simp [raw,hr]

theorem square_integral (hf : Measurable f) :
    (∫⁻ z, ‖raw f z‖ₑ ^ 2 ∂product) = ∫⁻ ξ, ‖W.weight f ξ‖ₑ ^ 2 := by
  have hw : Measurable (W.weight f) := (measurable_id.norm.pow_const 2).smul hf
  rw [lintegral_prod _ ((measurable_raw hf).enorm.pow_const (2:ℕ)).aemeasurable,
    (Coarea.Polar.polar_nonneg (hw.enorm.pow_const (2:ℕ))).2.1]
  apply lintegral_congr
  intro w
  simp only [angular_weight,lintegral_indicator measurableSet_Ioi,Coarea.Polar.radial]

theorem norm_raw (hf : Measurable f) :
    eLpNorm (raw f) 2 product = eLpNorm (W.weight f) 2 volume := by
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofNat,ENNReal.rpow_two,square_integral hf]

theorem raw_sub (f g : Space → ℂ) : raw (f-g) = raw f - raw g := by
  funext z
  by_cases h : 0 < z.2 <;> simp [raw,h,smul_sub]

theorem raw_congr (hf : Measurable f) (hg : Measurable g) (he : f =ᵐ[volume] g) :
    raw f =ᵐ[product] raw g := by
  have hz : W.weight (f-g) =ᵐ[volume] 0 := by
    filter_upwards [he] with x hx
    simp [W.weight,hx]
  have h := (eLpNorm_eq_zero_iff (measurable_raw (hf.sub hg)).aestronglyMeasurable
    (by norm_num : (2:ℝ≥0∞) ≠ 0)).mp (by
      rw [norm_raw (hf.sub hg),eLpNorm_congr_ae hz,eLpNorm_zero])
  rw [raw_sub] at h
  exact h.mono fun z hz => sub_eq_zero.mp hz

theorem raw_mem (w : W) : MemLp (raw w.rep) 2 product :=
  ⟨(measurable_raw w.measurable_rep).aestronglyMeasurable,
    (norm_raw w.measurable_rep).trans_lt (W.mem_weight (w := w) EventuallyEq.rfl).2⟩

private def polarClass (w : W) : Output := (raw_mem w).toLp _

private theorem class_ae (w : W) : ⇑(polarClass w) =ᵐ[product] raw w.rep := (raw_mem w).coeFn_toLp

private theorem rep_add (w z : W) : (w+z).rep =ᵐ[volume] w.rep + z.rep := by
  apply ((w+z).rep_iff _).mpr
  change ⇑(w.stored+z.stored) =ᵐ[volume] _
  have he := (Lp.coeFn_add w.stored z.stored).trans (w.recover.symm.add z.recover.symm)
  exact he.trans (.of_forall fun x => by simp [W.weight,smul_add])

private theorem rep_smul (c : ℂ) (w : W) : (c • w).rep =ᵐ[volume] c • w.rep := by
  apply ((c • w).rep_iff _).mpr
  change ⇑(c • w.stored) =ᵐ[volume] _
  have he := (Lp.coeFn_smul c w.stored).trans (w.recover.symm.const_smul c)
  exact he.trans (.of_forall fun x => smul_comm c (‖x‖ ^ 2) (w.rep x))

/-- The map `P₀` on actual classes. -/
def polar : W →ₗᵢ[ℂ] Output where
  toFun := polarClass
  map_add' w z := by
    refine Lp.ext (((class_ae _).trans (raw_congr (w+z).measurable_rep
      (w.measurable_rep.add z.measurable_rep) (rep_add w z))).trans ?_)
    refine EventuallyEq.trans ?_ (((class_ae w).add (class_ae z)).symm.trans
      (Lp.coeFn_add _ _).symm)
    exact .of_forall fun p => by by_cases h : 0 < p.2 <;> simp [raw,h,smul_add]
  map_smul' c w := by
    refine Lp.ext (((class_ae _).trans (raw_congr (c • w).measurable_rep
      (w.measurable_rep.const_smul c) (rep_smul c w))).trans ?_)
    refine EventuallyEq.trans ?_ (((class_ae w).const_smul c).symm.trans
      (Lp.coeFn_smul _ _).symm)
    refine .of_forall fun p => ?_
    by_cases h : 0 < p.2
    · simp only [raw,if_pos h,Pi.smul_apply]
      exact smul_comm _ _ _
    · simp [raw,h]
  norm_map' w := by
    change ‖(raw_mem w).toLp _‖ = ‖w.stored‖
    rw [Lp.norm_toLp,norm_raw w.measurable_rep,eLpNorm_congr_ae w.recover,Lp.norm_def]

theorem polar_rep {w : W} (hf : Measurable f) (he : w.rep =ᵐ[volume] f) :
    ⇑(polar w) =ᵐ[product] raw f :=
  (class_ae w).trans (raw_congr w.measurable_rep hf he)

theorem polar_star (w : W) : polar (star w) = star (polar w) := by
  apply Lp.ext
  refine (polar_rep (Complex.continuous_conj.measurable.comp w.measurable_rep) w.rep_star).trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_star (polar w)).symm
  filter_upwards [class_ae w] with z hz
  change raw (fun ξ => conj (w.rep ξ)) z = conj (polarClass w z)
  rw [hz]
  by_cases h : 0 < z.2 <;> simp [raw,h,Complex.real_smul]

end Curvature.Atoms.Radial
