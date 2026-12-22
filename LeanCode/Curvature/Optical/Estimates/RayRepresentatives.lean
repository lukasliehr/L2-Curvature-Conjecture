import Curvature.Optical.Estimates.RayRepresentatives.Supremum
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Continuous representatives of ray norms

Lemma 79.11 (`st:fm114-1:ray-representatives`). The time maximum and the
square root of the integral are defined on every ray. The maximum over
the compact interval depends continuously on the label. Applying this
to the difference of two profiles controls the change of their L² norms.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.RayRepresentatives

variable {m : ℕ} {s : ℝ}

local notation "V" => EuclideanSpace ℝ (Fin m)

def raySup (s : ℝ) (f : ℝ × V → ℝ) (y : V) : ℝ :=
  sSup ((fun t => f (t,y)) '' Icc 0 s)

def rayL2 (s : ℝ) (f : ℝ × V → ℝ) (y : V) : ℝ :=
  Real.sqrt (∫ t in Icc (0:ℝ) s, f (t,y) ^ 2)

variable {f : ℝ × EuclideanSpace ℝ (Fin m) → ℝ}

theorem profile (hf : ContinuousOn f (Icc 0 s ×ˢ univ)) (y : V) :
    ContinuousOn (fun t => f (t,y)) (Icc 0 s) :=
  hf.comp (f := fun t => (t,y)) (continuousOn_id.prodMk continuousOn_const)
    fun _ ht => ⟨ht,mem_univ _⟩

theorem raySup_attained (hs : 0 ≤ s) (hf : ContinuousOn f (Icc 0 s ×ˢ univ)) (y : V) :
    ∃ t ∈ Icc 0 s, raySup s f y = f (t,y) ∧ ∀ u ∈ Icc 0 s, f (u,y) ≤ f (t,y) :=
  isCompact_Icc.exists_sSup_image_eq_and_ge (nonempty_Icc.mpr hs) (profile hf y)

theorem raySup_essential (hs : 0 < s) (hf : ContinuousOn f (Icc 0 s ×ˢ univ)) (y : V) :
    (raySup s f y : EReal) =
      essSup (fun t => (f (t,y) : EReal)) (volume.restrict (Icc 0 s)) := by
  obtain ⟨t,ht,he,hmax⟩ := raySup_attained hs.le hf y
  rw [← time_essential hs (profile hf y),he]
  exact le_antisymm (le_iSup₂_of_le t ht le_rfl)
    (iSup₂_le fun u hu => EReal.coe_strictMono.monotone (hmax u hu))

theorem continuous_raySup (hf : ContinuousOn f (Icc 0 s ×ˢ univ)) :
    Continuous (raySup s f) := by
  let F (y : V) (t : Icc (0:ℝ) s) := f (t.val,y)
  have hc : Continuous (Function.uncurry F) :=
    hf.comp_continuous (f := fun p : V × Icc (0:ℝ) s => (p.2.val,p.1))
      (by fun_prop) fun p => ⟨p.2.property,mem_univ _⟩
  refine (isCompact_univ.continuous_sSup (f := F) hc).congr ?_
  intro y
  apply congrArg sSup
  ext a
  constructor
  · rintro ⟨t,_,rfl⟩
    exact ⟨t.val,t.property,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨⟨t,ht⟩,mem_univ _,rfl⟩

theorem profile_memLp (hf : ContinuousOn f (Icc 0 s ×ˢ univ)) (y : V) :
    MemLp (fun t => f (t,y)) 2 (volume.restrict (Icc 0 s)) :=
  (memLp_two_iff_integrable_sq ((profile hf y).aestronglyMeasurable measurableSet_Icc)).mpr
    (((profile hf y).pow 2).integrableOn_compact isCompact_Icc)

theorem rayL2_lpNorm (hf : ContinuousOn f (Icc 0 s ×ˢ univ)) (y : V) :
    rayL2 s f y = lpNorm (fun t => f (t,y)) 2 (volume.restrict (Icc 0 s)) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero (by simp) (profile_memLp hf y).1]
  simp only [rayL2,Real.sqrt_eq_rpow,one_div,ENNReal.toReal_ofNat,Real.rpow_two,
    Real.norm_eq_abs,sq_abs]

theorem rayL2_eLpNorm (hf : ContinuousOn f (Icc 0 s ×ˢ univ)) (y : V) :
    ENNReal.ofReal (rayL2 s f y) = eLpNorm (fun t => f (t,y)) 2 (volume.restrict (Icc 0 s)) := by
  rw [rayL2_lpNorm hf, ofReal_lpNorm (profile_memLp hf y)]

/-- The uniform difference on the entire closed time interval. -/
def variation (f : ℝ × V → ℝ) (y₀ : V) (z : ℝ × V) : ℝ := |f z - f (z.1,y₀)|

theorem continuous_variation (hf : ContinuousOn f (Icc 0 s ×ˢ univ)) (y₀ : V) :
    ContinuousOn (variation f y₀) (Icc 0 s ×ˢ univ) :=
  (hf.sub (hf.comp (f := fun z : ℝ × V => (z.1,y₀))
    (continuousOn_fst.prodMk continuousOn_const) fun _ hz => ⟨hz.1,mem_univ _⟩)).abs

theorem rayL2_sub_le (hs : 0 ≤ s) (hf : ContinuousOn f (Icc 0 s ×ˢ univ)) (y y₀ : V) :
    |rayL2 s f y - rayL2 s f y₀| ≤ Real.sqrt s * raySup s (variation f y₀) y := by
  let u := fun t => f (t,y)
  let v := fun t => f (t,y₀)
  let μ := volume.restrict (Icc (0:ℝ) s)
  let C := raySup s (variation f y₀) y
  have hu : MemLp u 2 μ := profile_memLp hf y
  have hv : MemLp v 2 μ := profile_memLp hf y₀
  obtain ⟨t,ht,he,hmax⟩ := raySup_attained hs (continuous_variation hf y₀) y
  have hC : 0 ≤ C := (abs_nonneg _).trans_eq he.symm
  have hb : ∀ᵐ r ∂μ, ‖(u - v) r‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    rw [Real.norm_eq_abs]
    exact (hmax r hr).trans_eq he.symm
  rw [rayL2_lpNorm hf,rayL2_lpNorm hf]
  refine le_trans (b := lpNorm (u - v) 2 μ) ?_ ?_
  · apply abs_sub_le_iff.mpr
    exact ⟨sub_le_iff_le_add'.mpr (lpNorm_le_lpNorm_add_lpNorm_sub' hv (by norm_num)),
      sub_le_iff_le_add'.mpr (lpNorm_le_lpNorm_add_lpNorm_sub hu (by norm_num))⟩
  rw [← toReal_eLpNorm (hu.sub hv).1]
  have h := eLpNorm_le_of_ae_bound (p := 2) hb
  rw [show μ univ = ENNReal.ofReal s by simp [μ,Real.volume_Icc]] at h
  refine (ENNReal.toReal_mono (by finiteness) h).trans_eq ?_
  rw [ENNReal.toReal_mul,← ENNReal.toReal_rpow,ENNReal.toReal_ofReal hs,
    ENNReal.toReal_ofReal hC,ENNReal.toReal_ofNat,Real.sqrt_eq_rpow,one_div]

theorem continuous_rayL2 (hs : 0 ≤ s) (hf : ContinuousOn f (Icc 0 s ×ˢ univ)) :
    Continuous (rayL2 s f) := by
  apply continuous_iff_continuousAt.mpr
  intro y₀
  have hc := continuous_raySup (continuous_variation hf y₀)
  obtain ⟨t,_,he,_⟩ := raySup_attained hs (continuous_variation hf y₀) y₀
  have hz : raySup s (variation f y₀) y₀ = 0 := by rw [he]; simp [variation]
  have h := ((continuous_const (y := Real.sqrt s)).mul hc).tendsto y₀
  rw [Pi.mul_apply,hz,mul_zero] at h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun y => (Real.norm_eq_abs _).trans_le (rayL2_sub_le hs hf y y₀)) h

/-- The spatial supremum of actual time norms is exactly the mixed norm. -/
theorem rayL2_sup (hs : 0 ≤ s) (hf : ContinuousOn f (Icc 0 s ×ˢ univ)) :
    (⨆ y, eLpNorm (fun t => f (t,y)) 2 (volume.restrict (Icc 0 s))) =
      eLpNorm (rayL2 s f) ∞ volume := by
  rw [← length_essential (continuous_rayL2 hs hf)]
  apply iSup_congr
  intro y
  rw [← rayL2_eLpNorm hf,Real.enorm_eq_ofReal_abs,rayL2,abs_of_nonneg (Real.sqrt_nonneg _)]

theorem rayL2_bound (hs : 0 ≤ s) (hf : ContinuousOn f (Icc 0 s ×ˢ univ)) (y : V) :
    ENNReal.ofReal (rayL2 s f y) ≤ eLpNorm (rayL2 s f) ∞ volume := by
  rw [← rayL2_sup hs hf, rayL2_eLpNorm hf]
  exact le_iSup_of_le y le_rfl

theorem ray_representatives (hs : 0 < s) (hf : ContinuousOn f (Icc 0 s ×ˢ univ)) :
    Measurable (raySup s f) ∧ Measurable (rayL2 s f) ∧
    ∀ y, ENNReal.ofReal (rayL2 s f y) ≤ eLpNorm (rayL2 s f) ∞ volume :=
  ⟨(continuous_raySup hf).measurable,(continuous_rayL2 hs.le hf).measurable,
    rayL2_bound hs.le hf⟩

end Curvature.Optical.RayRepresentatives
