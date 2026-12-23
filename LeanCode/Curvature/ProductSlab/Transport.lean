import Curvature.Optical.Lapse.Interval
import Curvature.ProductSlab.Bracket
import Curvature.ProductSlab.FluxBound
import Curvature.ProductSlab.HessianBounds
import Curvature.ProductSlab.TimeLines

/-!
# Transport between caps

Lemma `st:fd156-1:transport`. The slice measures agree in the normal labels. On each time line the
increment of a frame derivative is the integral of `n T(e_i φ)`. Hölder in time and the exchange
of the integrals bound the increment of `dφ` by `T(dφ)`, whose slice norms the bracket lemma
controls. The bracket term is absorbed since Z is finite.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Atoms (arraySq Test)
open Optical.NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

namespace Framed

variable {S : ℝ} (D : Framed S) (W : Window S) {f : W.J × Space → ℝ}

/-- The increment along a time line. -/
theorem time_increment (hn : ∀ q, D.n W q ≤ 1) (hf : SmoothScalar A f) (x : Space) (r s : W.J) :
    ‖f (r,x) - f (s,x)‖ₑ ≤ ∫⁻ τ : W.J, ‖(D.setting W).T f (τ,x)‖ₑ ∂W.dt := by
  wlog hrs : s.val ≤ r.val generalizing r s
  · rw [← enorm_neg,neg_sub]
    exact this s r (le_of_not_ge hrs)
  have hc : Continuous (fun τ : W.J => D.n W (τ,x) * (D.setting W).T f (τ,x)) :=
    ((D.n_continuous W).mul (scalar_continuous (smooth_T _ hf))).comp
      (continuous_id.prodMk continuous_const)
  have hd (τ : ℝ) (hτ : τ ∈ Icc W.a W.b) := D.timeLine_deriv W hf r x ⟨τ,hτ⟩
  let G : ℝ → ℝ := fun τ => D.n W (timeLine W r x τ) * (D.setting W).T f (timeLine W r x τ)
  have hG (τ : W.J) : G τ.val = D.n W (τ,x) * (D.setting W).T f (τ,x) := by
    simp only [G,timeLine_mem]
  have hGc : ContinuousOn G (Icc W.a W.b) := by
    rw [continuousOn_iff_continuous_restrict]
    exact hc.congr fun τ => (hG τ).symm
  have h := Optical.Lapse.interval_ftc (f := fun τ => f (timeLine W r x τ)) (g := G)
    (fun τ hτ => (hd τ hτ).continuousWithinAt) hGc
    (fun τ hτ => ((hd τ (Ioo_subset_Icc_self hτ)).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)).congr_deriv
      (hG ⟨τ,Ioo_subset_Icc_self hτ⟩).symm) s.property.1 hrs r.property.2
  have h₁ := h.2
  simp only [timeLine_mem] at h₁
  rw [h₁]
  refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono_set
    (Icc_subset_Icc s.property.1 r.property.2)).trans ?_)
  rw [← Window.lintegral_dt W fun τ => ‖G τ‖ₑ]
  refine lintegral_mono fun τ => ?_
  rw [hG,enorm_mul]
  refine mul_le_of_le_one_left' ?_
  rw [Real.enorm_of_nonneg (D.n_pos W _).le]
  exact ENNReal.ofReal_le_one.mpr (hn _)

/-- The volume of a slice is σ-finite. -/
instance (t : D.J) : SFinite (D.μ t) := by
  have h : D.μ t = volume.withDensity fun x => ENNReal.ofReal (sliceDensity D.G (t,x)) :=
    slice_measure (D.riemannian t)
  rw [h]
  infer_instance

/-- The square increment of one component on a slice. -/
theorem increment_square (hn : ∀ q, D.n W q ≤ 1) (hf : SmoothScalar A f) (r s : W.J) :
    eLpNorm (fun x => f (r,x) - f (s,x)) 2 (D.μ (D.time W r)) ^ 2 ≤
      ∫⁻ τ, D.norm W 2 ((D.setting W).T f) τ ^ 2 ∂W.dt := by
  have hT : Measurable fun z : W.J × Space => ‖(D.setting W).T f z‖ₑ ^ 2 :=
    (scalar_continuous (smooth_T (D.setting W) hf)).measurable.enorm.pow_const 2
  have h (x : Space) : ‖f (r,x) - f (s,x)‖ₑ ^ 2 ≤
      ∫⁻ τ : W.J, ‖(D.setting W).T f (τ,x)‖ₑ ^ 2 ∂W.dt := by
    have hc : Continuous fun τ : W.J => (D.setting W).T f (τ,x) :=
      (scalar_continuous (smooth_T (D.setting W) hf)).comp
        (continuous_id.prodMk continuous_const)
    have h₁ := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := W.dt) (p := 1) (q := 2)
      one_le_two hc.aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_enorm] at h₁
    rw [← enorm_square]
    refine pow_le_pow_left' ((D.time_increment W hn hf x r s).trans (h₁.trans ?_)) 2
    exact mul_le_of_le_one_right' (ENNReal.rpow_le_one (W.length_le_one D.le_one) (by norm_num))
  rw [enorm_square]
  refine (lintegral_mono h).trans ?_
  rw [lintegral_lintegral_swap (f := fun x τ => ‖(D.setting W).T f (τ,x)‖ₑ ^ 2)
    (hT.comp measurable_swap).aemeasurable]
  refine le_of_eq (lintegral_congr fun τ => ?_)
  rw [D.volume_constant W r τ]
  exact (enorm_square _).symm

/-- The slice norm of the increment of the spatial gradient. -/
theorem gradient_increment (hn : ∀ q, D.n W q ≤ 1) (hf : SmoothScalar A f) (r s : W.J) :
    D.norm W 2 (gradLen (D.setting W) f) r ≤ D.norm W 2 (gradLen (D.setting W) f) s +
      D.mixed W ⊤ 2 (mixedLen (D.setting W) f) := by
  have hd (i : Fin 3) := smooth_d (D.setting W) hf i
  have hr (t : W.J) : Continuous fun x : Space => (t,x) := continuous_const.prodMk continuous_id
  have cm := mixedLen_continuous (D.setting W) hf
  have cu (i : Fin 3) : Continuous fun x : Space =>
      (D.setting W).d f (r,x) i - (D.setting W).d f (s,x) i :=
    ((scalar_continuous (hd i)).comp (hr r)).sub ((scalar_continuous (hd i)).comp (hr s))
  have h₁ : eLpNorm (fun x => √(∑ i, ((D.setting W).d f (r,x) i - (D.setting W).d f (s,x) i) ^ 2))
      2 (D.μ (D.time W r)) ≤ D.mixed W ⊤ 2 (mixedLen (D.setting W) f) := by
    refine (ENNReal.pow_le_pow_left_iff (n := 2) two_ne_zero).mp ?_
    rw [array_two fun i => (cu i).aestronglyMeasurable]
    refine (Finset.sum_le_sum fun i _ => D.increment_square W hn (hd i) r s).trans ?_
    have hm (i : Fin 3) : Measurable fun τ => D.norm W 2 ((D.setting W).T fun q =>
        (D.setting W).d f q i) τ ^ 2 := ((D.slice_sup W (scalar_continuous
          (smooth_T (D.setting W) (hd i))) one_le_two).1).pow_const 2
    rw [← lintegral_finsetSum _ fun i _ => hm i]
    refine (lintegral_mono fun τ => ?_).trans ((lintegral_const _).trans_le
      (mul_le_of_le_one_right' (W.length_le_one D.le_one)))
    refine (array_two fun i => ((scalar_continuous (smooth_T (D.setting W) (hd i))).comp
      (hr τ)).aestronglyMeasurable).symm.trans_le ?_
    exact pow_le_pow_left' (D.norm_le_mixed W cm one_le_two τ) 2
  have hg : Continuous fun x : Space => gradLen (D.setting W) f (s,x) :=
    (gradLen_continuous (D.setting W) hf).comp (hr s)
  have hs : Continuous fun x : Space =>
      √(∑ i, ((D.setting W).d f (r,x) i - (D.setting W).d f (s,x) i) ^ 2) :=
    Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => (cu i).pow 2)
  refine (eLpNorm_mono_real (g := fun x => gradLen (D.setting W) f (s,x) +
    √(∑ i, ((D.setting W).d f (r,x) i - (D.setting W).d f (s,x) i) ^ 2)) fun x => ?_).trans
      ((eLpNorm_add_le hg.aestronglyMeasurable hs.aestronglyMeasurable one_le_two).trans
        (add_le_add (le_of_eq ?_) h₁))
  · rw [Real.norm_of_nonneg (gradLen_nonneg _ _ _)]
    refine le_trans (le_of_eq ?_) (length_add_le (fun i => (D.setting W).d f (s,x) i)
      fun i => (D.setting W).d f (r,x) i - (D.setting W).d f (s,x) i)
    simp only [add_sub_cancel]
    rfl
  · rw [D.volume_constant W r s]
    rfl

end Framed

namespace Data

variable {S : ℝ} {D : Data S} {W : Window S} {b K : ℝ} {f : W.J × Space → ℝ}

/-- **Lemma** `st:fd156-1:transport`. -/
theorem transport (hS : D.Sobolev W K) (hc : D.Coefficients W b) (hK : 1 ≤ K)
    (hn : ∀ q, D.n W q ≤ 1) (hs : 3 * K * b ≤ 1/2) (hf : Test A f) (s : W.J) :
    D.Z W f ≤ 2 * D.Z₀ W f s + 3 * D.Y W f := by
  have hZ := (slice_norms_finite D W hf).2.1
  have h₁ : D.Z W f ≤ D.Z₀ W f s + (D.Y W f + ENNReal.ofReal (1/2) * (D.Y W f + D.Z W f)) := by
    refine iSup_le fun t => ?_
    rw [Framed.Z₀,Framed.gradNorm,Framed.gradNorm,herm_gradLen_real]
    refine (D.gradient_increment W hn hf.smooth t s).trans (add_le_add_right
      ((bracket hS hc hK hf).2.2.2.trans (add_le_add_right (mul_le_mul_left
        (ENNReal.ofReal_le_ofReal hs) _) _)) _)
  have h₂ : ENNReal.ofReal (1/2) = 2⁻¹ := by
    rw [one_div,ENNReal.ofReal_inv_of_pos two_pos,ENNReal.ofReal_ofNat]
  rw [h₂] at h₁
  refine (absorb_half hZ.ne (b := D.Z₀ W f s + (D.Y W f + 2⁻¹ * D.Y W f))
    (h₁.trans_eq (by ring))).trans_eq ?_
  have h₃ : 2 * (2⁻¹ * D.Y W f) = D.Y W f := by
    rw [← mul_assoc,ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,one_mul]
  rw [mul_add,mul_add,h₃]
  ring

end Data
end Curvature.ProductSlab
