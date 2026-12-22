import Curvature.Optical.PlaneEnergy.First
import Curvature.Optical.MetricGronwall

/-!
# Ray transport with an integrated bulk source

Lemma `st:fd109-2:ray-bound`. On each closed ray the time connection is
metric, so the integrating factor bounds the length of a screen tensor of
any rank. The two terms are then measured on the initial section and in
the integrated norm `I`, with a density loss only on the cap.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.PlaneEnergy

open Sharp (X)
open Sharp.Frame (SlabField Smooth ListSpace)
open Planar (Base strip)

variable {K s : ℝ} {r : ℕ} (H : PlaneEnergy K s) {F : SlabField 0 r} {a f : Base → ℝ} {A : ℝ}

theorem Dt_le {z : Base} (hz : z ∈ strip s) (F : SlabField 0 r) :
    H.length (H.Dt F) z ≤ H.length (H.DL F) z := by
  have h := H.lapse z hz
  have hp : 0 < H.n z := (by norm_num : (0:ℝ) < 1/2).trans_le h.1
  have he : H.list (H.DL F) z = (H.n z)⁻¹ • H.list (H.Dt F) z := map_smul _ _ _
  rw [← H.list_norm,← H.list_norm,he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ hp).mpr h.2)

private theorem on_ray {u : Base → ℝ} (hu : ContinuousOn u (strip s)) (x : X) :
    ContinuousOn (fun t => u (t,x)) (Icc 0 s) :=
  RaySup.ray hu x

/-- The metric integrating factor on one closed ray, at every time. -/
theorem ray_estimate (hF : Smooth s F) (ha : ContinuousOn a (strip s))
    (ha₀ : ∀ z ∈ strip s, 0 ≤ a z) (hf : ContinuousOn f (strip s))
    (hf₀ : ∀ z ∈ strip s, 0 ≤ f z) (hA : ∀ y, ∫ t in Icc 0 s, a (t,y) ≤ A)
    (h : ∀ z ∈ strip s, H.length (H.DL F) z ≤ a z * H.length F z + f z)
    {t : ℝ} (ht : t ∈ Icc 0 s) (x : X) :
    H.length F (t,x) ≤ Real.exp A * (H.length F (0,x) + ∫ q in Icc 0 s, f (q,x)) := by
  have hs := H.time.1.le
  have hi {u : Base → ℝ} : ∫ q in (0:ℝ)..s, u (q,x) = ∫ q in Icc 0 s, u (q,x) := by
    rw [intervalIntegral.integral_of_le hs,integral_Icc_eq_integral_Ioc]
  have he := MetricGronwall.estimate (V := fun _ => ListSpace r) (W := fun q => H.list F (q,x))
    (D := fun q => H.list (H.Dt F) (q,x)) (a := fun q => a (q,x)) (f := fun q => f (q,x)) hs
    (by
      simp only [H.list_norm,H.length_sq]
      exact RaySup.ray_deriv ((H.pair_smooth hF hF).of_le (by simp)) x)
    (fun q hq => by
      simp only [H.list_norm,H.length_sq,H.list_pair]
      refine (H.time_pair hF hF hq x).congr_deriv ?_
      rw [H.pair_comm F,two_mul])
    (on_ray ha x).integrableOn_Icc (fun q hq => ha₀ _ ⟨hq,mem_univ _⟩)
    (on_ray hf x).integrableOn_Icc (fun q hq => hf₀ _ ⟨hq,mem_univ _⟩)
    ((ae_restrict_mem measurableSet_Icc).mono fun q hq => by
      rw [H.list_norm,H.list_norm]
      exact (H.Dt_le ⟨hq,mem_univ _⟩ F).trans (h _ ⟨hq,mem_univ _⟩)) t ht
  simp only [H.list_norm,hi] at he
  refine he.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hA x)) ?_)
  exact add_nonneg (Real.sqrt_nonneg _)
    (setIntegral_nonneg measurableSet_Icc fun q hq => hf₀ _ ⟨hq,mem_univ _⟩)

/-- The transport bound. In extended norms no finiteness is needed. -/
theorem ray_bound (hF : Smooth s F) (ha : ContinuousOn a (strip s))
    (ha₀ : ∀ z ∈ strip s, 0 ≤ a z) (hf : ContinuousOn f (strip s))
    (hf₀ : ∀ z ∈ strip s, 0 ≤ f z) (hA : ∀ y, ∫ t in Icc 0 s, a (t,y) ≤ A)
    (h : ∀ z ∈ strip s, H.length (H.DL F) z ≤ a z * H.length F z + f z) :
    H.S F ≤ ENNReal.ofReal (Real.exp A) * (ENNReal.ofReal (√K) * H.cap F 2 + H.I f) := by
  let u : X → ℝ := fun x => H.length F (0,x)
  let v : X → ℝ := fun x => ∫ q in Icc 0 s, f (q,x)
  have hu : AEStronglyMeasurable u volume :=
    (RaySup.slice (H.length_continuous hF) (left_mem_Icc.mpr H.time.1.le)).aestronglyMeasurable
  have hv : AEStronglyMeasurable v volume :=
    (RaySup.measurable hf).prod_swap.integral_prod_right'
  have hb : H.S F ≤ eLpNorm (fun x => Real.exp A * (u x + v x)) 2 volume := by
    refine eLpNorm_mono_enorm fun x => ?_
    rw [enorm_eq_self]
    refine iSup₂_le fun t ht => (ENNReal.ofReal_le_ofReal
      (H.ray_estimate hF ha ha₀ hf hf₀ hA h ht x)).trans ?_
    exact Real.ofReal_le_enorm _
  refine hb.trans ((eLpNorm_const_smul_le (c := Real.exp A) (f := u + v)).trans ?_)
  rw [Real.enorm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul_right ((eLpNorm_add_le hu hv one_le_two).trans (add_le_add ?_ le_rfl)) _
  exact (Sharp.Frame.leaf_two (H.P 0) u).2

end Curvature.Optical.PlaneEnergy
