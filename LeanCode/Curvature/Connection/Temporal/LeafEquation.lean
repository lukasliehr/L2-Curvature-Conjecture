import Curvature.Analysis.CompactParameter
import Curvature.Connection.Temporal.EnergyStep
import Curvature.Connection.Temporal.NormalProduct

/-!
# Weak equations on one leaf and their time derivative

For `st:fd038-2:potential-array`. A weak equation in divergence form which holds on every leaf can
be differentiated in time for a fixed test. On one leaf a smooth function in `L⁶` with gradient in
`L²` is an admissible test for its own equation. This bounds its energy by the source.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Connection.Temporal.LeafEquation

open Harmonic (X)
open Bel (ChartSmooth)
open Optical.NormalData (Event)
open Sobolev (classicalGradient axis S₃ S₃_pos)
open EnergyTest (extend_test smooth_weakGradient)

local notation "Mat₃" => Matrix (Fin 3) (Fin 3) ℝ

section Tests

variable {v : X → ℝ}

theorem sum_axes (w : X) : ∑ a, w a • axis a = w := by
  ext b
  simp [axis,Pi.single_apply]

theorem gradient_pair (x w : X) : ⟪w,classicalGradient v x⟫ = fderiv ℝ v x w := by
  conv_rhs => rw [← sum_axes w]
  simp only [map_sum,map_smul,smul_eq_mul]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  change fderiv ℝ v x (axis j) * w j = _
  ring

theorem gradient_zero {x : X} (hx : x ∉ tsupport v) : classicalGradient v x = 0 := by
  have h : fderiv ℝ v x = 0 := image_eq_zero_of_notMem_tsupport fun h' =>
    hx (tsupport_fderiv_subset ℝ h')
  ext j
  change fderiv ℝ v x (axis j) = 0
  rw [h]
  rfl

theorem integrable_test {f : X → ℝ} (hf : Continuous f) (hv : Continuous v)
    (hc : HasCompactSupport v) : Integrable (fun x => f x * v x) volume :=
  (hf.mul hv).integrable_of_hasCompactSupport hc.mul_left

theorem integrable_flux {Y : X → X} (hY : Continuous Y) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) : Integrable (fun x => ⟪Y x,classicalGradient v x⟫) volume := by
  refine (hY.inner (Sobolev.classicalGradient_continuous
    (hv.of_le (by simp)))).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro hc fun x hx => ?_
  rw [gradient_zero hx,inner_zero_right]

/-- The divergence of a smooth vector field on `ℝ³`. -/
def flatDiv (W : X → X) (x : X) : ℝ := ∑ a, fderiv ℝ W x (axis a) a

theorem flatDiv_continuous {W : X → X} (hW : ContDiff ℝ ∞ W) : Continuous (flatDiv W) :=
  continuous_finsetSum _ fun a _ => (PiLp.continuous_apply 2 _ a).comp
    ((hW.continuous_fderiv (by simp)).clm_apply continuous_const)

theorem parts {W : X → X} (hW : ContDiff ℝ ∞ W) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) :
    ∫ x, ⟪W x,classicalGradient v x⟫ = -∫ x, flatDiv W x * v x := by
  have hw (a : Fin 3) : ContDiff ℝ ∞ fun x => W x a :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) a : X →L[ℝ] ℝ).contDiff.comp hW
  have hd (a : Fin 3) (x : X) : fderiv ℝ (fun y => W y a) x (axis a) = fderiv ℝ W x (axis a) a := by
    have h := ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) a : X →L[ℝ] ℝ).hasFDerivAt.comp x
      (hW.differentiable (by simp) x).hasFDerivAt).fderiv
    exact DFunLike.congr_fun h (axis a)
  have hv₁ (a : Fin 3) : Continuous fun x => fderiv ℝ v x (axis a) :=
    (hv.continuous_fderiv (by simp)).clm_apply continuous_const
  have hw₁ (a : Fin 3) : Continuous fun x => fderiv ℝ (fun y => W y a) x (axis a) :=
    ((hw a).continuous_fderiv (by simp)).clm_apply continuous_const
  have hc₁ (a : Fin 3) : HasCompactSupport fun x => fderiv ℝ v x (axis a) :=
    hc.fderiv_apply (𝕜 := ℝ) (axis a)
  have i₁ (a : Fin 3) : Integrable (fun x => W x a * fderiv ℝ v x (axis a)) volume :=
    ((hw a).continuous.mul (hv₁ a)).integrable_of_hasCompactSupport (hc₁ a).mul_left
  have i₂ (a : Fin 3) : Integrable (fun x => fderiv ℝ (fun y => W y a) x (axis a) * v x) volume :=
    integrable_test (hw₁ a) hv.continuous hc
  have h (a : Fin 3) : ∫ x, W x a * fderiv ℝ v x (axis a) =
      -∫ x, fderiv ℝ (fun y => W y a) x (axis a) * v x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (i₂ a) (i₁ a)
      (integrable_test (hw a).continuous hv.continuous hc)
      (fun x _ => (hw a).differentiable (by simp) x) (fun x _ => hv.differentiable (by simp) x)
  have e₁ (x : X) : ⟪W x,classicalGradient v x⟫ = ∑ a, W x a * fderiv ℝ v x (axis a) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    change fderiv ℝ v x (axis j) * W x j = _
    ring
  have e₂ (x : X) : flatDiv W x * v x = ∑ a, fderiv ℝ (fun y => W y a) x (axis a) * v x := by
    rw [flatDiv,Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [hd]
  simp only [e₁,e₂]
  rw [integral_finsetSum _ fun a _ => i₁ a,integral_finsetSum _ fun a _ => i₂ a,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => h a

/-- Integration by parts for a sum of smooth fields `V_i W_i`. The derivatives of the scalar
factors move to the test and to the vector factors. -/
theorem flux_form {ι : Type*} [Fintype ι] {Y : X → X} (hY : Continuous Y) {V : ι → X → ℝ}
    {W : ι → X → X} (hV : ∀ i, ContDiff ℝ ∞ (V i)) (hW : ∀ i, ContDiff ℝ ∞ (W i))
    (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    (h : ∫ x, ⟪Y x,classicalGradient v x⟫ = ∫ x, (∑ i, fderiv ℝ (V i) x (W i x)) * v x) :
    ∫ x, ⟪Y x + ∑ i, V i x • W i x,classicalGradient v x⟫ =
      ∫ x, -(∑ i, V i x * flatDiv (W i) x) * v x := by
  have hZ : ContDiff ℝ ∞ fun x => ∑ i, V i x • W i x :=
    ContDiff.sum fun i _ => (hV i).smul (hW i)
  have hd (x : X) : flatDiv (fun x => ∑ i, V i x • W i x) x =
      ∑ i, fderiv ℝ (V i) x (W i x) + ∑ i, V i x * flatDiv (W i) x := by
    have hD : HasFDerivAt (fun x => ∑ i, V i x • W i x)
        (∑ i, (V i x • fderiv ℝ (W i) x + (fderiv ℝ (V i) x).smulRight (W i x))) x :=
      HasFDerivAt.fun_sum fun i _ => ((hV i).differentiable (by simp) x).hasFDerivAt.fun_smul
        ((hW i).differentiable (by simp) x).hasFDerivAt
    rw [flatDiv,hD.fderiv,← Finset.sum_add_distrib]
    have hs (a : Fin 3) : (∑ i, (V i x • fderiv ℝ (W i) x + (fderiv ℝ (V i) x).smulRight (W i x)))
        (axis a) a = ∑ i, (V i x * fderiv ℝ (W i) x (axis a) a +
          fderiv ℝ (V i) x (axis a) * W i x a) := by
      rw [_root_.sum_apply,WithLp.ofLp_sum,Finset.sum_apply]
      rfl
    simp only [hs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : fderiv ℝ (V i) x (W i x) = ∑ a, W i x a * fderiv ℝ (V i) x (axis a) := by
      conv_lhs => rw [← sum_axes (W i x)]
      simp only [map_sum,map_smul,smul_eq_mul]
    rw [he,flatDiv,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hs : Continuous fun x => ∑ i, fderiv ℝ (V i) x (W i x) :=
    continuous_finsetSum _ fun i _ =>
      ((hV i).continuous_fderiv (by simp)).clm_apply (hW i).continuous
  have hf : Continuous fun x => ∑ i, V i x * flatDiv (W i) x :=
    continuous_finsetSum _ fun i _ => (hV i).continuous.mul (flatDiv_continuous (hW i))
  simp only [inner_add_left]
  rw [integral_add (integrable_flux hY hv hc) (integrable_flux hZ.continuous hv hc),h,
    parts hZ hv hc,← sub_eq_add_neg,← integral_sub (integrable_test hs hv.continuous hc)
      (integrable_test (flatDiv_continuous hZ) hv.continuous hc)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change _ - flatDiv (fun x => ∑ i, V i x • W i x) x * v x = _
  rw [hd x]
  ring

end Tests

section Time

variable {Ω : Set Event} {a b s : ℝ}

/-- For a fixed test, a weak equation on all leaves of a nontrivial interval can be differentiated
in time, within the interval at its ends. -/
theorem differentiate {Y : Event → X} {f : Event → ℝ} (hY : ChartSmooth Ω Y)
    (hf : ChartSmooth Ω f) (hu : UniqueDiffOn ℝ Ω) (hab : a < b)
    (hm : ∀ r ∈ Icc a b, ∀ x : X, (r,x) ∈ Ω)
    (h : ∀ r ∈ Icc a b, ∀ v : X → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ∫ x, ⟪Y (r,x),classicalGradient v x⟫ = ∫ x, f (r,x) * v x) (hs : s ∈ Icc a b)
    {v : X → ℝ} (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
    ∫ x, ⟪dot Ω Y (s,x),classicalGradient v x⟫ = ∫ x, dot Ω f (s,x) * v x := by
  have hD : Continuous (classicalGradient v) :=
    Sobolev.classicalGradient_continuous (hv.of_le (by simp))
  have hK : IsCompact (tsupport v) := hc
  have e₁ (W : X → X) : ∫ x in tsupport v, ⟪W x,classicalGradient v x⟫ =
      ∫ x, ⟪W x,classicalGradient v x⟫ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [gradient_zero hx,inner_zero_right]
  have e₂ (w : X → ℝ) : ∫ x in tsupport v, w x * v x = ∫ x, w x * v x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]
  have hp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : Event → F}
      (hk : ChartSmooth Ω k) : ContinuousOn k (Icc a b ×ˢ tsupport v) :=
    hk.smoothOn.continuousOn.mono fun z hz => hm z.1 hz.1 z.2
  have d₁ := hasDerivWithinAt_setIntegral_compact (μ := volume)
    (f := fun r x => ⟪Y (r,x),classicalGradient v x⟫)
    (g := fun r x => ⟪dot Ω Y (r,x),classicalGradient v x⟫) (convex_Icc a b) hK
    ((hp hY).inner (hD.comp continuous_snd).continuousOn)
    ((hp (dot_smooth hY hu)).inner (hD.comp continuous_snd).continuousOn)
    (fun r hr x _ => by
      have h' := (time_has hY (fun r' hr' => hm r' hr' x) hr).inner ℝ
        (hasDerivWithinAt_const r (Icc a b) (classicalGradient v x))
      simpa only [inner_zero_right,zero_add] using h') hs
  have d₂ := hasDerivWithinAt_setIntegral_compact (μ := volume)
    (f := fun r x => f (r,x) * v x) (g := fun r x => dot Ω f (r,x) * v x) (convex_Icc a b) hK
    ((hp hf).mul (hv.continuous.comp continuous_snd).continuousOn)
    ((hp (dot_smooth hf hu)).mul (hv.continuous.comp continuous_snd).continuousOn)
    (fun r hr x _ => (time_has hf (fun r' hr' => hm r' hr' x) hr).mul_const _) hs
  have he (r : ℝ) (hr : r ∈ Icc a b) :
      ∫ x in tsupport v, ⟪Y (r,x),classicalGradient v x⟫ = ∫ x in tsupport v, f (r,x) * v x := by
    rw [e₁ fun x => Y (r,x),e₂ fun x => f (r,x)]
    exact h r hr v hv hc
  have hq := (uniqueDiffOn_Icc hab s hs).eq_deriv _ d₁ (d₂.congr he (he s hs))
  rwa [e₁ fun x => dot Ω Y (s,x),e₂ fun x => dot Ω f (s,x)] at hq

end Time

section Energy

/-- A smooth function in `L⁶` with gradient in `L²` which solves a weak equation in divergence form
is bounded by its source. -/
theorem energy_bound {ℓ L : ℝ} (hℓ : 0 < ℓ) {Q : X → Mat₃} (hQ : Continuous Q)
    (hl : ∀ x (v : X), ℓ * ‖v‖ ^ 2 ≤ ⟪euclideanOperator (Q x) v,v⟫)
    (hL : ∀ x, ‖euclideanOperator (Q x)‖ ≤ L) {z : X → ℝ} (hz : ContDiff ℝ ∞ z)
    (h₆ : MemLp z 6 volume) (h₂ : MemLp (classicalGradient z) 2 volume) {F : X → X} {f : X → ℝ}
    (hF : MemLp F 2 volume) (hf : MemLp f (6/5) volume)
    (hw : ∀ v : X → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ∫ x, ⟪euclideanOperator (Q x) (classicalGradient z x) + F x,classicalGradient v x⟫ =
        ∫ x, f x * v x) :
    ENNReal.ofReal ℓ * eLpNorm (classicalGradient z) 2 volume ≤
        eLpNorm F 2 volume + ENNReal.ofReal S₃ * eLpNorm f (6/5) volume ∧
      eLpNorm z 6 volume ≤ ENNReal.ofReal S₃ * eLpNorm (classicalGradient z) 2 volume := by
  have hzc : Continuous (classicalGradient z) :=
    Sobolev.classicalGradient_continuous (hz.of_le (by simp))
  have hS := (sobolev_six (smooth_weakGradient hz) h₆ h₂).1
  refine ⟨?_,hS⟩
  let G : X → X := fun x => euclideanOperator (Q x) (classicalGradient z x)
  have hG : MemLp G 2 volume := by
    refine h₂.of_le_mul (c := L) ?_ (.of_forall fun x => ?_)
    · have hc (i j : Fin 3) : Continuous fun x => Q x i j :=
        (continuous_apply j).comp ((continuous_apply i).comp hQ)
      exact (EnergyTest.flux_measurable (fun i j => (hc i j).measurable)
        hzc.measurable).aestronglyMeasurable
    · exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hL x) (norm_nonneg _))
  have ht := extend_test (hG.add hF) hf.neg (fun v hv hc => by
    refine (hw v hv hc).trans ?_
    rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change f x * v x = -(-f x * v x)
    ring) (smooth_weakGradient hz) h₆ h₂
  have e₂ : (2:ℝ≥0∞)⁻¹ + 2⁻¹ = 1⁻¹ := by rw [ENNReal.inv_two_add_inv_two,inv_one]
  have e₆ : (6/5:ℝ≥0∞)⁻¹ + 6⁻¹ = 1⁻¹ := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),ENNReal.toReal_add (by simp) (by simp)]
    norm_num
  have int₂ {H : X → X} (hH : MemLp H 2 volume) :
      Integrable (fun x => ⟪H x,classicalGradient z x⟫) volume := by
    rw [← memLp_one_iff_integrable]
    exact ⟨hH.1.inner h₂.1,(holder_bound e₂ (B := fun a b : X => ⟪a,b⟫)
      (fun a b => norm_inner_le_norm a b) hH.1 h₂.1).trans_lt (ENNReal.mul_lt_top hH.2 h₂.2)⟩
  have int₆ : Integrable (fun x => f x * z x) volume := by
    rw [← memLp_one_iff_integrable]
    exact ⟨hf.1.mul h₆.1,(holder_bound e₆ (B := fun a b : ℝ => a * b)
      (fun a b => (norm_mul a b).le) hf.1 h₆.1).trans_lt (ENNReal.mul_lt_top hf.2 h₆.2)⟩
  set N := (eLpNorm (classicalGradient z) 2 volume).toReal
  have hN : ENNReal.ofReal N = eLpNorm (classicalGradient z) 2 volume :=
    ENNReal.ofReal_toReal h₂.2.ne
  have b₂ : |∫ x, ⟪F x,classicalGradient z x⟫| ≤ (eLpNorm F 2 volume).toReal * N := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [integral_norm_eq_lintegral_enorm (int₂ hF).1,← eLpNorm_one_eq_lintegral_enorm,
      ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hF.2.ne h₂.2.ne)
      (holder_bound e₂ (B := fun a b : X => ⟪a,b⟫) (fun a b => norm_inner_le_norm a b) hF.1 h₂.1)
  have b₆ : |∫ x, f x * z x| ≤ (eLpNorm f (6/5) volume).toReal * (S₃ * N) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [integral_norm_eq_lintegral_enorm int₆.1,← eLpNorm_one_eq_lintegral_enorm,
      ← ENNReal.toReal_ofReal S₃_pos.le,← ENNReal.toReal_mul,← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.2.ne
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₂.2.ne))
      ((holder_bound e₆ (B := fun a b : ℝ => a * b) (fun a b => (norm_mul a b).le) hf.1
        h₆.1).trans (mul_le_mul_right hS _))
  have hq : ℓ * N ^ 2 ≤ ∫ x, ⟪G x,classicalGradient z x⟫ := by
    rw [Sobolev.eLpNorm_two_sq h₂,← integral_const_mul]
    exact integral_mono (((memLp_two_iff_integrable_sq_norm h₂.1).mp h₂).const_mul _) (int₂ hG)
      fun x => hl x _
  have hsum : ∫ x, ⟪G x,classicalGradient z x⟫ =
      (∫ x, f x * z x) - ∫ x, ⟪F x,classicalGradient z x⟫ := by
    have h₁ : ∫ x, ⟪(G + F) x,classicalGradient z x⟫ =
        (∫ x, ⟪G x,classicalGradient z x⟫) + ∫ x, ⟪F x,classicalGradient z x⟫ :=
      (integral_congr_ae (.of_forall fun x => inner_add_left _ _ _)).trans
        (integral_add (int₂ hG) (int₂ hF))
    have h₂' : -∫ x, (-f) x * z x = ∫ x, f x * z x := by
      rw [← integral_neg]
      refine integral_congr_ae (.of_forall fun x => ?_)
      change -(-f x * z x) = f x * z x
      ring
    exact eq_sub_of_add_eq (h₁.symm.trans (ht.trans h₂'))
  have hN₀ : 0 ≤ N := ENNReal.toReal_nonneg
  have hreal : ℓ * N ≤ (eLpNorm F 2 volume).toReal + S₃ * (eLpNorm f (6/5) volume).toReal := by
    rcases hN₀.eq_or_lt with h₀ | h₀
    · rw [← h₀,mul_zero]
      exact add_nonneg ENNReal.toReal_nonneg (mul_nonneg S₃_pos.le ENNReal.toReal_nonneg)
    · refine le_of_mul_le_mul_right ?_ h₀
      have h₅ := (hq.trans_eq hsum).trans (sub_le_sub (abs_le.mp b₆).2 (abs_le.mp b₂).1)
      linarith [h₅]
  rw [← hN,← ENNReal.ofReal_mul hℓ.le,← ENNReal.ofReal_toReal hF.2.ne,
    ← ENNReal.ofReal_toReal hf.2.ne,← ENNReal.ofReal_mul S₃_pos.le,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg S₃_pos.le ENNReal.toReal_nonneg)]
  exact ENNReal.ofReal_le_ofReal hreal

end Energy

end Curvature.Connection.Temporal.LeafEquation
