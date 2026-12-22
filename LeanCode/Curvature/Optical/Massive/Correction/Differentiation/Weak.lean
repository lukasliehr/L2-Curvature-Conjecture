import Curvature.Optical.Massive.Correction.Differentiation.Riesz

/-!
# An integrable increment bound gives a weak derivative

For `st:a16-massive:correction`, step 2. Testing the representing
vector on scalar tests times arbitrary vectors recovers the Bochner
identity. The continuous representative then has the asserted
increments at every pair of times.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace Distributions
noncomputable section

namespace Curvature.Optical.Massive.Correction.Differentiation

open Fourier.TimeSlices

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {s : ℝ} {F : ℝ → E} {l : ℝ → ℝ}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

private theorem identity (hc : ContinuousOn F (Icc 0 s)) (z : Lp E 2 (length 0 s))
    (hz : ∀ v, ⟪testMap s v,z⟫_ℝ = pairing hc v) : WeakTime 0 s F z := by
  intro φ
  have hf : Integrable F (length 0 s) :=
    (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have h₁ := deriv_test_mul hf φ
  have h₂ := test_mul ((Lp.memLp z).integrable (by norm_num)) φ
  apply ext_inner_left ℝ
  intro x
  let T := innerSL ℝ x
  let v : Tests s E := TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ x) φ
  have hv (t) : v t = φ t • x := rfl
  have hd (t) : deriv v t = deriv φ t • x :=
    deriv_smul_const (φ.contDiff.differentiable (by simp) t) x
  have he := hz v
  rw [L2.inner_def] at he
  have hl : (∫ t, ⟪testMap s v t,z t⟫_ℝ ∂length 0 s) =
      ∫ t, T (φ t • z t) ∂length 0 s := by
    apply integral_congr_ae
    filter_upwards [testMap_ae v] with t ht
    rw [ht,hv,real_inner_smul_left,map_smul]
    rfl
  have hr : pairing hc v = -(∫ t, T (deriv φ t • F t) ∂length 0 s) := by
    change -(∫ t, ⟪deriv v t,F t⟫_ℝ ∂length 0 s) = _
    simp only [hd,real_inner_smul_left,map_smul]
    rfl
  rw [hl,hr,T.integral_comp_comm h₂,T.integral_comp_comm h₁] at he
  change T _ = T _
  rw [map_neg,he,neg_neg]

theorem differentiate (hs : 0 < s) (hc : ContinuousOn F (Icc 0 s))
    (hl : MemLp l 2 (length 0 s)) (hp : ∀ t ∈ Icc 0 s, 0 ≤ l t)
    (hi : ∀ a ∈ Icc 0 s, ∀ b ∈ Icc 0 s, a ≤ b → ‖F b-F a‖ ≤ ∫ t in a..b, l t) :
    ∃ z : ℝ → E, MemLp z 2 (length 0 s) ∧ WeakTime 0 s F z ∧
      Represents 0 s F z F ∧ eLpNorm z 2 (length 0 s) ≤ eLpNorm l 2 (length 0 s) := by
  obtain ⟨z,hz,he⟩ := represent (testMap s) (pairing hc) lpNorm_nonneg
    (pairing_bound hs hc hl hp hi)
  have hw := identity hc z he
  have hm := Lp.memLp z
  have hf : Integrable F (length 0 s) :=
    (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  obtain ⟨U,hU⟩ := representative hs hf (hm.integrable (by norm_num)) hw
  have ha := hU.unique hs hc EventuallyEq.rfl
  refine ⟨z,hm,hw,⟨hc,EventuallyEq.rfl,fun a ha' b hb => ?_⟩,?_⟩
  · rw [← ha ha',← ha hb]
    exact hU.increment a ha' b hb
  · rw [← Lp.enorm_def,← ofReal_norm,← ofReal_lpNorm hl]
    exact ENNReal.ofReal_le_ofReal hz

end Curvature.Optical.Massive.Correction.Differentiation
