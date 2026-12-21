import Curvature.Graph.WeakCoordinates.Pull
import Curvature.Sobolev.LocalSmoothness.Cutoff
import Curvature.Measure.Mollifier.Convergence

/-!
# Compact approximation for the coordinate chain rule

A single cutoff is one near the compact set. Its global first-order
weak derivatives commute with convolution. Local L² convergence
suffices to pass every compact real test, even when the given local
exponent is larger.

See `st:fm030-1:weak-coordinates`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Graph
open Sobolev
open Green (LocalLp)
open Harmonic.FixedChart (Strong)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} {Ω : Opens X} {f g : X → E}
    {A : X → X →L[ℝ] E} {H : X → X →L[ℝ] X →L[ℝ] E}
    {P : OpenPartialHomeomorph X X} {η : X → ℝ} {K : Set X}

theorem strong_test {u : ℕ → X → E} (hu : Strong (volume.restrict K) 2 u f)
    (φ : 𝓓(Ω,ℝ)) (hφ : tsupport φ ⊆ K) :
    Tendsto (fun n => ∫ x, φ x • u n x) atTop (𝓝 (∫ x, φ x • f x)) := by
  let μ : Measure X := volume.restrict K
  have hp : MemLp φ 2 μ := φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  have ht := ENNReal.Tendsto.const_mul (a := eLpNorm φ 2 μ) hu.tendsto (.inr hp.2.ne)
  rw [mul_zero] at ht
  have he (v : X → E) : (∫ x, φ x • v x) = ∫ x, φ x • v x ∂μ := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport φ from mt (@hφ x) hx),zero_smul]
  simp_rw [he]
  rw [tendsto_iff_enorm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) ?_
  intro n
  have hi : Integrable (fun x => φ x • u n x) μ :=
    memLp_one_iff_integrable.mp ((hu.mem n).smul hp)
  have hj : Integrable (fun x => φ x • f x) μ :=
    memLp_one_iff_integrable.mp (hu.limit.smul hp)
  dsimp only
  rw [← integral_sub hi hj]
  simp only [← smul_sub]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← eLpNorm_one_eq_lintegral_enorm]
  exact eLpNorm_smul_le_mul_eLpNorm ((hu.mem n).sub hu.limit).1 hp.1

variable [CompleteSpace E]

private theorem convolve_strong (ρ : Mollifier X) {δ : ℕ → ℝ} (hd : ∀ n, 0 < δ n)
    (hδ : Tendsto δ atTop (𝓝 0)) (hk : IsCompact K)
    (hf : MemLp f 2 volume) (he : EqOn f g K) :
    Strong (volume.restrict K) 2 (fun n => ρ.convolve (hd n) f) g := by
  have ht := ρ.tendsto_convolve (by norm_num) (by simp) hf hd hδ
  refine Strong.congr (u := f) ⟨?_,hf.restrict K,?_⟩
    ((ae_restrict_mem hk.measurableSet).mono fun _ hx => he hx)
  · intro n
    exact local_continuous (Ω := ⊤)
      (ρ.contDiff_convolve (hd n) (hf.locallyIntegrable (by norm_num))).continuous.continuousOn
      K (subset_univ _) hk
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self

theorem WeakOne.compact_approximation (h : WeakOne Ω p f A) (hp : 2 ≤ p)
    (hk : IsCompact K) (hK : K ⊆ Ω) :
    ∃ u : ℕ → X → E, (∀ n, ContDiff ℝ ∞ (u n)) ∧ Strong (volume.restrict K) 2 u f ∧
      ∀ i : Fin 3, Strong (volume.restrict K) 2
        (fun n x => fderiv ℝ (u n) x (axis i)) (fun x => A x (axis i)) := by
  obtain ⟨η,hη,_,hc,hs,⟨U,ho,hsub,he⟩,_⟩ := euclidean_cutoff hk Ω.isOpen hK
  have hv : LocalSquare Ω f := h.value.mono_exponent hp
  have ha (i : Fin 3) : LocalSquare Ω (fun x => A x (axis i)) := (h.first i).mono_exponent hp
  have hm := hv.cutoff hη hc hs
  obtain ⟨ρ,_⟩ := exists_unit_mollifier (V := X)
  have hd (n : ℕ) : 0 < 1 / ((n:ℝ)+1) := by positivity
  have hδ : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun n => ρ.convolve (hd n) (fun x => η x • f x),
    fun n => ρ.contDiff_convolve (hd n) (hm.locallyIntegrable (by norm_num)),
    convolve_strong ρ hd hδ hk hm (fun x hx => by rw [he x (hsub hx),one_smul]),?_⟩
  intro i
  let dη := fun x => fderiv ℝ η x (axis i)
  have hc' : ContDiff ℝ ∞ dη :=
    (hη.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hs' : tsupport dη ⊆ tsupport η := tsupport_fderiv_apply_subset ℝ _
  have hk' : HasCompactSupport dη :=
    (show IsCompact (tsupport η) from hc).of_isClosed_subset (isClosed_tsupport _) hs'
  have hw := (h.weak i).compact_product hv (ha i) hη hc hs
  let g := fun x => η x • A x (axis i) + dη x • f x
  have hg : MemLp g 2 volume := ((ha i).cutoff hη hc hs).add (hv.cutoff hc' hk' (hs'.trans hs))
  have hg' : EqOn g (fun x => A x (axis i)) K := by
    intro x hx
    have H : η =ᶠ[𝓝 x] fun _ => 1 := (ho.eventually_mem (hsub hx)).mono he
    simp [g,dη,H.fderiv_eq,H.eq_of_nhds]
  have H (n : ℕ) (x : X) :
      fderiv ℝ (ρ.convolve (hd n) (fun y => η y • f y)) x (axis i) = ρ.convolve (hd n) g x :=
    ρ.weak_derivative_global (hd n) hw x
  simp_rw [H]
  exact convolve_strong ρ hd hδ hk hg hg'

end Curvature.Graph
