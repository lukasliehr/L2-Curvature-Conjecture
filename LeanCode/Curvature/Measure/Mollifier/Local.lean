import Curvature.Measure.Mollifier.Convergence
import Curvature.Measure.Mollifier.Weak

/-!
# Convolution in the interior of an open set and local L¹ convergence

Part 1, Lemma 4.19 (`sc:fourier:density`), parts (d) and (f). The
truncation used at an interior point agrees with the original field on
an entire compact neighbourhood of the kernel support. This gives
equality of germs of the convolutions before taking derivatives.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Topology Distributions ENNReal

namespace Curvature.Sobolev.Mollifier

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Opens V} {f g : V → E} {vs : List V} (ρ : Mollifier V) {δ : ℝ} (hδ : 0 < δ)
    {x : V}

theorem convolve_congr (he : EqOn f g (closedBall x (δ * ρ.radius))) :
    ρ.convolve hδ f x = ρ.convolve hδ g x := by
  apply integral_congr_ae
  refine .of_forall fun y ↦ ?_
  dsimp only
  by_cases hy : y ∈ closedBall x (δ * ρ.radius)
  · rw [he hy]
  · have hz := image_eq_zero_of_notMem_tsupport
      (show y ∉ tsupport (fun z ↦ (ρ.dilate hδ).density (x-z)) from
        fun hm ↦ hy (ρ.kernel_support hδ x hm))
    simp [hz]

theorem localize (hx : closedBall x (δ * ρ.radius) ⊆ Ω)
    (hf : LocallyIntegrableOn f Ω) :
    ∃ K : Set V, closedBall x (δ * ρ.radius) ⊆ K ∧ Integrable (K.indicator f) ∧
      ρ.convolve hδ f =ᶠ[𝓝 x] ρ.convolve hδ (K.indicator f) := by
  have hc := isCompact_closedBall x (δ * ρ.radius)
  obtain ⟨η, hη, hK⟩ := hc.exists_cthickening_subset_open Ω.isOpen hx
  let K := cthickening η (closedBall x (δ * ρ.radius))
  have hk : IsCompact K := hc.cthickening
  refine ⟨K, fun y hy ↦ closedBall_subset_cthickening hy η (mem_closedBall_self hη.le),
    (hf.integrableOn_compact_subset hK hk).integrable_indicator hk.measurableSet, ?_⟩
  filter_upwards [ball_mem_nhds x hη] with z hz
  apply ρ.convolve_congr hδ
  intro y hy
  have hw : y - z + x ∈ closedBall x (δ * ρ.radius) := by
    simpa [mem_closedBall, dist_eq_norm] using hy
  apply (indicator_of_mem (s := K) _ f).symm
  apply closedBall_subset_cthickening hw
  rw [mem_closedBall, dist_eq_norm, show y - (y - z + x) = z - x by abel,
    ← dist_eq_norm]
  exact (mem_ball.mp hz).le

theorem contDiffAt_convolve (hx : closedBall x (δ * ρ.radius) ⊆ Ω)
    (hf : LocallyIntegrableOn f Ω) : ContDiffAt ℝ ∞ (ρ.convolve hδ f) x := by
  obtain ⟨K, -, hi, he⟩ := ρ.localize hδ hx hf
  exact (ρ.contDiff_convolve hδ hi.locallyIntegrable).contDiffAt.congr_of_eventuallyEq he

/-- All orders, including zero, commute on a ball contained in the domain. -/
theorem weak_derivative (hx : closedBall x (δ * ρ.radius) ⊆ Ω)
    (h : HasWeakDeriv volume Ω vs f g) :
    directional vs (ρ.convolve hδ f) x = ρ.convolve hδ g x := by
  obtain ⟨K, hK, hi, he⟩ := ρ.localize hδ hx h.source
  rw [(directional_congr he vs).eq_of_nhds, ρ.directional_convolve hδ hi.locallyIntegrable,
    ρ.convolve_weak hδ hx h]
  apply integral_congr_ae
  refine .of_forall fun y ↦ ?_
  dsimp only
  by_cases hy : y ∈ K
  · rw [indicator_of_mem hy]
  · have hn : x - y ∉ tsupport (ρ.dilate hδ).density := by
      intro hm
      apply hy
      apply hK
      rw [mem_closedBall, dist_comm, dist_eq_norm]
      simpa only [mem_closedBall, dist_zero_right, dilate] using (ρ.dilate hδ).support hm
    have hz : (ρ.dilate hδ).density =ᶠ[𝓝 (x-y)] (0 : V → ℝ) :=
      (isClosed_tsupport _).isOpen_compl.eventually_mem hn |>.mono
        fun _ h' ↦ image_eq_zero_of_notMem_tsupport h'
    have hzero (ws : List V) : directional ws (0 : V → ℝ) = 0 := by
      induction ws with
      | nil => rfl
      | cons v ws ih => funext z; simp [directional, ih]
    rw [(directional_congr hz vs).eq_of_nhds, hzero]
    simp

/-- Strict distance from the complement, including the empty complement. -/
def interiorRegion (ρ : Mollifier V) (δ : ℝ) (Ω : Opens V) : Set V :=
  {x ∈ (Ω : Set V) | ENNReal.ofReal (δ * ρ.radius) < infEDist x (Ω : Set V)ᶜ}

theorem closedBall_subset_of_mem (hx : x ∈ ρ.interiorRegion δ Ω) :
    closedBall x (δ * ρ.radius) ⊆ Ω := by
  intro y hy
  by_contra hn
  have hh := infEDist_le_edist_of_mem (x := x) (show y ∈ (Ω : Set V)ᶜ from hn)
  rw [edist_dist, dist_comm] at hh
  exact hx.2.not_ge (hh.trans (ENNReal.ofReal_le_ofReal (mem_closedBall.mp hy)))

theorem weak_derivative_interior (h : HasWeakDeriv volume Ω [x] f g) :
    ContDiffOn ℝ ∞ (ρ.convolve hδ f) (ρ.interiorRegion δ Ω) ∧
    ∀ z ∈ ρ.interiorRegion δ Ω,
      Integrable (fun y ↦ (ρ.dilate hδ).density (z-y) • f y) ∧
      Integrable (fun y ↦ (ρ.dilate hδ).density (z-y) • g y) ∧
      fderiv ℝ (ρ.convolve hδ f) z x = ρ.convolve hδ g z := by
  refine ⟨fun z hz ↦ (ρ.contDiffAt_convolve hδ
    (ρ.closedBall_subset_of_mem hz) h.source).contDiffWithinAt, fun z hz ↦ ?_⟩
  have hs := ρ.closedBall_subset_of_mem hz
  exact ⟨ρ.integrable_kernel hδ hs h.source, ρ.integrable_kernel hδ hs h.target,
    ρ.weak_derivative hδ hs h⟩

theorem tendsto_integral_convolve (hf : LocallyIntegrable f) {K : Set V} (hk : IsCompact K)
    {α : Type*} {l : Filter α} {r : α → ℝ} (hr : ∀ i, 0 < r i)
    (hlim : Tendsto r l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x in K, ‖ρ.convolve (hr i) f x - f x‖) l (𝓝 0) := by
  let C := cthickening ρ.radius K
  have hC : IsCompact C := hk.cthickening
  have hi : MemLp (C.indicator f) 1 :=
    memLp_one_iff_integrable.mpr
      ((hf.integrableOn_isCompact hC).integrable_indicator hC.measurableSet)
  have ht := ρ.tendsto_convolve le_rfl (by simp) hi hr hlim
  have ha : Tendsto (fun i ↦ ∫⁻ x in K, ‖ρ.convolve (hr i) f x - f x‖ₑ) l (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (.of_forall fun _ ↦ bot_le)
    filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with i hi'
    rw [eLpNorm_one_eq_lintegral_enorm]
    refine le_trans (le_of_eq ?_) (lintegral_mono' (Measure.restrict_le_self (s := K)) le_rfl)
    apply setLIntegral_congr_fun hk.measurableSet
    intro x hx
    have hs : closedBall x (r i * ρ.radius) ⊆ C :=
      (closedBall_subset_cthickening hx _).trans
        (cthickening_mono (mul_le_of_le_one_left ρ.pos.le hi'.le) K)
    have he := ρ.convolve_congr (hr i) (f := f) (g := C.indicator f)
      (fun _ hy ↦ (indicator_of_mem (hs hy) f).symm)
    dsimp only [Pi.sub_apply]
    rw [he, indicator_of_mem (closedBall_subset_cthickening hx ρ.radius
      (mem_closedBall_self ρ.pos.le))]
  have hm (i : α) : AEStronglyMeasurable
      (fun x ↦ ρ.convolve (hr i) f x - f x) (volume.restrict K) :=
    (ρ.contDiff_convolve (hr i) hf).continuous.aestronglyMeasurable.sub
      (hf.integrableOn_isCompact hk).aestronglyMeasurable
  simp_rw [integral_norm_eq_lintegral_enorm (hm _)]
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ha

end Curvature.Sobolev.Mollifier
