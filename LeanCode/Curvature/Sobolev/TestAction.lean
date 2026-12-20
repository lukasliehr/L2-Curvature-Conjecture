import Curvature.Sobolev.Hs

/-!
# Compact frequency density and the Sobolev test action

For `st:fourier:Hs-def` and `sc:fourier:hilbert-spaces`, the negative-order
test action is complex bilinear. It uses a reflected frequency and no
conjugation. Expressing it on the stored classes also gives a bound and
injectivity on the completed space.
-/

noncomputable section

open MeasureTheory FourierTransform
open scoped SchwartzMap Real ENNReal

namespace Curvature.Sobolev.Hs

variable {s : ℝ} {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Compact smooth functions are dense in the weighted *frequency* norm.
The inverse Fourier transform transports the chosen approximants to `Hs`. -/
theorem dense_compact_frequency (s : ℝ) :
    Dense {f : Hs s d E | ∃ ψ : 𝓢(Domain d, E), HasCompactSupport ψ ∧
      f.frequency =ᵐ[volume] ψ} := by
  intro f
  refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).mpr fun ε hε ↦ ?_
  obtain ⟨g, hg, gd, he⟩ :=
    MemLp.exist_eLpNorm_sub_le ENNReal.ofNat_ne_top (by norm_num) (Lp.memLp f.stored) hε
  let G := hg.toSchwartzMap gd
  let ψ := weightSchwartz (-s) G
  let u : Hs s d E := ⟨G.toLp 2⟩
  have hc : HasCompactSupport ψ := by
    have hc' : HasCompactSupport (G : Domain d → E) := hg
    refine hc'.mono (Function.support_subset_iff'.mpr fun x hx ↦ ?_)
    rw [show ψ = weightSchwartz (-s) G from rfl, weightSchwartz_apply,
      Function.notMem_support.mp hx, smul_zero]
  refine ⟨u, ⟨ψ, hc, ?_⟩, ?_⟩
  · filter_upwards [G.coeFn_toLp 2] with ξ hξ
    change weight ξ ^ (-s) • (G.toLp 2) ξ = weightSchwartz (-s) G ξ
    rw [hξ, weightSchwartz_apply]
  · have hae : ((f.stored : Domain d → E) - (u.stored : Domain d → E)) =ᵐ[volume]
        ((f.stored : Domain d → E) - g) := by
      filter_upwards [G.coeFn_toLp 2 volume] with ξ hξ
      change f.stored ξ - (G.toLp 2 volume) ξ = f.stored ξ - G ξ
      rw [hξ]
    rw [Metric.mem_closedBall']
    change dist f.stored u.stored ≤ ε
    rw [Lp.dist_def, eLpNorm_congr_ae hae]
    exact (ENNReal.toReal_le_of_le_ofReal hε.le he)

/-- The weighted reflected test is itself a Schwartz map. -/
def reflectedTest (s : ℝ) : 𝓢(Domain d, ℂ) →L[ℂ] 𝓢(Domain d, ℂ) :=
  weightSchwartz (-s) ∘L fourierInvCLM ℂ _

theorem reflectedTest_apply (s : ℝ) (φ : 𝓢(Domain d, ℂ)) (ξ : Domain d) :
    reflectedTest s φ ξ = weight ξ ^ (-s) • (𝓕 φ) (-ξ) := by
  change weightSchwartz (-s) (𝓕⁻ φ) ξ = _
  rw [weightSchwartz_apply, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
    SchwartzMap.fourier_coe]

theorem norm_reflectedTest (s : ℝ) (φ : 𝓢(Domain d, ℂ)) :
    ‖(reflectedTest s φ).toLp 2‖ = ‖ofSchwartz (-s) φ‖ := by
  let g := (weightSchwartz (-s) (𝓕 φ)).toLp 2 volume
  let hn := Measure.measurePreserving_neg (volume : Measure (Domain d))
  have he : (reflectedTest s φ).toLp 2 = Lp.compMeasurePreserving _ hn g := by
    apply Lp.ext
    have hg := (weightSchwartz (-s) (𝓕 φ)).coeFn_toLp 2 volume
    filter_upwards [(reflectedTest s φ).coeFn_toLp 2, Lp.coeFn_compMeasurePreserving g hn,
      hn.quasiMeasurePreserving.ae_eq_comp hg] with ξ ht hc hg'
    rw [ht, hc, hg']
    simp only [Function.comp_apply, reflectedTest_apply, weightSchwartz_apply, weight_neg]
  rw [he, Lp.norm_compMeasurePreserving]
  exact (store (-s) d ℂ).norm_map (ofSchwartz (-s) φ)

variable [CompleteSpace E]

/-- The order-paired Schwartz test action as a continuous linear map
in each variable. -/
def action (s : ℝ) : Hs s d E →L[ℂ] 𝓢'(Domain d, E) :=
  PointwiseConvergenceCLM.precomp E (reflectedTest s) ∘L
  Lp.toTemperedDistributionCLM E volume 2 ∘L
    (store s d E).toContinuousLinearEquiv.toContinuousLinearMap

theorem action_stored (f : Hs s d E) (φ : 𝓢(Domain d, ℂ)) :
    action s f φ = ∫ ξ, reflectedTest s φ ξ • f.stored ξ :=
  Lp.toTemperedDistribution_apply f.stored (reflectedTest s φ)

/-- The formula from `sc:fourier:negative-action`, including negative orders. -/
theorem action_integral (f : Hs s d E) (φ : 𝓢(Domain d, ℂ)) :
    action s f φ = ∫ ξ, 𝓕 φ (-ξ) • f.frequency ξ := by
  rw [action_stored]
  simp_rw [reflectedTest_apply, frequency, smul_assoc, smul_comm (weight _ ^ (-s))]

omit [CompleteSpace E] in
theorem integrable_action (f : Hs s d E) (φ : 𝓢(Domain d, ℂ)) :
    Integrable fun ξ ↦ 𝓕 φ (-ξ) • f.frequency ξ := by
  have h := memLp_one_iff_integrable.mp
    ((Lp.memLp f.stored).smul ((reflectedTest s φ).memLp 2))
  refine h.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp only [Pi.smul_apply', reflectedTest_apply, frequency, smul_assoc,
    smul_comm (weight _ ^ (-s))]

theorem action_norm_le (f : Hs s d E) (φ : 𝓢(Domain d, ℂ)) :
    ‖action s f φ‖ ≤ ‖f‖ * ‖ofSchwartz (-s) φ‖ := by
  let h := (reflectedTest s φ).toLp 2
  have he : action s f φ = ∫ ξ, (h • f.stored : Lp E 1 volume) ξ := by
    rw [action_stored]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_lpSMul (r := 1) h f.stored, (reflectedTest s φ).coeFn_toLp 2]
      with ξ hξ ht
    rw [hξ]
    change _ = ((reflectedTest s φ).toLp 2) ξ • f.stored ξ
    rw [ht]
  rw [he]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← L1.norm_eq_integral_norm]
  refine (Lp.norm_smul_le h f.stored).trans ?_
  rw [mul_comm, show ‖h‖ = _ from norm_reflectedTest s φ]
  exact le_rfl

/-- The Schwartz test action separates all orders, by testing against
the inverse of the reflected weighted transform. -/
theorem action_separates {f : Hs s d E} (h : ∀ φ, action s f φ = 0) : f = 0 := by
  have he : (f.stored : 𝓢'(Domain d, E)) = 0 := by
    ext φ
    have hφ := h (𝓕 (weightSchwartz s φ))
    rw [action_stored] at hφ
    have ht : reflectedTest s (𝓕 (weightSchwartz s φ)) = φ := by
      change weightSchwartz (-s) (𝓕⁻ (𝓕 (weightSchwartz s φ))) = φ
      rw [fourierInv_fourier_eq, weightSchwartz_add, neg_add_cancel, weightSchwartz_zero]
    rw [ht] at hφ
    rw [Lp.toTemperedDistribution_apply]
    exact hφ
  apply (store s d E).injective
  rw [map_zero]
  exact (LinearMap.ker_eq_bot'.mp Lp.ker_toTemperedDistributionCLM_eq_bot) f.stored he

end Curvature.Sobolev.Hs
