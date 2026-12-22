import Curvature.Sobolev.LocalTools

/-!
# Weak derivatives with a zeroth order term under local `L¹` limits

Part 7, `st:fm038-1:weak-closure`. The equation `v = D_w u + M u` in the weak sense says that
`v - M u` is the weak derivative of `u`. Every pairing with a test function converges, since
the test function, its derivative and the coefficient are bounded on the compact support.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Distributions
noncomputable section

namespace Curvature.Sobolev

variable {ι : Type*} {l : Filter ι} {d : ℕ} {Ω : Opens (Domain d)} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convergence in `L¹` on every compact subset. -/
def TendstoLocalL1 (Ω : Opens (Domain d)) (F : ι → Domain d → E) (l : Filter ι)
    (f : Domain d → E) : Prop :=
  ∀ K : Set (Domain d), K ⊆ Ω → IsCompact K →
    Tendsto (fun i => ∫⁻ x in K, ‖F i x - f x‖ₑ) l (𝓝 0)

theorem TendstoLocalL1.test_integral {F : ι → Domain d → E} {f : Domain d → E}
    (h : TendstoLocalL1 Ω F l f) (hF : ∀ i, LocallyIntegrableOn (F i) Ω volume)
    (hf : LocallyIntegrableOn f Ω volume) (φ : 𝓓(Ω, ℝ)) :
    Tendsto (fun i => ∫ x, φ x • F i x) l (𝓝 (∫ x, φ x • f x)) := by
  obtain ⟨C,hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  have hK : IsCompact (tsupport φ) := φ.hasCompactSupport
  refine tendsto_integral_of_L1 _ (integrable_test_smul hf φ).aestronglyMeasurable
    (.of_forall fun i => integrable_test_smul (hF i) φ) ?_
  have ht : Tendsto (fun i => ENNReal.ofReal C * ∫⁻ x in tsupport φ, ‖F i x - f x‖ₑ) l (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul
      (h _ φ.tsupport_subset hK) (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) fun i => ?_
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hK.measurableSet]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ tsupport φ
  · rw [indicator_of_mem hx, ← smul_sub, enorm_smul]
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC x)
  · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, zero_smul, zero_smul,
      sub_self, enorm_zero]

/-- Local `L¹` limits of weak derivatives of any order. -/
theorem HasWeakDeriv.closed_one [l.NeBot] {vs : List (Domain d)} {F G : ι → Domain d → E}
    {f g : Domain d → E} (h : ∀ i, HasWeakDeriv volume Ω vs (F i) (G i))
    (hf : LocallyIntegrableOn f Ω volume) (hg : LocallyIntegrableOn g Ω volume)
    (h₁ : TendstoLocalL1 Ω F l f) (h₂ : TendstoLocalL1 Ω G l g) :
    HasWeakDeriv volume Ω vs f g := by
  refine ⟨hf, hg, fun φ => ?_⟩
  have t₁ := h₂.test_integral (fun i => (h i).target) hg φ
  have t₂ := (h₁.test_integral (fun i => (h i).source) hf (testD vs φ)).const_smul
    ((-1 : ℝ) ^ vs.length)
  exact tendsto_nhds_unique t₁ (t₂.congr' (.of_forall fun i => ((h i).equation φ).symm))

/-- `v = D_w u + M u` in the weak sense. -/
def HasWeakCovariant (Ω : Opens (Domain d)) (w : Domain d) (M : Domain d → E →L[ℝ] E)
    (u v : Domain d → E) : Prop :=
  HasWeakDeriv volume Ω [w] u fun x => v x - M x (u x)

section Coefficient
variable {M : Domain d → E →L[ℝ] E} (hM : ContinuousOn M Ω)
include hM

theorem coefficient_integrable {f : Domain d → E} (hf : LocallyIntegrableOn f Ω volume) :
    LocallyIntegrableOn (fun x => M x (f x)) Ω volume := by
  refine (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).mpr fun K hK hc => ?_
  have hi := hf.integrableOn_compact_subset hK hc
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (hM.mono hK)
  refine (hi.norm.const_mul C).mono' ?_ ?_
  · exact (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).aestronglyMeasurable_comp₂
      ((hM.mono hK).aestronglyMeasurable hc.measurableSet) hi.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
    exact (M x).le_of_opNorm_le (hC x hx) _

theorem TendstoLocalL1.coefficient {F : ι → Domain d → E} {f : Domain d → E}
    (h : TendstoLocalL1 Ω F l f) :
    TendstoLocalL1 Ω (fun i x => M x (F i x)) l (fun x => M x (f x)) := by
  intro K hK hc
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (hM.mono hK)
  have ht : Tendsto (fun i => ENNReal.ofReal C * ∫⁻ x in K, ‖F i x - f x‖ₑ) l (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (h K hK hc) (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) fun i => ?_
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hc.measurableSet fun x hx => ?_
  rw [← map_sub]
  refine ((M x).le_opENorm _).trans ?_
  gcongr
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hC x hx)

/-- **Lemma `st:fm038-1:weak-closure`.** Continuity of the coefficient suffices. -/
theorem weak_closure [l.NeBot] {w : Domain d} {u v : ι → Domain d → E} {u₀ v₀ : Domain d → E}
    (_hu : ∀ i, LocallyIntegrableOn (u i) Ω volume) (hv : ∀ i, LocallyIntegrableOn (v i) Ω volume)
    (hu₀ : LocallyIntegrableOn u₀ Ω volume) (hv₀ : LocallyIntegrableOn v₀ Ω volume)
    (h : ∀ i, HasWeakCovariant Ω w M (u i) (v i))
    (h₁ : TendstoLocalL1 Ω u l u₀) (h₂ : TendstoLocalL1 Ω v l v₀) :
    HasWeakCovariant Ω w M u₀ v₀ := by
  refine HasWeakDeriv.closed_one h hu₀ (hv₀.sub (coefficient_integrable hM hu₀)) h₁ ?_
  have hm := h₁.coefficient hM
  intro K hK hc
  have ht := (h₂ K hK hc).add (hm K hK hc)
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) fun i => ?_
  dsimp only
  have ha : AEMeasurable (fun x => ‖v i x - v₀ x‖ₑ) (volume.restrict K) :=
    (((hv i).integrableOn_compact_subset hK hc).aestronglyMeasurable.sub
      (hv₀.integrableOn_compact_subset hK hc).aestronglyMeasurable).enorm
  rw [← lintegral_add_left' ha]
  refine lintegral_mono fun x => ?_
  calc ‖v i x - M x (u i x) - (v₀ x - M x (u₀ x))‖ₑ
      = ‖(v i x - v₀ x) - (M x (u i x) - M x (u₀ x))‖ₑ := by congr 1; abel
    _ ≤ _ := enorm_sub_le

end Coefficient

end Curvature.Sobolev
