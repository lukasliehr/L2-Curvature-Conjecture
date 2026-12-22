import Curvature.Dispersive.Rays.Extension

/-!
# Fixed rays are null generators

Lemma `st:dispersive:ray-lemma`. The optical map is constant along a ray, which gives the
conservation of the phase and of its angular differential. The ray is a smooth curve with velocity
`nL`, with the one-sided derivative at an included endpoint.
-/

open Set Module Manifold Filter
open scoped Manifold Topology ContDiff
noncomputable section

namespace Curvature.Dispersive.Rays

open Angular (Sphere Space planeAt)

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} {o : DivCurl.TimeOrientation I g} {u : M × Sphere → ℝ}
    {h : PhaseFamily (V := V) I g J t P j o u} {K : Set ℝ}

namespace Interval

variable (R : Interval h K) (a : K) (x : P (R.time a)) (θ : Sphere) (τ : K)

/-- The phase is constant along the ray. -/
theorem phase_γ : u (R.γ a x θ τ,θ) = u (j (R.time a) x,θ) :=
  congrArg (fun y : Target θ => y.fst) (R.Φ_ζ a x θ τ)

/-- The angular differential of the phase is constant along the ray. -/
theorem angular_γ : angularD (fun ν => u (R.γ a x θ τ,ν)) θ =
    angularD (fun ν => u (j (R.time a) x,ν)) θ :=
  (InnerProductSpace.toDual ℝ (planeAt θ)).symm.injective
    (congrArg (fun y : Target θ => y.snd) (R.Φ_ζ a x θ τ))

open Classical in
/-- The ambient curve as a function on the line. Its values at other times are not used. -/
def curve (r : ℝ) : M := if hr : r ∈ K then R.γ a x θ ⟨r,hr⟩ else j (R.time a) x

theorem curve_eq : R.curve a x θ τ.val = R.γ a x θ τ := dif_pos τ.property

variable [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)]

/-- The ray is smooth on the interval, the included endpoints too. -/
theorem curve_smooth : ContMDiffOn 𝓘(ℝ,ℝ) I ∞ (R.curve a x θ) K := fun r hr => by
  let b := R.γ a x θ ⟨r,hr⟩
  obtain ⟨c,U,hU,-,hτ,hc,-,hag⟩ := R.extension a x θ ⟨r,hr⟩ b (mem_extChartAt_source _)
  have h₁ : ContMDiffOn 𝓘(ℝ,ℝ) I ∞ ((extChartAt I b).symm ∘ c) (K ∩ U) :=
    (contMDiffOn_extChartAt_symm b).comp (hc.contMDiffOn.mono inter_subset_right) fun s hs => by
      have hs' := hag ⟨s,hs.1⟩ hs.2
      rw [mem_preimage,← hs'.2]
      exact (extChartAt I b).map_source hs'.1
  have h₂ : EqOn (R.curve a x θ) ((extChartAt I b).symm ∘ c) (K ∩ U) := fun s hs => by
    have hs' := hag ⟨s,hs.1⟩ hs.2
    rw [Function.comp_apply,← hs'.2,(extChartAt I b).left_inv hs'.1]
    exact R.curve_eq a x θ ⟨s,hs.1⟩
  exact ((h₁.congr h₂) r ⟨hr,hτ⟩).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin K (hU.mem_nhds hτ))

theorem γ_continuous : Continuous (R.γ a x θ) := by
  have h₁ := continuousOn_iff_continuous_restrict.mp (R.curve_smooth a x θ).continuousOn
  exact h₁.congr fun τ => R.curve_eq a x θ τ

/-- The velocity of the ray is `nL`. At an included endpoint it is the one-sided derivative. -/
theorem curve_velocity : HasMFDerivWithinAt 𝓘(ℝ,ℝ) I (R.curve a x θ) K τ.val
    (ContinuousLinearMap.toSpanSingleton ℝ (h.n (R.curve a x θ τ.val) •
      h.L (R.curve a x θ τ.val) θ)) := by
  refine ⟨(R.curve_smooth a x θ τ.val τ.property).continuousWithinAt,?_⟩
  simp only [writtenInExtChartAt,extChartAt_model_space_eq_id,PartialEquiv.refl_coe,
    PartialEquiv.refl_symm,preimage_id,modelWithCornersSelf_coe,range_id,inter_univ,id,
    Function.comp_id]
  rw [R.curve_eq a x θ τ]
  obtain ⟨c,U,hU,-,hτ,-,hd,hag⟩ := R.extension a x θ τ (R.γ a x θ τ) (mem_extChartAt_source _)
  have hid : chartD I (R.γ a x θ τ) (R.γ a x θ τ) = .id ℝ _ := mfderiv_extChartAt_self
  rw [hid] at hd
  have he : (extChartAt I (R.γ a x θ τ)) ∘ R.curve a x θ =ᶠ[𝓝[K] τ.val] c := by
    filter_upwards [inter_mem_nhdsWithin K (hU.mem_nhds hτ)] with s hs
    exact (congrArg _ (R.curve_eq a x θ ⟨s,hs.1⟩)).trans (hag ⟨s,hs.1⟩ hs.2).2
  exact hd.hasDerivWithinAt.hasFDerivWithinAt.congr_of_eventuallyEq he
    (he.eq_of_nhdsWithin τ.property)

end Interval

/-- Lemma `st:dispersive:ray-lemma`. For `t₀ < t₁` with (D5) on `[t₀,t₁]` the ray from `x ∈ Σ_{t₀}`
starts at `x`, has the clock as parameter and conserves the optical map, the phase and its angular
differential. In every chart it has a smooth extension to an open interval about each time, and its
velocity is `nL`, with the one-sided derivatives at `t₀` and `t₁`. -/
theorem null_generators [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)]
    (h : PhaseFamily (V := V) I g J t P j o u) {t₀ t₁ : ℝ} (hlt : t₀ < t₁) (h₀ : t₀ ∈ J.carrier)
    (h₁ : t₁ ∈ J.carrier) (hD : h.D5 (Icc t₀ t₁)) (x : P ⟨t₀,h₀⟩) (θ : Sphere) :
    let R : Interval h (Icc t₀ t₁) := ⟨ordConnected_Icc,J.connected.out h₀ h₁,hD⟩
    let a : Icc t₀ t₁ := ⟨t₀,left_mem_Icc.mpr hlt.le⟩
    let ζ := R.ζ a x θ
    let γ := R.γ a x θ
    ζ a = x ∧ ∀ τ : Icc t₀ t₁,
      t (γ τ) = τ.val ∧ h.Φ (R.time τ) θ (ζ τ) = h.Φ ⟨t₀,h₀⟩ θ x ∧
      u (γ τ,θ) = u (j ⟨t₀,h₀⟩ x,θ) ∧
      angularD (fun ν => u (γ τ,ν)) θ = angularD (fun ν => u (j ⟨t₀,h₀⟩ x,ν)) θ ∧
      (∀ b, γ τ ∈ (extChartAt I b).source → ∃ (c : ℝ → E) (U : Set ℝ),
        IsOpen U ∧ U.OrdConnected ∧ τ.val ∈ U ∧ ContDiffOn ℝ ∞ c U ∧
        HasDerivAt c (chartD I b (γ τ) (h.n (γ τ) • h.L (γ τ) θ)) τ.val ∧
        ∀ r : Icc t₀ t₁, r.val ∈ U → γ r ∈ (extChartAt I b).source ∧
          extChartAt I b (γ r) = c r.val) ∧
      R.curve a x θ τ.val = γ τ ∧
      mfderivWithin 𝓘(ℝ,ℝ) I (R.curve a x θ) (Icc t₀ t₁) τ.val (1:ℝ) = h.n (γ τ) • h.L (γ τ) θ := by
  intro R a ζ γ
  refine ⟨R.ζ_start a x θ,fun τ => ⟨R.clock_γ a x θ τ,R.Φ_ζ a x θ τ,R.phase_γ a x θ τ,
    R.angular_γ a x θ τ,R.extension a x θ τ,R.curve_eq a x θ τ,?_⟩⟩
  have hu : UniqueMDiffWithinAt 𝓘(ℝ,ℝ) (Icc t₀ t₁) τ.val :=
    ((uniqueDiffOn_Icc hlt) τ.val τ.property).uniqueMDiffWithinAt
  have key (q : M) (hq : q = γ τ) :
      ((ContinuousLinearMap.toSpanSingleton ℝ (h.n q • h.L q θ)) (1:ℝ) : E) =
        (h.n (γ τ) • h.L (γ τ) θ : TangentSpace I (γ τ)) := by
    subst hq
    exact one_smul ℝ (h.n (γ τ) • h.L (γ τ) θ : TangentSpace I (γ τ))
  exact (congrArg (fun A : ℝ →L[ℝ] E => A 1)
    ((R.curve_velocity a x θ τ).mfderivWithin hu)).trans (key _ (R.curve_eq a x θ τ))

end Curvature.Dispersive.Rays
