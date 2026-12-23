import Curvature.Aggregation.SpectralSum.OutputRules

/-!
# Integration by parts on the slab

For Lemmas `st:fd147-1:tensor-annuli` and `st:fd147-1:localized-pairing`. A complex function and a
complex field on the slab are continuous with continuous spatial derivatives up to both caps, and
the function has compact spatial support. In the single global chart the divergence identity on
every slice and integration in time give `∫(f conj(div J) + ∑_i∂_if conj(J^i)) dV₀ = 0`.
-/

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open SpectralSum

namespace SpectralSum

variable {S R : ℝ} {f g : ℝ × Space → ℂ} {x : ℝ × Space}

/-! ### Functions with continuous spatial derivatives -/

theorem SpaceC1.congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ × Space → E}
    (hf : SpaceC1 S f) (h : ∀ x : ℝ × Space, x.1 ∈ Icc 0 S → g x = f x) : SpaceC1 S g where
  continuousOn := hf.continuousOn.congr fun x hx => h x hx.1
  differentiable x hx := (hf.differentiable x hx).congr_of_eventuallyEq
    (.of_forall fun y => h (x.1,y) hx)
  derivative := hf.derivative.congr fun x hx => spaceD_slice fun y => h (x.1,y) hx.1

theorem SpaceC1.of_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × Space → E}
    (hS : 0 < S) (hf : ContDiffOn ℝ ∞ f (closedSlab S)) : SpaceC1 S f where
  continuousOn := hf.continuousOn
  differentiable x hx := ((SmoothAmp.of_space hf).hasFDerivAt hx
    ⟨EuclideanSpace.single 0 1,by simp⟩).differentiableAt
  derivative := (((SmoothAmp.of_space hf).spaceD hS).at_angle
    ⟨EuclideanSpace.single 0 1,by simp⟩).continuousOn

/-- A real linear map can be applied to the values. -/
theorem SpaceC1.map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ × Space → E} (L : E →L[ℝ] F) (hf : SpaceC1 S f) :
    SpaceC1 S (fun x => L (f x)) ∧ ∀ x : ℝ × Space, x.1 ∈ Icc 0 S →
      spaceD (fun x => L (f x)) x = L.comp (spaceD f x) := by
  have h1 (x : ℝ × Space) (hx : x.1 ∈ Icc 0 S) :=
    L.hasFDerivAt.comp x.2 (hf.differentiable x hx).hasFDerivAt
  have h2 (x : ℝ × Space) (hx : x.1 ∈ Icc 0 S) :
      spaceD (fun x => L (f x)) x = L.comp (spaceD f x) := (h1 x hx).fderiv
  refine ⟨⟨L.continuous.comp_continuousOn hf.continuousOn,fun x hx => (h1 x hx).differentiableAt,
    ?_⟩,h2⟩
  exact ((ContinuousLinearMap.compL ℝ Space E F L).continuous.comp_continuousOn hf.derivative).congr
    fun x hx => h2 x hx.1

theorem SpaceC1.mul (hf : SpaceC1 S f) (hg : SpaceC1 S g) : SpaceC1 S fun x => f x * g x where
  continuousOn := hf.continuousOn.mul hg.continuousOn
  differentiable x hx := (hf.differentiable x hx).mul (hg.differentiable x hx)
  derivative := by
    have h1 : ContinuousOn (fun x => f x • spaceD g x + g x • spaceD f x) (closedSlab S) :=
      (hf.continuousOn.smul hg.derivative).add (hg.continuousOn.smul hf.derivative)
    refine h1.congr fun x hx => ?_
    exact ((hf.differentiable x hx.1).hasFDerivAt.mul (hg.differentiable x hx.1).hasFDerivAt).fderiv

/-- A function which vanishes for `|x| > R` on the slab has zero spatial derivative there. -/
theorem spaceD_off {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × Space → E}
    (h0 : ∀ x : ℝ × Space, x.1 ∈ Icc 0 S → R < ‖x.2‖ → f x = 0) (hx : x.1 ∈ Icc 0 S)
    (hR : R < ‖x.2‖) : spaceD f x = 0 := by
  have h1 : (fun y => f (x.1,y)) =ᶠ[𝓝 x.2] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hR] with y hy
    exact h0 (x.1,y) hx hy
  rw [spaceD,h1.fderiv_eq,fderiv_fun_const]
  rfl

/-- A continuous function with compact spatial support is integrable on the slab. -/
theorem slab_integrable {E : Type*} [NormedAddCommGroup E] {f : ℝ × Space → E}
    (hf : ContinuousOn f (closedSlab S))
    (h0 : ∀ x : ℝ × Space, x.1 ∈ Icc 0 S → R < ‖x.2‖ → f x = 0) :
    IntegrableOn f (closedSlab S) volume := by
  have hK : IsCompact (Icc 0 S ×ˢ closedBall (0:Space) R) :=
    isCompact_Icc.prod (isCompact_closedBall 0 R)
  have h1 : IntegrableOn f (Icc 0 S ×ˢ closedBall (0:Space) R) volume :=
    (hf.mono (prod_mono_right (subset_univ _))).integrableOn_compact hK
  refine h1.of_forall_sdiff_eq_zero (measurableSet_Icc.prod MeasurableSet.univ) fun x hx => ?_
  refine h0 x hx.1.1 (not_le.mp fun h => hx.2 ⟨hx.1.1,?_⟩)
  rwa [mem_closedBall_zero_iff]

/-- The integral of a derivative of a function with compact support vanishes. -/
theorem integral_slope {u : Space → ℂ} (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u)
    (v : Space) : ∫ y, fderiv ℝ u y v = 0 := by
  have h1 : Continuous fun y => fderiv ℝ u y v :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h2 : HasCompactSupport fun y => fderiv ℝ u y v :=
    (hs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Space →L[ℝ] ℂ => L v) rfl
  have h3 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℂ) (μ := volume)
    (f := fun _ : Space => (1:ℂ)) (g := u) (v := v)
    (by simp) (by simpa using h1.integrable_of_hasCompactSupport h2)
    (by simpa using hu.continuous.integrable_of_hasCompactSupport hs)
    (fun x _ => differentiableAt_const _) (fun x _ => hu.differentiable one_ne_zero x)
  simpa using h3

/-- The integral over the slab of a sum of spatial derivatives of functions with compact support. -/
theorem slab_divergence {F : Fin 3 → ℝ × Space → ℂ} (hF : ∀ i, SpaceC1 S (F i))
    (h0 : ∀ i, ∀ x : ℝ × Space, x.1 ∈ Icc 0 S → R < ‖x.2‖ → F i x = 0) :
    ∫ x in closedSlab S, ∑ i, spaceD (F i) x (unitVec i) = 0 := by
  have h1 : IntegrableOn (fun x => ∑ i, spaceD (F i) x (unitVec i)) (closedSlab S) volume := by
    refine slab_integrable (R := R) (continuousOn_finsetSum _ fun i _ =>
      (hF i).derivative.clm_apply continuousOn_const) fun x hx hR => ?_
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [spaceD_off (h0 i) hx hR]
    rfl
  rw [closedSlab,Measure.volume_eq_prod] at h1 ⊢
  rw [setIntegral_prod _ h1]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  rw [setIntegral_univ]
  have h2 (i : Fin 3) : HasCompactSupport fun y => F i (t,y) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Space) R)
      fun y hy => by
        rw [mem_closedBall_zero_iff]
        exact not_lt.mp fun h => hy (h0 i (t,y) ht h)
  have h3 (i : Fin 3) : ContDiff ℝ 1 fun y => F i (t,y) := (hF i).slice ht
  have h4 (i : Fin 3) : Integrable fun y => spaceD (F i) (t,y) (unitVec i) := by
    have h5 : Continuous fun y => fderiv ℝ (fun y => F i (t,y)) y (unitVec i) :=
      ((h3 i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact h5.integrable_of_hasCompactSupport (((h2 i).fderiv (𝕜 := ℝ)).comp_left
      (g := fun L : Space →L[ℝ] ℂ => L (unitVec i)) rfl)
  rw [integral_finsetSum _ fun i _ => h4 i]
  exact Finset.sum_eq_zero fun i _ => integral_slope (h3 i) (h2 i) _

end SpectralSum

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A}

namespace SignedPrefix

variable {C : PrefixChoices p} {S η R : ℝ} (X : SignedPrefix C S η)

/-- The integral against `dV₀ = ρ dt dx`. -/
theorem integral_flat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ × Space → E) :
    ∫ x, f x ∂X.dV₀ = ∫ x in closedSlab S, X.rho x • f x := by
  have hm : AEMeasurable (fun x => ENNReal.ofReal (X.rho x)) (volume.restrict (closedSlab S)) :=
    (X.rho_smooth.continuousOn.aemeasurable (slab_measurable S)).ennreal_ofReal
  rw [X.flat_density,integral_withDensity_eq_integral_toReal_smul₀ hm
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun (slab_measurable S) fun x hx => ?_
  rw [ENNReal.toReal_ofReal (X.rho_pos hx.1).le]

/-- The density as a complex function with continuous spatial derivatives. -/
theorem rho_space : SpaceC1 S fun x => (X.rho x : ℂ) :=
  (SpaceC1.map Complex.ofRealCLM (.of_smooth X.datum.pos X.rho_smooth)).1

/-- `∫(f conj(div J) + ∑_i∂_if conj(J^i)) dV₀ = 0` when `f` has compact spatial support. -/
theorem slab_parts {f : ℝ × Space → ℂ} {J : ℝ × Space → CSpace} (hf : SpaceC1 S f)
    (hJ : ∀ i, SpaceC1 S fun x => J x i)
    (h0 : ∀ x : ℝ × Space, x.1 ∈ Icc 0 S → R < ‖x.2‖ → f x = 0) :
    ∫ x, (f x * conj (complexDiv X.datum.slab J x) +
      ∑ i, spaceD f x (unitVec i) * conj (J x i)) ∂X.dV₀ = 0 := by
  have hc (i : Fin 3) := SpaceC1.map (Complex.conjCLE : ℂ →L[ℝ] ℂ) (X.rho_space.mul (hJ i))
  have hF (i : Fin 3) := hf.mul (hc i).1
  refine Eq.trans ?_ (slab_divergence (R := R) hF fun i x hx hR => by rw [h0 x hx hR,zero_mul])
  rw [X.integral_flat]
  refine setIntegral_congr_fun (slab_measurable S) fun x hx => ?_
  have h1 (i : Fin 3) : spaceD (fun x => f x * (Complex.conjCLE : ℂ →L[ℝ] ℂ)
      ((X.rho x : ℂ) * J x i)) x (unitVec i) =
        f x * conj (spaceD (fun x => (X.rho x : ℂ) * J x i) x (unitVec i)) +
          (X.rho x : ℂ) * (spaceD f x (unitVec i) * conj (J x i)) := by
    rw [spaceD_mul (hf.differentiable x hx.1) ((hc i).1.differentiable x hx.1),(hc i).2 x hx.1]
    change f x * conj (spaceD (fun x => (X.rho x : ℂ) * J x i) x (unitVec i)) +
      conj ((X.rho x : ℂ) * J x i) * spaceD f x (unitVec i) = _
    rw [map_mul,Complex.conj_ofReal]
    ring
  have h2 := X.complexDiv_density hx.1 (J := J) fun i => ((hJ i).slice hx.1).contDiffAt
  have hρ : (X.rho x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (X.rho_pos hx.1).ne'
  have h3 : ∑ i, spaceD (fun x => (X.rho x : ℂ) * J x i) x (unitVec i) =
      (X.rho x : ℂ) * complexDiv X.datum.slab J x := by rw [h2,mul_inv_cancel_left₀ hρ]
  change X.rho x • (f x * conj (complexDiv X.datum.slab J x) +
    ∑ i, spaceD f x (unitVec i) * conj (J x i)) = ∑ i, _
  simp only [h1]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← map_sum,h3,← Finset.mul_sum,map_mul,
    Complex.conj_ofReal,Complex.real_smul]
  ring

end SignedPrefix

end Curvature.Aggregation
