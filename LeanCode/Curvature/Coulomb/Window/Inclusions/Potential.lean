import Curvature.Coulomb.Window.Inclusions.GradientPaths
import Curvature.Coulomb.Window.Inclusions.Representatives
import Curvature.Coulomb.Window.Inclusions.WeakPoisson

/-!
# Normalized potential on a framed window

Theorem `st:elliptic:potential-window:normalized`. With `ρ = √(det g)` and `q = ρ g⁻¹` the weak
Poisson equation for the frame curl of the coefficients is `S_q B = L_{P,z}`, where `S_q` is the
coercive operator on the energy space and `ρ f = div P - z`. The operators and functionals are paths
of the class of the data, so the solutions are one too. Elliptic regularity gives the paths of `DB`
in all `H^m`, and the representatives follow.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix Matrix.Norms.Frobenius RealInnerProductSpace
open scoped Curvature.Elliptic.WindowEnergy
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Window

open Connection
open Connection.Buffer (H)
open Elliptic (Test)
open Elliptic.DifferenceQuotient (matrixAction)
open Elliptic.WindowEnergy (Energy Dual Coeff data functional operator test test_gradient
  window_energy)
open Sobolev (MultiIndex axis classicalGradient)
open Sobolev.Multipliers (W)
open Weighted (X)

local notation "act" => Elliptic.QuotientEnergy.act

variable {s₀ s₁ a b : ℝ} {g : ℝ → X → Mat₃} {E : Fin 3 → ℝ → X → X} {c : Fin 3 → ℝ → X → ℝ}

/-- The source `f_i = ∑ ε_{ijl} e_j(a_l)` with the derivatives `e_j = E_j^p ∂_p`. -/
def frameCurl (E : Fin 3 → ℝ → X → X) (c : Fin 3 → ℝ → X → ℝ) (i : Fin 3) (t : ℝ) (x : X) : ℝ :=
  ∑ j, ∑ l, alternating i j l * fderiv ℝ (c l t) x (E j t x)

theorem inner_gradient (f : X → ℝ) (x v : X) : ⟪v, classicalGradient f x⟫ = fderiv ℝ f x v := by
  conv_rhs => rw [← Sobolev.sum_coord_axis v, map_sum]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply, conj_trivial, map_smul, smul_eq_mul, mul_comm]
  rfl

theorem curlSource_eq (ρ : ℝ → X → ℝ) (i : Fin 3) (t : ℝ) (x : X) :
    curlSource ρ E c i t x = ρ t x * frameCurl E c i t x := by
  rw [curlSource, frameCurl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_gradient]
  ring

namespace MetricPath

/-- The weak equation in terms of the coefficient `q` and of volume. -/
theorem weak_iff (h : MetricPath s₀ s₁ a b g) {t : ℝ} (ht : t ∈ Icc s₀ s₁) (f : X → ℝ)
    (B : Energy) : WeakPoisson (g t) f B ↔ ∀ φ : Test ⊤,
      (∫ x, ⟪act (fun y => fluxMap (g t y)) B.gradient x, classicalGradient φ x⟫) =
        ∫ x, densityMap (g t x) * f x * φ x := by
  have hd := (positive_density (μ := (volume : Measure X))
    (h.density_smooth ht).continuous.measurable fun x => Real.sqrt_pos.mpr (h.det_pos ht x)).2.2.1
  refine forall_congr' fun φ => ?_
  rw [metricMeasure, (hd _).2, (hd _).2]
  simp only [density_pairing (h.symm t ht _), mul_assoc]

/-- Both integrands of the weak equation are integrable. -/
theorem weak_integrable (h : MetricPath s₀ s₁ a b g) (hs : s₀ ≤ s₁) {t : ℝ} (ht : t ∈ Icc s₀ s₁)
    {f : X → ℝ} (hf : Continuous f) (B : Energy) (φ : Test ⊤) :
    Integrable (gradientPairing (g t) B φ) (metricMeasure (g t)) ∧
      Integrable (fun x => f x * φ x) (metricMeasure (g t)) := by
  have hc := (h.density_smooth ht).continuous
  have hd := (positive_density (μ := (volume : Measure X)) hc.measurable
    fun x => Real.sqrt_pos.mpr (h.det_pos ht x)).2.2.1
  constructor
  · refine (hd _).1.mpr (((h.flux_bounds hs ht).integrable B (test φ)).congr ?_)
    filter_upwards [test_gradient φ] with x hx
    rw [density_pairing (h.symm t ht x), hx]
  · refine (hd _).1.mpr ?_
    exact (hc.mul (hf.mul φ.continuous)).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.mul_left.mul_left)

/-- The solutions of the weak equation for all times form an energy path. -/
theorem potential_path (h : MetricPath s₀ s₁ a b g) (hs : s₀ ≤ s₁)
    (hS : FramedSource s₀ s₁ (fun t x => densityMap (g t x)) E c) (i : Fin 3) :
    ∃ B : ℝ → Energy, EnergyPath s₀ s₁ B ∧ ∀ t ∈ Icc s₀ s₁, ∀ w : Energy,
      WeakPoisson (g t) (frameCurl E c i t) w ↔ w = B t := by
  obtain ⟨hid, hr, hP, hz, -⟩ := window_source hS i
  have mP (t : ℝ) (ht : t ∈ Icc s₀ s₁) := hP.memLp ht
  have mz (t : ℝ) (ht : t ∈ Icc s₀ s₁) := hz.memLp ht
  have mr (t : ℝ) (ht : t ∈ Icc s₀ s₁) := (hr 0).lebesgue.memLp ht
  obtain ⟨P, pP, eP⟩ := hP
  obtain ⟨z, pz, ez⟩ := hz
  have hq := fun m => (h.flux_path hs m).toMultiplier
  obtain ⟨Q, pQ, eQ⟩ := hq 0
  let C : ℝ → Coeff := fun t => (matrixAction 3).compLpL ⊤ volume (W.value 0 (Q t))
  have pC : Buffer.Path s₀ s₁ ⊤ C :=
    path_linear pQ (((matrixAction 3).compLpL ⊤ volume).comp (W.value 0))
  have eC (t : ℝ) (ht : t ∈ Icc s₀ s₁) :
      ⇑(C t) =ᵐ[volume] fun x => euclideanOperator (fluxMap (g t x)) := by
    filter_upwards [(matrixAction 3).coeFn_compLp (W.value 0 (Q t)), eQ t ht] with x h₁ h₂
    rw [← h₂]
    exact h₁
  let S : (Elliptic.L2Field X × Elliptic.WindowEnergy.Lower) →L[ℝ] Elliptic.WindowEnergy.Source :=
    (WithLp.prodContinuousLinearEquiv 1 ℝ _ _).symm.toContinuousLinearMap
  let L : ℝ → Dual := fun t => functional (S (P t, z t))
  have pL : Buffer.Path s₀ s₁ ⊤ L := path_linear (path_linear (path_prod pP pz) S) functional
  have hsol (t : ℝ) (ht : t ∈ Icc s₀ s₁) : ∃ u : Energy, operator (C t) u = L t ∧ ∀ w : Energy,
      WeakPoisson (g t) (frameCurl E c i t) w ↔ w = u := by
    have hb := h.flux_bounds hs ht
    have he (φ : Test ⊤) : (∫ x, curlSource (fun t x => densityMap (g t x)) E c i t x * φ x) =
        -(∫ x, ⟪curlFlux (fun t x => densityMap (g t x)) E c i t x, classicalGradient φ x⟫) -
          ∫ x, curlLower (fun t x => densityMap (g t x)) E c i t x * φ x := by
      have hs' : ContDiff ℝ ∞ (curlFlux (fun t x => densityMap (g t x)) E c i t) :=
        ContDiff.sum fun j _ => ContDiff.sum fun l _ => ((hS.smooth_entry l t ht).smul
          ((hS.smooth_density t ht).smul (hS.smooth_frame j t ht))).const_smul _
      have i₂ : Integrable fun x => curlLower (fun t x => densityMap (g t x)) E c i t x * φ x := by
        have := (mz t ht).integrable_mul (p := 6 / 5) (q := 6)
          (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport)
        exact this
      have i₁ : Integrable fun x => curlSource (fun t x => densityMap (g t x)) E c i t x * φ x :=
        (mr t ht).integrable_mul (p := 2) (q := 2)
          (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport)
      rw [← divergence_test hs' φ, eq_sub_iff_add_eq, ← integral_add i₁ i₂]
      refine integral_congr_ae (.of_forall fun x => ?_)
      change curlSource _ E c i t x * φ x + curlLower _ E c i t x * φ x = _
      rw [hid t ht x]
      ring
    obtain ⟨T, hT, -, -, hu⟩ := window_energy hb (mP t ht) (mz t ht) (mr t ht) he
    refine ⟨T.symm (functional (data (mP t ht) (mz t ht))), ?_, fun w => ?_⟩
    · have h₁ : hb.coefficient = C t := Lp.ext (hb.coefficient_ae.trans (eC t ht).symm)
      have h₂ : data (mP t ht) (mz t ht) = S (P t, z t) := by
        refine congrArg₂ (fun u v => S (u, v)) (Lp.ext ?_) (Lp.ext ?_)
        · exact (mP t ht).coeFn_toLp.trans (eP t ht).symm
        · exact (mz t ht).coeFn_toLp.trans (ez t ht).symm
      rw [← h₁, ← hT, h₂]
      exact T.apply_symm_apply _
    · rw [h.weak_iff ht, ← hu w]
      refine forall_congr' fun φ => ?_
      simp only [curlSource_eq]
  choose! B hB₁ hB₂ using hsol
  have pB : Buffer.Path s₀ s₁ ⊤ B := energy_path (fun t ht => h.flux_bounds hs ht) pC eC pL hB₁
  refine ⟨B, ⟨pB, fun m => ?_⟩, hB₂⟩
  obtain ⟨R, pR, eR⟩ := hr m
  have hG : GradientData s₀ s₁ (a ^ (3/2:ℝ) / b) (b ^ (3/2:ℝ) / a) m ⊤
      (fun t x => fluxMap (g t x)) B R fun _ => 0 := by
    refine ⟨hq (m + 1), fun t ht => h.flux_smooth ht, fun t ht => h.flux_symm ht,
      div_pos (Real.rpow_pos_of_pos h.lower _) (h.lower.trans_le h.order),
      div_le_div₀ (Real.rpow_nonneg (h.lower.le.trans h.order) _)
        (Real.rpow_le_rpow h.lower.le h.order (by norm_num)) h.lower h.order,
      fun t ht => h.flux_form hs ht, pB, pR, path_const _ _ _, fun t ht φ => ?_⟩
    rw [(h.weak_iff ht _ _).mp ((hB₂ t ht (B t)).mpr rfl) φ]
    have h₀ : (∫ x, ⟪(H.value (m + 1) (0 : H (m + 1) X)) x, classicalGradient φ x⟫) = 0 := by
      rw [map_zero]
      refine (integral_congr_ae ?_).trans (integral_zero' _ _)
      filter_upwards [Lp.coeFn_zero X 2 (volume : Measure X)] with x hx
      rw [hx]
      exact inner_zero_left _
    rw [h₀, sub_zero]
    refine integral_congr_ae ?_
    filter_upwards [eR t ht] with x hx
    rw [hx, curlSource_eq]
  obtain ⟨G, pG, eG⟩ := gradient_continuity hG
  exact SobolevPath.mono (Nat.le_succ m) ⟨G, pG, fun t ht => .of_eq (by rw [eG t ht])⟩

end MetricPath

/-! ### The theorem -/

/-- The fields of the theorem. The metric has bounds `a ≤ g ≤ b`, the vector fields are orthonormal,
all fields are smooth in space, and `g`, `E_j` and `Dg`, `DE_j`, `A_l` are in all the spaces
`C_b^m` and `H^m`. For positive length these are smooth paths, and on a singleton interval they are
the memberships at the single time. -/
structure FramedFields (s₀ s₁ a b : ℝ) (g : ℝ → X → Mat₃) (E : Fin 3 → ℝ → X → X)
    (A : Fin 3 → ℝ → X → Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  metric : MetricPath s₀ s₁ a b g
  smooth_frame : ∀ j, ∀ t ∈ Icc s₀ s₁, ContDiff ℝ ∞ (E j t)
  orthonormal : ∀ t ∈ Icc s₀ s₁, ∀ x j l,
    (E j t x).ofLp ⬝ᵥ g t x *ᵥ (E l t x).ofLp = if j = l then 1 else 0
  smooth_entry : ∀ l α β, ∀ t ∈ Icc s₀ s₁, ContDiff ℝ ∞ fun x => A l t x α β
  frame : ∀ j m, BoundedPath s₀ s₁ ⊤ m (E j)
  frame_gradient : ∀ j m, SobolevPath s₀ s₁ ⊤ m fun t => classicalGradient (E j t)
  entry : ∀ l α β m, SobolevPath s₀ s₁ ⊤ m fun t x => A l t x α β

variable {A : Fin 3 → ℝ → X → Matrix (Fin 4) (Fin 4) ℝ}

theorem FramedFields.source (h : FramedFields s₀ s₁ a b g E A) (hs : s₀ ≤ s₁) (α β : Fin 4) :
    FramedSource s₀ s₁ (fun t x => densityMap (g t x)) E fun l t x => A l t x α β where
  smooth_density _ ht := h.metric.density_smooth ht
  smooth_frame := h.smooth_frame
  smooth_entry l := h.smooth_entry l α β
  density m := (h.metric.density_path hs m).toMultiplier
  frame j m := (h.frame j m).toMultiplier
  entry l m := h.entry l α β m
  density_gradient := h.metric.gradient_cube hs
  frame_gradient j := (h.frame_gradient j 2).power 3 (by norm_num)

/-- **Theorem `st:elliptic:potential-window:normalized`.** For every entry the weak Poisson equation
with the source `f_i^{αβ} = ∑ ε_{ijl} e_j((A_l)_{αβ})` has exactly one solution `B(t)` in the energy
space at each time. Each class has a unique smooth representative, and `DB(t) ∈ H^m` for all m. For
positive length `B` is a smooth path in the energy space, `DB` is one in every `H^m`, the
representatives are smooth up to the endpoints, and their time derivatives represent the
derivatives in the energy space. -/
theorem normalized_potential (h : FramedFields s₀ s₁ a b g E A) (hs : s₀ ≤ s₁) (i : Fin 3)
    (α β : Fin 4) :
    let f := frameCurl E (fun l t x => A l t x α β) i
    ∃ B : ℝ → Energy,
      (∀ t ∈ Icc s₀ s₁, WeakPoisson (g t) (f t) (B t) ∧
        (∀ w, WeakPoisson (g t) (f t) w → w = B t) ∧
        ∀ (w : Energy) (v : Test ⊤),
          Integrable (gradientPairing (g t) w v) (metricMeasure (g t)) ∧
          Integrable (fun x => f t x * v x) (metricMeasure (g t))) ∧
      (∀ t ∈ Icc s₀ s₁, (∃! u : X → ℝ, ContDiff ℝ ∞ u ∧ u =ᵐ[volume] (B t).value) ∧
        ∀ m, ∃ G : H m X, H.value m G = (B t).gradient) ∧
      EnergyPath s₀ s₁ B ∧
      (s₀ < s₁ → ContDiffOn ℝ ∞ B (Icc s₀ s₁) ∧
        (∀ m, ∃ G : ℝ → H m X, ContDiffOn ℝ ∞ G (Icc s₀ s₁) ∧
          ∀ t ∈ Icc s₀ s₁, H.value m (G t) = (B t).gradient) ∧
        ∀ u : ℝ → X → ℝ, Represents s₀ s₁ B u →
          ContDiffOn ℝ ∞ (fun z : ℝ × X => u z.1 z.2) (Icc s₀ s₁ ×ˢ univ) ∧
          (∀ (k : ℕ) (γ : MultiIndex 3),
            ContinuousOn (mixed s₀ s₁ (fun z => u z.1 z.2) k γ) (Icc s₀ s₁ ×ˢ univ) ∧
            ∀ t ∈ Icc s₀ s₁, ∀ x : X, HasDerivWithinAt
              (fun s => mixed s₀ s₁ (fun z => u z.1 z.2) k γ (s, x))
              (mixed s₀ s₁ (fun z => u z.1 z.2) (k + 1) γ (t, x)) (Icc s₀ s₁) t) ∧
          ∀ k : ℕ, Represents s₀ s₁ (iteratedDerivWithin k B (Icc s₀ s₁))
            fun t x => iteratedDerivWithin k (fun s => u s x) (Icc s₀ s₁) t) := by
  intro f
  obtain ⟨B, hB, hw⟩ := h.metric.potential_path hs (h.source hs α β) i
  have hr := window_representatives hB
  have hf (t : ℝ) (ht : t ∈ Icc s₀ s₁) : Continuous (f t) :=
    continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun l _ => continuous_const.mul
      (((h.smooth_entry l α β t ht).continuous_fderiv (by simp)).clm_apply
        (h.smooth_frame j t ht).continuous)
  refine ⟨B, fun t ht => ⟨(hw t ht _).mpr rfl, fun w => (hw t ht w).mp, fun w v =>
    h.metric.weak_integrable hs ht (hf t ht) w v⟩, fun t ht => ⟨hr.1 t ht, fun m => ?_⟩, hB,
      fun hlt => ⟨?_, fun m => ?_, fun u hu => hr.2 u hu hlt⟩⟩
  · obtain ⟨G, -, he⟩ := hB.gradient m
    exact ⟨G t, Lp.ext (he t ht)⟩
  · have := hB.energy
    rwa [Buffer.Path, if_neg hlt.ne] at this
  · obtain ⟨G, hG, he⟩ := hB.gradient m
    rw [Buffer.Path, if_neg hlt.ne] at hG
    exact ⟨G, hG, fun t ht => Lp.ext (he t ht)⟩

end Curvature.Coulomb.Window
