import Curvature.ProductSlab.Impulse.BirthFamily
import Curvature.ProductSlab.Impulse.CutWindow
import Curvature.ProductSlab.Impulse.WindowStrip

/-!
# Spectral impulses on a time interval

For `st:fd161-2:spectral-impulses`. For a source F on `I = [a,b] ⊆ [0,S]` with the coefficients
`h_s(F) = A(s)⁻¹(0,-n(s)F(s))` the path `Z_IF(t) = ∫_Iχ_s(t)A(t)h_s(F)ds` and the residual
`K_IF = ∫_Iχ_s(Rh_s(F))|_Ids` are bounded linear maps of the source class. The position of `Z_IF`
solves `□J = F + K_IF` on the interior of I with zero initial data. This is the lemma on impulse
tests for the extension of F by zero, restricted to I.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal LineDeriv Topology Matrix.Norms.L2Operator

noncomputable section

namespace Curvature.ProductSlab

variable {a b Λ : ℝ} {N : Wave.Normal.NormalMetric a b Λ} {φ φ' W W' F F' : ℝ → Angular.Space → ℂ}

/-- The wave equation depends only on the classes at almost every time. -/
theorem WaveEquation.congr_source (H : WaveEquation N φ W F) (hφ : SourceCurve a b φ)
    (hW : SourceCurve a b fun t x => N.n (t,x) • W t x) (hF : SourceCurve a b F)
    (e₁ : ∀ᵐ t ∂stripTime a b, φ t =ᵐ[volume] φ' t)
    (e₂ : ∀ᵐ t ∂stripTime a b, W t =ᵐ[volume] W' t)
    (e₃ : ∀ᵐ t ∂stripTime a b, F t =ᵐ[volume] F' t) : WaveEquation N φ' W' F' := by
  have e₄ : ∀ᵐ t ∂stripTime a b, (fun x => N.n (t,x) • W t x) =ᵐ[volume]
      fun x => N.n (t,x) • W' t x := by
    filter_upwards [e₂] with t ht
    filter_upwards [ht] with x hx
    rw [hx]
  constructor
  · rw [← Impulse.strip_congr_source hφ e₁,H.time]
    exact Impulse.strip_congr_source hW e₄
  · rw [← Impulse.strip_congr_source hφ e₁,H.box]
    exact Impulse.strip_congr_source hF e₃

namespace Impulse

open Angular (Space)
open Restart.Completed (HomOne Graph)
open Wave.Normal

section Sources

variable {a b : ℝ}

theorem source_integrable (F : HomForcing a b) : Integrable F (stripTime a b) :=
  (Lp.memLp F).integrable one_le_two

theorem source_time (F : HomForcing a b) (hab : a ≤ b) :
    ∫ t, ‖F t‖ ∂stripTime a b ≤ √(b - a) * ‖F‖ := by
  rw [integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable F)]
  have h : ‖F‖ₑ * volume (Icc a b) ^ (1/2:ℝ) = ENNReal.ofReal (√(b - a) * ‖F‖) := by
    rw [Real.volume_Icc,← ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr hab)
      (by norm_num),← Real.sqrt_eq_rpow,← ENNReal.ofReal_mul (norm_nonneg _),mul_comm]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (square_time.trans_eq h)

end Sources

section Transfer

variable {S Λ : ℝ} {η : Ioc (0:ℝ) 1} (W : Window S)

theorem window_position (z : C(Icc 0 S, Graph η)) (hS : 0 ≤ S) {t : ℝ} (ht : t ∈ Icc W.a W.b) :
    graphPosition W.lt.le (z.comp (windowIn W)) t = graphPosition hS z t :=
  congrArg (fun y : Graph η => (y.position.value : Space → ℂ)) (window_value z hS ht)

theorem window_velocity (z : C(Icc 0 S, Graph η)) (hS : 0 ≤ S) {t : ℝ} (ht : t ∈ Icc W.a W.b) :
    graphVelocity W.lt.le (z.comp (windowIn W)) t = graphVelocity hS z t :=
  congrArg (fun y : Graph η => (y.velocity.value : Space → ℂ)) (window_value z hS ht)

/-- The restriction of a graph path with its source to the window. -/
theorem window_transfer {N : NormalMetric 0 S Λ} {z : C(Icc 0 S, Graph η)} {H : HomForcing 0 S}
    (h : WaveEquation N (graphPosition N.lt.le z) (graphVelocity N.lt.le z) fun t => (H t).value) :
    WaveEquation (N.restrict W.lt W.sub) (graphPosition W.lt.le (z.comp (windowIn W)))
      (graphVelocity W.lt.le (z.comp (windowIn W))) fun t => (shrink W.sub H t).value := by
  have c₁ := (position_curve N.lt.le z).source
  have c₂ := (lapse_curve N N.lt.le z).source
  have c₃ := hom_source H
  refine (h.window W.lt W.sub c₁ c₂ c₃).congr_source (c₁.window W.sub) (c₂.window W.sub)
    (c₃.window W.sub) ?_ ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact EventuallyEq.of_eq (window_position W z N.lt.le ht).symm
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact EventuallyEq.of_eq (window_velocity W z N.lt.le ht).symm
  · filter_upwards [shrink_ae W.sub H] with t ht
    rw [ht]

end Transfer

namespace Data

variable {S Λ : ℝ} {G : Slab S Λ} {η : Ioc (0:ℝ) 1} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] [SeparableSpace X] (D : Data G η X)

section Births

variable {a b : ℝ} (F F' : HomForcing a b)

theorem birth_source : Integrable (D.birth F) (stripTime a b) :=
  D.birth_integrable (source_integrable F)

theorem birth_add : ∀ᵐ s ∂stripTime a b, D.birth (F + F' : HomForcing a b) s =
    D.birth F s + D.birth F' s := by
  filter_upwards [Lp.coeFn_add F F'] with s hs
  rw [birth,birth,birth,hs,Pi.add_apply,map_add]

theorem birth_smul (c : ℂ) : ∀ᵐ s ∂stripTime a b, D.birth (c • F : HomForcing a b) s =
    c • D.birth F s := by
  filter_upwards [Lp.coeFn_smul c F] with s hs
  rw [birth,birth,hs,Pi.smul_apply,map_smul]

theorem bound_nonneg : 0 ≤ D.coefficientBound :=
  (norm_nonneg (D.coefficient ⟨0,le_rfl,G.lt.le⟩)).trans (D.coefficient_norm _)

theorem birth_mass (hab : a ≤ b) : ∫ s, ‖D.birth F s‖ ∂stripTime a b ≤
    D.coefficientBound * √(b - a) * ‖F‖ := by
  refine (integral_mono (D.birth_source F).norm
    ((source_integrable F).norm.const_mul _) D.birth_norm).trans ?_
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (source_time F hab) D.bound_nonneg

end Births

variable (W : Window S)

/-- The map `Z_I` from the sources on I to the graph paths on I. -/
def impulsePath : HomForcing W.a W.b →L[ℂ] C(Icc W.a W.b, Graph η) :=
  LinearMap.mkContinuous
    { toFun := fun F => cutWindow W D.A (D.birth F)
      map_add' := fun F F' => cutWindow_add D.orbits (D.birth_source F) (D.birth_source F')
        (D.birth_add F F')
      map_smul' := fun c F => cutWindow_smul D.orbits (D.birth_source F) c (D.birth_smul F c) }
    (D.M * D.M_A * (D.coefficientBound * √(W.b - W.a))) fun F => by
      rw [mul_assoc]
      exact (cutWindow_norm D.orbits (D.birth_source F) G.lt).trans
        (mul_le_mul_of_nonneg_left (D.birth_mass F W.lt.le) (D.orbits.nonneg G.lt))

/-- The residual `Rh` on the window. -/
def windowR : X →L[ℂ] HomForcing W.a W.b := (shrink W.sub).comp D.R

/-- The map `K_I` on the sources on I. -/
def impulseSource : HomForcing W.a W.b →L[ℂ] HomForcing W.a W.b :=
  LinearMap.mkContinuous
    { toFun := fun F => ∫ s, masked ℂ id s (D.windowR W (D.birth F s)) ∂stripTime W.a W.b
      map_add' := fun F F' => cuts_add (D.windowR W) (D.birth_source F) (D.birth_source F')
        (D.birth_add F F')
      map_smul' := fun c F => cuts_smul (D.windowR W) c (D.birth_smul F c) }
    (‖D.windowR W‖ * (D.coefficientBound * √(W.b - W.a))) fun F => by
      rw [mul_assoc]
      exact (cuts_norm (D.windowR W) (D.birth_source F)).trans
        (mul_le_mul_of_nonneg_left (D.birth_mass F W.lt.le) (norm_nonneg (D.windowR W)))

variable (F : HomForcing W.a W.b)

theorem impulsePath_eq : D.impulsePath W F = cutWindow W D.A (D.birth F) := rfl

/-- The formula for `Z_IF(t)` on the window. -/
theorem impulsePath_apply (t : Icc W.a W.b) : D.impulsePath W F t =
    ∫ s, mask ℂ s t • D.A (windowIn W t) (D.birth F s) ∂stripTime W.a W.b :=
  cutWindow_apply D.orbits (D.birth_source F) t

/-- The path vanishes at the left end of the window. -/
theorem impulsePath_initial : D.impulsePath W F ⟨W.a,left_mem_Icc.mpr W.lt.le⟩ = 0 :=
  cutWindow_initial D.orbits (D.birth_source F)

theorem impulseSource_apply : D.impulseSource W F =
    ∫ s, masked ℂ id s (D.windowR W (D.birth F s)) ∂stripTime W.a W.b := rfl

/-- The coefficients have the cap pairs of the extension of F by zero. -/
theorem births_impulses : D.Impulses (spread₀ W (D.birth F)) (extend W.sub F) := by
  filter_upwards [extend_ae W.sub F] with s hs
  rw [hs]
  by_cases h : s ∈ Icc W.a W.b
  · rw [spread₀_of h,indicator_of_mem h]
    exact D.birth_cap (W.sub h)
  · rw [spread₀,indicator_of_notMem h,indicator_of_notMem h,map_zero,map_zero,neg_zero,map_zero]

/-- The residual on the window is the restriction of the residual of the extended source. -/
theorem impulseSource_shrink :
    D.impulseSource W F = shrink W.sub (D.residualIntegral (spread₀ W (D.birth F))) := by
  rw [Data.residualIntegral,← (shrink W.sub).integral_comp_comm
    (D.residual_integral (spread₀_integrable (D.birth_source F))).1,impulseSource_apply]
  simp only [shrink_masked]
  exact (spread₀_integral (f := fun s x => masked ℂ id s (shrink W.sub (D.R x)))
    (fun s => by rw [map_zero,map_zero,map_zero]) (D.birth F)).symm

theorem shrink_solution : shrink W.sub (extend W.sub F +
    D.residualIntegral (spread₀ W (D.birth F))) = F + D.impulseSource W F := by
  rw [map_add,shrink_extend,impulseSource_shrink]

/-- The position J of `Z_IF` has the velocity of `Z_IF`, and `□J = F + K_IF` on the interior. -/
theorem window_equation : WaveEquation (G.toNormalMetric.restrict W.lt W.sub)
    (graphPosition W.lt.le (D.impulsePath W F)) (graphVelocity W.lt.le (D.impulsePath W F))
      fun t => ((F + D.impulseSource W F) t).value := by
  have h := window_transfer W (D.integrated_equation (spread₀_integrable (D.birth_source F))
    (D.births_impulses W F))
  rwa [shrink_solution] at h

/-- For almost every birth in the window the single cut path has the velocity equation on the
interior of the window. -/
theorem window_births : ∀ᵐ s ∂stripTime W.a W.b,
    (∂_{direction (d := 3) 0} (stripDist W.a W.b fun t x =>
      mask ℂ s t • graphPosition G.lt.le (D.path (D.birth F s)) t x) :
        𝓓'(openStrip W.a W.b, ℂ)) =
    stripDist W.a W.b fun t x =>
      mask ℂ s t • G.n (t,x) • graphVelocity G.lt.le (D.path (D.birth F s)) t x := by
  filter_upwards [ae_mono (time_mono W.sub) (D.single_cut (D.births_impulses W F)),
    ae_restrict_mem measurableSet_Icc] with s hs hm
  rw [spread₀_of hm] at hs
  exact time_window W.lt W.sub (source_mask (position_curve G.lt.le _).source s)
    (source_mask (lapse_curve G.toNormalMetric G.lt.le _).source s) hs

end Data

end Impulse

end Curvature.ProductSlab
