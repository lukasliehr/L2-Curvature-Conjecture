import Curvature.ProductSlab.Impulse.BirthBounds

/-!
# Restricted spectral impulses

Lemma `st:fd161-2:spectral-impulses`. For prefix data and `I = [a,b] ⊆ [0,S]` the maps `Z_I` and
`K_I` send a source class G to the graph path `Z_IG(t) = ∫_Iχ_s(t)A(t)h_s(G)ds` and the residual
`K_IG = ∫_Iχ_s(Rh_s(G))|_Ids`, where `h_s(G) = A(s)⁻¹(0,-n(s)G(s))`. The source norm is
`‖dG‖_{L²(dV;I)}` and `B_G = ∫_I‖dG(s)‖_{2,s}ds`. The position `J_IG` solves `□J_IG = G + K_IG` on
the interior with zero initial data, and `‖K_IG‖ ≤ q_I‖G‖` with `q_I ≤ 1/2`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal LineDeriv Topology

noncomputable section

namespace Curvature.ProductSlab.Impulse

open Angular (Space)
open Restart.Completed (HomOne Graph)
open Wave.Normal

namespace ShortData

variable {S : ℝ} {D : ProductSlab.Data S} {Λ K ε M η N : ℝ} {h : ShortChart D Λ K ε M η N}
    {C_S Kb : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [SeparableSpace X] (P : ShortData h C_S Kb X) (W : Window S) (F : HomForcing W.a W.b)

/-- The cap norms of the path are bounded by the integral of the coefficients. -/
theorem path_size (t : Icc W.a W.b) :
    ENNReal.ofReal (P.impulse.cap (windowIn W t) (P.impulse.impulsePath W F t)) ≤
      ENNReal.ofReal P.impulse.M_A * ∫⁻ s in Icc W.a W.b, ‖P.impulse.birth F s‖ₑ := by
  have hi := P.impulse.birth_source F
  have hp (y : Graph (chartWeight η)) : P.impulse.cap (windowIn W t) y ≤ P.impulse.M * ‖y‖ :=
    (P.impulse.cap_norm _ y).2
  have h₁ := seminorm_integral_le' (P.impulse.cap (windowIn W t)) hp
    (window_integrable (A := P.impulse.A) hi t)
  have h₂ : P.impulse.cap (windowIn W t) (P.impulse.impulsePath W F t) ≤
      P.impulse.M_A * ∫ s, ‖P.impulse.birth F s‖ ∂stripTime W.a W.b := by
    rw [P.impulse.impulsePath_apply W F t,← integral_const_mul]
    refine h₁.2.trans (integral_mono h₁.1 (hi.norm.const_mul _) fun s => ?_)
    refine (map_smul_eq_mul (P.impulse.cap (windowIn W t)) _ _).trans_le ?_
    exact (mul_le_of_le_one_left (apply_nonneg _ _) (mask_norm _ _)).trans (P.impulse.path_le _ _)
  refine (ENNReal.ofReal_le_ofReal h₂).trans_eq ?_
  rw [ENNReal.ofReal_mul P.impulse.M_A_nonneg,ofReal_integral_norm_eq_lintegral_enorm hi]

/-- The residual is bounded by the integral of the coefficients with the factor `α`. -/
theorem source_size : D.homNorm W (P.impulse.impulseSource W F) ≤
    ENNReal.ofReal P.alpha * ∫⁻ s in Icc W.a W.b, ‖P.impulse.birth F s‖ₑ := by
  have hi := P.impulse.birth_source F
  rw [P.impulse.impulseSource_shrink W F]
  refine (homNorm_shrink D.toFramed (V := W) (W := D.full) W.sub _).trans
    ((P.src_eq (P.impulse.residualIntegral (spread₀ W (P.impulse.birth F)))).symm.trans_le ?_)
  refine (ENNReal.ofReal_le_ofReal
    (P.impulse.residual_integral (spread₀_integrable hi)).2).trans_eq ?_
  rw [h.weight,spread₀_integral (f := fun _ x => ‖x‖) fun _ => norm_zero,
    ENNReal.ofReal_mul (mul_nonneg P.impulse.C_R_nonneg h.pos.le),
    ofReal_integral_norm_eq_lintegral_enorm hi]
  rfl

theorem path_mass (t : Icc W.a W.b) :
    ENNReal.ofReal (P.impulse.cap (windowIn W t) (P.impulse.impulsePath W F t)) ≤
      ENNReal.ofReal (P.impulse.M_A * (P.C_i * P.M_n)) * sliceMass D.toFramed W F := by
  rw [ENNReal.ofReal_mul P.impulse.M_A_nonneg,mul_assoc]
  exact (P.path_size W F t).trans (mul_le_mul_right (P.birth_integral W F) _)

theorem source_mass : D.homNorm W (P.impulse.impulseSource W F) ≤
    ENNReal.ofReal (P.alpha * (P.C_i * P.M_n)) * sliceMass D.toFramed W F := by
  rw [ENNReal.ofReal_mul P.alpha_nonneg,mul_assoc]
  exact (P.source_size W F).trans (mul_le_mul_right (P.birth_integral W F) _)

/-- The contraction bound of the residual. -/
theorem source_contraction : D.homNorm W (P.impulse.impulseSource W F) ≤
    ENNReal.ofReal (P.q W) * D.homNorm W F := by
  have h₁ := (P.source_mass W F).trans_eq (by rw [ENNReal.ofReal_mul P.alpha_nonneg,mul_assoc])
  refine h₁.trans ((mul_le_mul_right (P.mass_bound W F) _).trans_eq ?_)
  rw [← mul_assoc,← ENNReal.ofReal_mul P.alpha_nonneg,q]
  congr 2
  ring

/-- Lemma `st:fd161-2:spectral-impulses`. The maps `Z_I = impulsePath W` and `K_I = impulseSource W`
on the source classes are linear and continuous. The formulas hold with every strongly measurable
representative g of the source F. -/
theorem spectral_impulses : (0 ≤ P.q W ∧ P.q W ≤ 1 / 2) ∧
    (∀ s, (P.impulse.A s).IsInvertible ∧
      ∀ y, ‖(P.impulse.A s).inverse y‖ ≤ P.C_i * P.impulse.cap s y) ∧
    (∀ g : ℝ → HomOne, StronglyMeasurable g → g =ᵐ[stripTime W.a W.b] F →
      StronglyMeasurable (P.impulse.birth g) ∧
      (∀ s (hs : s ∈ Icc W.a W.b), P.impulse.birth g s = (P.impulse.A ⟨s,W.sub hs⟩).inverse
          (velocityPair (chartWeight η) (-(multiply ℂ ℂ (fun x => h.slab.n (s,x)) (g s)))) ∧
        P.impulse.A ⟨s,W.sub hs⟩ (P.impulse.birth g s) =
          velocityPair (chartWeight η) (-(multiply ℂ ℂ (fun x => h.slab.n (s,x)) (g s)))) ∧
      ∫⁻ s in Icc W.a W.b, ‖P.impulse.birth g s‖ₑ ≤
        ENNReal.ofReal (P.C_i * P.M_n) * sliceMass D.toFramed W g ∧
      ENNReal.ofReal (P.C_i * P.M_n) * sliceMass D.toFramed W g ≤
        ENNReal.ofReal (P.C_c * √(W.b - W.a)) * D.homNorm W F ∧
      (∀ t : Icc W.a W.b, Integrable (fun s => mask ℂ s t •
          P.impulse.A (windowIn W t) (P.impulse.birth g s)) (stripTime W.a W.b) ∧
        P.impulse.impulsePath W F t = ∫ s, mask ℂ s t •
          P.impulse.A (windowIn W t) (P.impulse.birth g s) ∂stripTime W.a W.b) ∧
      (Integrable (fun s => masked ℂ id s (shrink W.sub (P.impulse.R (P.impulse.birth g s))))
          (stripTime W.a W.b) ∧
        P.impulse.impulseSource W F = ∫ s, masked ℂ id s
          (shrink W.sub (P.impulse.R (P.impulse.birth g s))) ∂stripTime W.a W.b) ∧
      (∀ t : Icc W.a W.b,
        ENNReal.ofReal (P.impulse.cap (windowIn W t) (P.impulse.impulsePath W F t)) ≤
          ENNReal.ofReal (P.impulse.M_A * (P.C_i * P.M_n)) * sliceMass D.toFramed W g) ∧
      D.homNorm W (P.impulse.impulseSource W F) ≤
        ENNReal.ofReal (P.alpha * (P.C_i * P.M_n)) * sliceMass D.toFramed W g ∧
      ∀ᵐ s ∂stripTime W.a W.b, (∂_{direction (d := 3) 0} (stripDist W.a W.b fun t x =>
          mask ℂ s t • graphPosition h.slab.lt.le (P.impulse.path (P.impulse.birth g s)) t x) :
            𝓓'(openStrip W.a W.b, ℂ)) =
        stripDist W.a W.b fun t x => mask ℂ s t • h.slab.n (t,x) •
          graphVelocity h.slab.lt.le (P.impulse.path (P.impulse.birth g s)) t x) ∧
    D.homNorm W (P.impulse.impulseSource W F) ≤ ENNReal.ofReal (P.q W) * D.homNorm W F ∧
    P.impulse.impulsePath W F ⟨W.a,left_mem_Icc.mpr W.lt.le⟩ = 0 ∧
    WaveEquation (h.slab.toNormalMetric.restrict W.lt W.sub)
      (graphPosition W.lt.le (P.impulse.impulsePath W F))
      (graphVelocity W.lt.le (P.impulse.impulsePath W F))
      fun t => ((F + P.impulse.impulseSource W F) t).value := by
  refine ⟨P.q_bounds W,fun s => ⟨P.impulse.inverse.1 s,P.inverse_le s⟩,fun g hg he => ?_,
    P.source_contraction W F,P.impulse.impulsePath_initial W F,P.impulse.window_equation W F⟩
  have hb := P.impulse.birth_congr he
  have hm := sliceMass_congr D.toFramed W he
  have hi : Integrable (P.impulse.birth g) (stripTime W.a W.b) :=
    (P.impulse.birth_source F).congr hb.symm
  refine ⟨P.impulse.birth_measurable hg,fun s hs => ?_,P.birth_integral W g,?_,fun t => ⟨?_,?_⟩,
    ⟨cuts_integrable (P.impulse.windowR W) hi,?_⟩,fun t => ?_,?_,?_⟩
  · rw [P.impulse.birth_of (W.sub hs)]
    exact ⟨P.impulse.coefficient_apply _ _,P.impulse.coefficient_cap _ _⟩
  · rw [hm]
    exact P.mass_bound W F
  · exact window_integrable hi t
  · rw [P.impulse.impulsePath_apply W F t]
    refine integral_congr_ae ?_
    filter_upwards [hb] with s hs
    rw [hs]
  · rw [P.impulse.impulseSource_apply W F]
    refine integral_congr_ae ?_
    filter_upwards [hb] with s hs
    rw [hs]
    rfl
  · rw [hm]
    exact P.path_mass W F t
  · rw [hm]
    exact P.source_mass W F
  · filter_upwards [hb,P.impulse.window_births W F] with s hs h₁
    rwa [hs]

end ShortData

end Curvature.ProductSlab.Impulse
