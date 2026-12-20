import Curvature.Harmonic.FixedChart.Products

/-!
# Passing the harmonic equations to the limit

For `sc:harmonic:strong-fixed-chart`, identify the L⁴ limit of the first
derivatives with the L² limit on the same finite-volume ball. The gauge
and principal equations then pass to the limit by uniqueness in L⁴
and L², respectively.
-/

open Filter MeasureTheory Metric
open scoped ENNReal Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.FixedChart

open Extension.Ball.Density RicciCoordinates
open Sobolev.Ball (region)

private theorem Strong.eq_of_ae {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Point} {p : ℝ≥0∞} {f g : ℕ → Point → E} {u v : Point → E}
    (hf : Strong μ p f u) (hg : Strong μ p g v) (hp : 1 ≤ p)
    (he : ∀ n, f n =ᵐ[μ] g n) : u =ᵐ[μ] v := by
  refine hf.unique ⟨hf.mem,hg.limit,hg.tendsto.congr ?_⟩ hp
  exact fun n => eLpNorm_congr_ae ((he n).symm.sub EventuallyEq.rfl)

variable {c : Point} {r : ℝ} {g : ℕ → MetricField} {u : MetricField}
    {P : Point → Grad} {T : Point → Hess}

theorem JetLimit.first_four (hj : JetLimit c r g u P T)
    (hP : CauchyIn (measure c r) 4 (fun n => D₁ (g n))) :
    Strong (measure c r) 4 (fun n => D₁ (g n)) P := by
  letI : IsFiniteMeasure (measure c r) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨V,hV⟩ := hP.exists_strong (by norm_num)
  have he := hV.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4) (by norm_num)
  exact hV.congr (he.unique hj.first (by norm_num))

theorem limit_equations
    (hA : Strong (measure c r) ⊤ (fun n x => (g n x)⁻¹) (fun x => (u x)⁻¹))
    (hP : CauchyIn (measure c r) 4 (fun n => D₁ (g n)))
    (hj : JetLimit c r g u P T)
    (hR : Strong (measure c r) 2 (fun n => RicciCoordinates.ricci (g n)) 0)
    (hc : ∀ n, ∀ᵐ x ∂measure c r,
      ∀ j, contractionGauge (g n x)⁻¹ (fun i => D₁ (g n) x i) j = 0)
    (heq : ∀ n, ∀ᵐ x ∂measure c r,
      InteriorHessian.contract (g n x)⁻¹ (D₂ (g n) x) =
        (-2 : ℝ) • RicciCoordinates.ricci (g n) x + (2 : ℝ) • Q (g n x)⁻¹ (fun i => D₁ (g n) x i)) :
    Equations (region c r) u (fun x i => P x i) (fun x i j => T x i j) := by
  have h₄ := hj.first_four hP
  have hC (j : Fin 3) :
      ∀ᵐ x ∂measure c r, contractionGauge (u x)⁻¹ (fun i => P x i) j = 0 := by
    have hz : Strong (measure c r) 4 (fun _ _ => (0 : ℝ)) 0 :=
      ⟨fun _ => MemLp.zero,MemLp.zero,by simp⟩
    exact (hA.gauge h₄ j).eq_of_ae hz (by norm_num) fun n => (hc n).mono fun _ hx => hx j
  have hQ := (hR.const_smul (-2)).add ((hA.quadratic h₄).const_smul 2)
  have hE := (hA.principal hj.second).eq_of_ae hQ (by norm_num) (fun n =>
    (heq n).mono fun _ hx => (InteriorHessian.contract_principal _ _).symm.trans hx)
  filter_upwards [ae_all_iff.mpr hC,hE] with x hx hxe
  refine ⟨hx,fun i j => ?_⟩
  simpa only [Pi.zero_apply, smul_zero, zero_add, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    using congrArg (fun M : Mat 3 => M i j) hxe

end Curvature.Harmonic.FixedChart
