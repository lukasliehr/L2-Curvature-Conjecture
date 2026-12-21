import Curvature.Graph.AEAtlas.Higher

/-!
# One set of Jacobi data

All numerical parameters are fixed from the charts, Λ, M, B₂ and B₃
before introducing a family member. The unweighted core estimate
uses the value of the metric deviation as well as its derivatives.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Graph.AEAtlas

open Harmonic (X metricMatrix)
open WaveAtlas (Layout Input Enlargement higherSize array derivative deviation valueBound)
open Weighted (unweightedNorm weightedNorm vol)
open Weighted.Elliptic (JacobiData)
local notation "S" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    {r R H Λ M B₂ B₃ : ℝ} {N N₁ : ℕ} {L : Layout Y r R N} {E : Layout Y r H N₁}
    {A : Type*} {B : ℕ → ℝ} {e : OpenPartialHomeomorph Y X}

omit [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y] in
theorem value_le {g : BilinearField S Y} (hg : IsRiemannian S g)
    (he : e ∈ maximalAtlas S ∞ Y) (ht : e.target = ball (0:X) 3)
    (hΛ : 1 ≤ Λ) (hc : Harmonic.Comparison g e Λ) :
    eLpNorm (deviation e g) 2 (vol (Weighted.ball 3)) ≤ ENNReal.ofReal (valueBound (3/2) Λ) := by
  have hn : ∀ᵐ x ∂vol (Weighted.ball 3), ‖deviation e g x‖ ≤ 3*(Λ+1) := by
    filter_upwards [ae_restrict_mem (Weighted.ball 3).isOpen.measurableSet] with x hx
    have hh : ‖(1 : Einstein.Mat 3)‖ = √3 := by
      apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [frobenius_norm_sq,Real.sq_sqrt (by norm_num)]
      simp [Matrix.one_apply]
    have hs : √3 ≤ 3 := by norm_num [Real.sqrt_le_iff]
    rw [deviation,Weighted.ExteriorMetric.norm_deviation]
    refine (norm_sub_le ..).trans ?_
    have hx' := ht.ge ((WaveAtlas.ball_eq _).le hx)
    rw [hh,mul_add,mul_one]
    exact add_le_add ((Harmonic.norm_metricMatrix_le hg he hΛ hc hx').trans
      (mul_le_mul_of_nonneg_right hs (zero_le_one.trans hΛ))) hs
  refine (eLpNorm_le_of_ae_bound hn).trans_eq ?_
  rw [vol,Measure.restrict_apply_univ,WaveAtlas.ball_eq,ENNReal.toReal_ofNat,valueBound,
    show (2:ℝ)*(3/2) = 3 by norm_num,ENNReal.ofReal_mul (by positivity : 0 ≤ 3*(Λ+1)),
    Real.sqrt_eq_rpow,one_div,← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
    ENNReal.ofReal_toReal measure_ball_lt_top.ne,mul_comm]

namespace Geometry

variable (G : Geometry E)

theorem higher_nonneg {b : ℝ} (hb : 0 ≤ b) (j : ℕ) : 0 ≤ G.multiplier j * b :=
  mul_nonneg (zero_le_one.trans (G.one_le j)) hb

def data (hΛ : 1 ≤ Λ) (hM : 0 ≤ M) (h₂ : 0 ≤ B₂) (h₃ : 0 ≤ B₃) : JacobiData Y where
  core := G.core
  oneEnd := G.oneEnd
  Λ := G.ellipticity Λ
  B := M + (valueBound (3/2) (G.ellipticity Λ) + G.multiplier 2 * B₂)
  L₁ := embedding * (G.multiplier 2 * B₂)
  L₂ := embedding * (2 * (G.multiplier 3 * B₃))
  K₀ := embedding * (G.multiplier 2 * B₂)
  one := hΛ.trans (G.original_le Λ)
  size_nonneg := add_nonneg hM (add_nonneg
    (WaveAtlas.valueBound_nonneg _ (hΛ.trans (G.original_le Λ))) (G.higher_nonneg h₂ 2))
  first_nonneg := mul_nonneg embedding_nonneg (G.higher_nonneg h₂ 2)
  second_nonneg := mul_nonneg embedding_nonneg (mul_nonneg (by norm_num) (G.higher_nonneg h₃ 3))
  value_nonneg := mul_nonneg embedding_nonneg (G.higher_nonneg h₂ 2)

theorem restricted_end (hΛ : 1 ≤ Λ) (hM : 0 ≤ M) (h₂ : 0 ≤ B₂) (h₃ : 0 ≤ B₃) :
    (G.data hΛ hM h₂ h₃).endChart = E.Φ :=
  G.main _

variable [NoncompactSpace Y] (P : Input L A Λ M B) (h : Enlargement L E) (α : A)

abbrev fixed (P : Input L A Λ M B) :=
  G.data P.lower P.size (P.higher 2) (P.higher 3)

include h

theorem end_bound :
    (G.fixed P).endSize (P.g α) (P.k α) ≤ ENNReal.ofReal (G.fixed P).B := by
  rw [JacobiData.endSize,show (G.fixed P).endChart = E.Φ from G.main _,
    show (G.fixed P).core.R₀ = H from G.radius,
    weighted_eq (P.metric α) E.end_atlas E.end_target,add_right_comm
      (weightedNorm _ _ _ _)]
  exact (P.mixed_end α h).trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right
    (add_nonneg (WaveAtlas.valueBound_nonneg _ (P.lower.trans (G.original_le Λ)))
      (G.higher_nonneg (P.higher 2) 2))))

theorem core_bound (i : Fin G.core.nc) :
    (G.fixed P).coreSize (P.g α) (P.k α) i ≤ ENNReal.ofReal (G.fixed P).B := by
  have ht := (G.core.core_target i).trans (WaveAtlas.ball_eq _).symm
  have hs := WaveAtlas.deviation_smooth (G.core.core_atlas i) (P.metric_smooth α)
  rw [ht] at hs
  have hg := WaveAtlas.Spatial.value (U := Weighted.ball 3) hs 2
  rw [WaveAtlas.gradient_deviation] at hg
  have he := G.comparison ((P.controlled α).restricted h) (.inr i)
  have hΛ := P.lower.trans (G.original_le Λ)
  have hv := value_le (P.metric α) (G.core.core_atlas i) (G.core.core_target i) hΛ he
  have hb := G.higher P h α (.inr i) 2
  rw [domain_core] at hb
  change unweightedNorm (Weighted.ball 3) 3 (fun x => metricMatrix (G.core.cores i) (P.g α) x - 1) +
    unweightedNorm (Weighted.ball 3) 2 (array (G.core.cores i) (P.k α)) ≤ _
  rw [unweighted_eq (P.metric α) (G.core.core_atlas i) ht]
  refine (add_le_add hg le_rfl).trans ?_
  rw [add_assoc]
  refine (add_le_add hv hb).trans ?_
  rw [← ENNReal.ofReal_add (WaveAtlas.valueBound_nonneg _ hΛ) (G.higher_nonneg (P.higher 2) 2)]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left P.size)

/-- Membership of every initial pair in a single fixed class. -/
theorem member : (G.fixed P).Member (P.metric α) (P.k α) := by
  have hb (q : G.core.Index) {x : X} (hx : x ∈ (G.core.chart q).target) :=
    pointwise_bounds G.core q (P.metric α) (P.regular α)
      (G.higher_nonneg (P.higher 2) 2) (G.higher_nonneg (P.higher 3) 3)
      (G.higher P h α q 2) (G.higher P h α q 3) hx
  exact ⟨P.regular α,P.symmetric α,G.green ((P.controlled α).restricted h),
    G.end_bound P h α,G.core_bound P h α,
    fun q _ hx => (hb q hx).1,fun q _ hx => (hb q hx).2.1,fun q _ hx => (hb q hx).2.2⟩

end Geometry
end Curvature.Graph.AEAtlas
