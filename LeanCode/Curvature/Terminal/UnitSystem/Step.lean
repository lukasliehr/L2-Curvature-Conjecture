import Curvature.Terminal.UnitSystem.Datum

/-!
# One first-order system on the harmonic ball

Lemma `st:terminal-all:elliptic-step`. The threshold is the minimum of
the comparability threshold and of `(2c_*)⁻¹`. For a terminal datum of
order `m`, radii `1 ≤ s < t ≤ 2` and a scale `R ≥ 1` with
`X(t) ≤ η R^{2m}` the sum of the Sobolev norms on the inner ball satisfies
`W(s) ≤ B_m (H_m + η (R^{2m-1} + (t-s)⁻¹ R^{2m-2}))`. The constant `B_m ≥ 1`
is chosen before the datum, the radii and the scale.
-/

open Filter MeasureTheory Metric Module Set IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal.UnitSystem

open Harmonic (X)
open Harmonic.ExteriorChart.Orders (Terms Valid cost)
open Calculus.ProductDerivative (Index Field Word Data ordered)
open DivCurl (TimeOrientation MaximalVacuum)
open Interpolation (constant constant_ge orders)
open RicciCoordinates (part)
open Weighted (vol unweightedNorm jetCount)
local notation "I" => 𝓘(ℝ,X)
universe u₁ u₂ u₃ u₄

/-- The threshold `η₀ = min {η₁, (2c_*)⁻¹}`. -/
def ellipticThreshold : ℝ := min threshold (2*comparisonConstant)⁻¹

theorem ellipticThreshold_pos : 0 < ellipticThreshold :=
  lt_min threshold_pos (inv_pos.mpr (by linarith [comparison_large]))

theorem ellipticThreshold_le : ellipticThreshold ≤ threshold := min_le_left _ _

theorem ellipticThreshold_one : ellipticThreshold ≤ 1 :=
  (min_le_right _ _).trans (inv_le_one_of_one_le₀ (by linarith [comparison_large]))

/-- The estimate with a finite constant in the extended reals. -/
theorem elliptic_step_finite (m : ℕ) (hm : 1 ≤ m) : ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
    ∀ {F : Type u₁} {K : Type u₂} {M : Type u₃} {N : Type u₄}
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
      [ChartedSpace X M] [ChartedSpace K N] {J : ModelWithCorners ℝ F K}
      [IsManifold I ∞ M] [IsManifold J ∞ N]
      {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
      {o : TimeOrientation J g} {h : MaximalVacuum (E := X) g j T o}
      {χ : OpenPartialHomeomorph M X}
      [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {η : ℝ},
      Setting h χ m η → η ≤ ellipticThreshold → ∀ {s t R : ℝ}, 1 ≤ s → s < t → t ≤ 2 → 1 ≤ R →
        Xsize h χ m t ≤ ENNReal.ofReal (η * R ^ (2*m)) →
          Wsize h χ m s ≤ B * (jetSize h χ m +
            ENNReal.ofReal (η * (R ^ (2*m-1) + (t-s)⁻¹ * R ^ (2*m-2)))) := by
  obtain ⟨C₁,L,-,hL,hcol⟩ := column_interior m
  obtain ⟨C₂,hC₂,hcurv⟩ := curvature_interior.{u₁,u₂,u₃,u₄} m
  let c : ℝ≥0∞ := ENNReal.ofReal (constant m)
  let C₃ : ℝ≥0∞ := ENNReal.ofReal C₁ * (C₂ + L.length * c + 3 * c)
  let C₄ : ℝ≥0∞ := c + C₃
  have hC₄ : C₄ ≠ ⊤ := by finiteness
  have hj (n : ℕ) : jetCount n ≠ ⊤ := (Weighted.jetCount_lt_top n).ne
  refine ⟨9 * (jetCount (m+2) * C₄) + 9 * (jetCount (m+1) * C₄) + C₂,?_,?_⟩
  · have h₁ := hj (m+2)
    have h₂ := hj (m+1)
    finiteness
  intro F K M N _ _ _ _ _ _ _ _ J _ _ g j T o h χ _ _ _ η S hη s t R hs hst ht hR hX
  let E := jetSize h χ m + ENNReal.ofReal (η * (R ^ (2*m-1) + (t-s)⁻¹ * R ^ (2*m-2)))
  have ht' : t ≤ 3 := by linarith
  have ht₁ : 1 ≤ t := hs.trans hst.le
  have hη₀ := S.positive
  have hη₁ : η ≤ 1 := hη.trans ellipticThreshold_one
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hd : 1 ≤ (t-s)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by linarith)
  have hd₀ : 0 ≤ (t-s)⁻¹ := zero_le_one.trans hd
  have hin := inputs S ht' hX
  have hD := chart_data h χ S.chart
  have hF := fields S
  have hball : ball (0:X) t ⊆ χ.target :=
    ((ball_subset_ball ht').trans ball_subset_closedBall).trans S.target
  -- the three scales
  have e₁ : ENNReal.ofReal (η * R ^ (2*m-1)) ≤ E := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (self_le_add_left _ _)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hη₀.le
  have e₂ : ENNReal.ofReal (t-s)⁻¹ * ENNReal.ofReal (η * R ^ (2*m-2)) ≤ E := by
    rw [← ENNReal.ofReal_mul hd₀]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (self_le_add_left _ _)
    rw [mul_add,mul_left_comm]
    exact le_add_of_nonneg_left (by positivity)
  have e₃ : ENNReal.ofReal (η * R ^ (2*m-2)) ≤ E := by
    refine le_trans (le_mul_of_one_le_left zero_le ?_) e₂
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hd
  have hc (x : ℝ) : ENNReal.ofReal (constant m * x) = c * ENNReal.ofReal x :=
    ENNReal.ofReal_mul (zero_le_one.trans (constant_ge m))
  have hZ : Zsize h χ m t ≤ C₂ * E := by
    refine (hcurv S (hη.trans ellipticThreshold_le) hη₁ ht₁ ht' hR hin).trans
      (mul_le_mul_right ?_ _)
    exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) hη₀.le))
  have hsmooth (l : RIndex) : ContDiffOn ℝ ∞ (fun x => curvature h χ x l) (Weighted.ball t) :=
    (curvature_smooth h χ S.chart l).mono ((ball_eq t).le.trans hball)
  -- the derivatives of highest order
  have htop (k : Column) (W : Word) (hW : W.length = m) (a b : Spatial) :
      eLpNorm (part a (ordered W ((column k b).value (metric (g := g) (j := j) χ)
        (second h χ)))) 2 (vol (Weighted.ball s)) ≤ C₃ * E := by
    refine (hcol hF (fun x hx => metric_near S (hη.trans ellipticThreshold_le) hx)
      (zero_lt_one.trans_le hs) hst ht' k W hW a b).trans ?_
    change _ ≤ ENNReal.ofReal C₁ * (C₂ + L.length * c + 3 * c) * E
    rw [mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [add_mul,add_mul]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · have hZ₁ : (∑ l, unweightedNorm (Weighted.ball t) m fun x => curvature h χ x l) ≤
          C₂ * E := hZ
      refine le_trans (Finset.sum_le_sum fun l _ => ?_) hZ₁
      have hn := ordered_norm (hsmooth l) W
      rwa [hW] at hn
    · refine (cost_bound hin hD hball hη₀.le hη₁ hR ht₁ le_rfl hL).trans ?_
      rw [hc,mul_assoc]
      exact mul_le_mul_right (mul_le_mul_right e₁ _) _
    · refine (mul_le_mul_right (Finset.sum_le_sum fun b _ =>
        column_low hin hD hball hη₀.le hR ht₁ k b hW) _).trans ?_
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hc]
      calc
        _ = 3 * c * (ENNReal.ofReal (t-s)⁻¹ * ENNReal.ofReal (η * R ^ (2*m-2))) := by
          push_cast
          ring
        _ ≤ _ := mul_le_mul_right e₂ _
  have hmono {u : X → ℝ} (hu : ContDiffOn ℝ ∞ u χ.target) (n : ℕ) :
      unweightedNorm (Weighted.ball s) n u ≤ unweightedNorm (Weighted.ball t) n u :=
    scalar_mono hst.le (mem_scalar χ.open_target
      ((closedBall_subset_closedBall ht').trans S.target) hu n).1
  have hlow : ENNReal.ofReal (constant m * (η * R ^ (2*(m-1)))) ≤ C₄ * E := by
    rw [hc,show 2*(m-1) = 2*m-2 by omega]
    exact (mul_le_mul_right e₃ _).trans (mul_le_mul_left (self_le_add_right _ _) _)
  have htop' : C₃ * E ≤ C₄ * E := mul_le_mul_left (self_le_add_left _ _) _
  have hs₃ : s ≤ 3 := hst.le.trans ht'
  have hf (i : Pair) : unweightedNorm (Weighted.ball s) (m+2)
      (fun x => difference (metric (g := g) (j := j) χ) x i) ≤ jetCount (m+2) * (C₄ * E) := by
    refine metric_top hF.data hs₃ i ?_ fun W hW a b => (htop _ W hW a b).trans htop'
    refine (hmono (metric_smooth h χ S.chart i) _).trans (le_trans ?_ hlow)
    have hb := orders hη₀.le hR ht₁ (hin.metric i) (i := m-1) (by omega)
    rwa [show 2+(m-1) = m+1 by omega] at hb
  have hk (i : Pair) : unweightedNorm (Weighted.ball s) (m+1)
      (fun x => matrix (second h χ) x i) ≤ jetCount (m+1) * (C₄ * E) := by
    refine second_top hF.data hs₃ i ?_ fun W hW a => (htop _ W hW a _).trans htop'
    refine (hmono (second_smooth h χ S.chart i) _).trans (le_trans ?_ hlow)
    have hb := orders hη₀.le hR ht₁ (hin.second i) (i := m-1) (by omega)
    rwa [show 1+(m-1) = m by omega] at hb
  have hZ' : Zsize h χ m s ≤ C₂ * E := (H_mono hst.le χ.open_target
    ((closedBall_subset_closedBall ht').trans S.target) (curvature_smooth h χ S.chart) m).trans hZ
  have hX' : Xsize h χ m s ≤ 9 * (jetCount (m+2) * (C₄ * E)) + 9 * (jetCount (m+1) * (C₄ * E)) := by
    refine add_le_add ((Finset.sum_le_sum fun i _ => hf i).trans_eq ?_)
      ((Finset.sum_le_sum fun i _ => hk i).trans_eq ?_) <;>
    · rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
      norm_num
  refine (add_le_add hX' hZ').trans_eq ?_
  ring

/-- **Lemma** `st:terminal-all:elliptic-step`. -/
theorem elliptic_step (m : ℕ) (hm : 1 ≤ m) : ∃ B : ℝ, 1 ≤ B ∧
    ∀ {F : Type u₁} {K : Type u₂} {M : Type u₃} {N : Type u₄}
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
      [ChartedSpace X M] [ChartedSpace K N] {J : ModelWithCorners ℝ F K}
      [IsManifold I ∞ M] [IsManifold J ∞ N]
      {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
      {o : TimeOrientation J g} {h : MaximalVacuum (E := X) g j T o}
      {χ : OpenPartialHomeomorph M X}
      [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {η : ℝ},
      Setting h χ m η → η ≤ ellipticThreshold → ∀ {s t R : ℝ}, 1 ≤ s → s < t → t ≤ 2 → 1 ≤ R →
        Xsize h χ m t ≤ ENNReal.ofReal (η * R ^ (2*m)) →
          Wsize h χ m s ≤ ENNReal.ofReal B * (jetSize h χ m +
            ENNReal.ofReal (η * (R ^ (2*m-1) + (t-s)⁻¹ * R ^ (2*m-2)))) := by
  obtain ⟨B,hB,hb⟩ := elliptic_step_finite.{u₁,u₂,u₃,u₄} m hm
  refine ⟨max 1 B.toReal,le_max_left _ _,?_⟩
  intro F K M N _ _ _ _ _ _ _ _ J _ _ g j T o h χ _ _ _ η S hη s t R hs hst ht hR hX
  refine (hb S hη hs hst ht hR hX).trans (mul_le_mul_left ?_ _)
  exact (ENNReal.ofReal_toReal hB).ge.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

end Curvature.Terminal.UnitSystem
