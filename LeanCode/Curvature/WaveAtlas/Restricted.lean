import Curvature.WaveAtlas.Restricted.Norms

/-!
# Initial bounds for any enlarged atlas

Lemma `st:fd203-3:restricted`. Use the same higher constants,
including order zero. The only extra term in the mixed comparison
is the L² norm of the value of the metric deviation on a full
translated ball. Its factor uses the exact Lebesgue volume of
that ball and is independent of the number and location of centers.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.WaveAtlas

open Harmonic (X metricMatrix)
open Weighted (exterior unweightedNorm vol)
local notation "S" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R H Λ M : ℝ} {N N₁ : ℕ} {L : Layout Y r R N} {E : Layout Y r H N₁}
    {A : Type*} {B : ℕ → ℝ}

def valueBound (r Λ : ℝ) :=
  3*(Λ+1)*√((volume (ball (0:X) (2*r))).toReal)

def restrictedBound (r Λ M : ℝ) := Λ+M+valueBound r Λ

theorem valueBound_nonneg (r : ℝ) (hΛ : 1 ≤ Λ) : 0 ≤ valueBound r Λ := by
  unfold valueBound
  positivity

theorem restrictedBound_ge (r : ℝ) (hΛ : 1 ≤ Λ) (hm : 0 ≤ M) :
    Λ ≤ restrictedBound r Λ M :=
  (le_add_of_nonneg_right hm).trans (le_add_of_nonneg_right (valueBound_nonneg _ hΛ))

namespace Input
variable (P : Input L A Λ M B) (α : A)

theorem value_le (p : Center r R) :
    eLpNorm (deviation (L.translated p) (P.g α)) 2 (vol (Weighted.ball (2*r))) ≤
      ENNReal.ofReal (valueBound r Λ) := by
  have hn : ∀ᵐ x ∂vol (Weighted.ball (2*r)),
      ‖deviation (L.translated p) (P.g α) x‖ ≤ 3*(Λ+1) :=
    (ae_restrict_mem (Weighted.ball (2*r)).isOpen.measurableSet).mono fun _ hx =>
      (P.controlled α).chart_value (P.metric α) (.inr p) ((ball_eq _).le hx)
  refine (eLpNorm_le_of_ae_bound hn).trans_eq ?_
  have hΛ := P.lower
  rw [vol,Measure.restrict_apply_univ,ball_eq,ENNReal.toReal_ofNat,valueBound,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 3*(Λ+1)),Real.sqrt_eq_rpow,one_div,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
    ENNReal.ofReal_toReal (measure_ball_lt_top.ne),mul_comm]

theorem mixed_ball (p : Center r R) :
    unweightedNorm (Weighted.ball (2*r)) 3 (deviation (L.translated p) (P.g α)) +
      unweightedNorm (Weighted.ball (2*r)) 2 (array (L.translated p) (P.k α)) ≤
      ENNReal.ofReal (restrictedBound r Λ M) := by
  have hs := deviation_smooth (L.translated_atlas p) (P.metric_smooth α)
  have he : (L.translated p).target = (Weighted.ball (2*r) : Set X) := (ball_eq _).symm
  rw [he] at hs
  have hh := Spatial.value (U := Weighted.ball (2*r)) hs 2
  rw [gradient_deviation] at hh
  have hu : higherSize (exterior R) L.Φ (P.g α) (P.k α) 2 ≤ ENNReal.ofReal M := by
    refine le_trans ?_ (P.mixed α).exterior
    rw [Layout.mixedSize,add_assoc (_ + _)]
    exact le_add_self
  refine (add_le_add hh le_rfl).trans ?_
  rw [add_assoc]
  refine (add_le_add (P.value_le α p) ((P.higher_ball α p 2).trans hu)).trans ?_
  rw [← ENNReal.ofReal_add (valueBound_nonneg _ P.lower) P.size]
  exact ENNReal.ofReal_le_ofReal (by unfold restrictedBound; linarith [P.lower])

variable (h : Enlargement L E)
include h

theorem mixed_core (i : Fin N₁) :
    E.coreSize (P.g α) (P.k α) i ≤ ENNReal.ofReal (restrictedBound r Λ M) := by
  obtain ⟨j,hj⟩ := h.core_restriction i
  have he := (L.chart_target j).trans (ball_eq _).symm
  obtain ⟨hg,hk,_⟩ := P.regular_array α hj.larger he
  let V := Weighted.ball (2*r)
  have h₁ : EqOn (deviation (E.φ i) (P.g α)) (deviation (L.chart j) (P.g α)) V :=
    fun _ hx => hj.differences _ ((core_target E i).symm.le hx)
  have h₂ : EqOn (array (E.φ i) (P.k α)) (array (L.chart j) (P.k α)) V :=
    fun _ hx => hj.values _ ((core_target E i).symm.le hx)
  refine (add_le_add (translate_zero hg Subset.rfl h₁ 3) (translate_zero hk Subset.rfl h₂ 2)).trans ?_
  cases j with
  | inl l => exact ((P.mixed α).core l).trans (ENNReal.ofReal_le_ofReal
      (by unfold restrictedBound; linarith [P.lower,valueBound_nonneg r P.lower]))
  | inr p => exact P.mixed_ball α p

theorem restricted :
    (∀ x ∈ (exterior R : Set X),
      Weighted.TensorChange.Comparable (metricMatrix L.Φ (P.g α) x) Λ⁻¹ Λ) ∧
    E.Controlled (P.g α) (restrictedBound r Λ M) ∧
    E.MixedBound (P.g α) (P.k α) (restrictedBound r Λ M) ∧
    (∀ i j, higherSize (Weighted.ball (2*r)) (E.φ i) (P.g α) (P.k α) j ≤
      ENNReal.ofReal (B j)) ∧
    (∀ j, higherSize (exterior H) E.Φ (P.g α) (P.k α) j ≤ ENNReal.ofReal (B j)) := by
  have hf := restrictedBound_ge r P.lower P.size
  have hm : M ≤ restrictedBound r Λ M := by
    unfold restrictedBound
    linarith [P.lower,valueBound_nonneg r P.lower]
  exact ⟨fun _ hx => (P.controlled α).end_comparison (L.end_target.symm.le hx),
    ((P.controlled α).restricted h).increase hf,⟨P.size.trans hm,P.mixed_core α h,
      (P.mixed_end α h).trans (ENNReal.ofReal_le_ofReal hm)⟩,
    P.higher_core α h,P.higher_end α h⟩

end Input
end Curvature.WaveAtlas
