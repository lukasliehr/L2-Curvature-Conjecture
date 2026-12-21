import Curvature.Initial.RotationCharts.Metric

/-!
# Common bounds for the six rotation charts

Lemma 45.12 (`st:fd057-1:rotation-charts`). Use the sum of the
four derivative norms, including order zero, on the compact
coordinate images. This controls every chart and every derivative
through the specified order with a single numerical bound.
-/

open Filter Matrix Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Real Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.RotationCharts
open Angular (Sphere)
open Parabolic.Graph (Ambient Plane)
open RicciCoordinates (Mat form field)
open Sobolev (axis)
open Local.Rotation (Index sign patch project inverse frame)

theorem rotation (c : Index) {w : Sphere} (hw : w ∈ closure (V c)) :
    Q c (project c w.val) = frame c w.val ∧
    (frame c w.val)ᵀ * frame c w.val = 1 ∧ (frame c w.val).det = 1 ∧
    euclideanOperator (frame c w.val) (axis 2) = w.val := by
  have hh := Local.Rotation.narrow c hw
  exact ⟨congrArg (frame c) (Local.Rotation.left hh),Local.Rotation.frame_spec hh⟩

private theorem continuous_order {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} (h : ContDiffOn ℝ ∞ f (ball 0 1)) (n : ℕ) :
    ContinuousOn (fun y => ‖iteratedFDeriv ℝ n f y‖) (ball 0 1) :=
  ((h.continuousOn_iteratedFDerivWithin
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl n) isOpen_ball.uniqueDiffOn).congr
      (iteratedFDerivWithin_of_isOpen n isOpen_ball).symm).norm

theorem connection_smooth (c : Index) : ContDiffOn ℝ ∞ (Γ c) (ball 0 1) :=
  contDiffOn_pi.mpr fun k => contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j =>
    symbols_smooth c k i j

def cost (c : Index) (n : ℕ) (y : Plane) :=
  ‖iteratedFDeriv ℝ n (Q c) y‖ + ‖iteratedFDeriv ℝ n (σ c) y‖ +
    ‖iteratedFDeriv ℝ n (fun z => (σ c z)⁻¹) y‖ + ‖iteratedFDeriv ℝ n (Γ c) y‖

theorem uniform (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c : Index, ∀ j ≤ n, ∀ y ∈ coords c, cost c j y ≤ B := by
  have h (c : Index) (j : Fin (n+1)) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ coords c, cost c j y ≤ B := by
    have hc : ContinuousOn (cost c j) (ball 0 1) :=
      (((continuous_order (Q_smooth c) j).add (continuous_order (smooth c) j)).add
        (continuous_order (inverse_smooth c) j)).add (continuous_order (connection_smooth c) j)
    obtain ⟨B,hB⟩ := (coords_compact c).exists_bound_of_continuousOn (hc.mono (coords_inside c))
    exact ⟨max 0 B,le_max_left ..,fun y hy =>
      (le_abs_self _).trans ((hB y hy).trans (le_max_right ..))⟩
  choose B hB hb using h
  refine ⟨∑ c, ∑ j, B c j,Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun j _ => hB c j,?_⟩
  intro c j hj y hy
  let k : Fin (n+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  refine (hb c k y hy).trans ?_
  exact (Finset.single_le_sum (f := B c) (fun j _ => hB c j) (Finset.mem_univ k)).trans
    (Finset.single_le_sum (f := fun c => ∑ j, B c j)
      (fun c _ => Finset.sum_nonneg fun j _ => hB c j) (Finset.mem_univ c))

theorem bounds (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c : Index, ∀ w ∈ K c,
      let y := project c w.val
      (∀ j ≤ n, ‖iteratedFDeriv ℝ j (Q c) y‖ ≤ B) ∧
      ‖σ c y‖ ≤ B ∧ ‖(σ c y)⁻¹‖ ≤ B ∧ ‖Γ c y‖ ≤ B := by
  obtain ⟨B,hB,h⟩ := uniform n
  refine ⟨B,hB,fun c w hw => ?_⟩
  intro y
  have hy : y ∈ coords c := ⟨w,hw,rfl⟩
  have h₀ := h c 0 (Nat.zero_le n) y hy
  simp only [cost,norm_iteratedFDeriv_zero] at h₀
  refine ⟨fun j hj => ?_,?_,?_,?_⟩
  · have hh := h c j hj y hy
    unfold cost at hh
    exact le_trans (le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _))
        (norm_nonneg _)) hh
  all_goals linarith [norm_nonneg (Q c y),norm_nonneg (σ c y),norm_nonneg (σ c y)⁻¹,norm_nonneg (Γ c y)]

end Curvature.Initial.RotationCharts
