import Curvature.Einstein.EndWaves.Curvature.Metric

/-!
# Coordinate curvature jets before restriction to a graph

Step 5 of `st:fe001-1:waves`. All 4+j slots use Cartesian spacetime
directions. The pointwise bound holds on every slice with the stated
order-(m+1) size. It uses no numerical bound on higher solution norms.
-/

open Filter MeasureTheory Set
open scoped Matrix.Norms.L2Operator ContDiff Topology ENNReal

noncomputable section

namespace Curvature.Einstein.EndWaves
open Iteration (Uniform Domain openSlab isOpen_openSlab metricField size)
open Reduction (State E)
open Sobolev (axis)

/-- Squared Euclidean entry length of the all-covariant curvature jet. -/
def curvatureSq (G : Iteration.Field E) (j : ℕ) (z : X) : ℝ :=
  ∑ I : Fin (4+j) → Fin 4, (Chart.curvatureJet (metric (metricField G)) j z (axis ∘ I))^2

theorem curvatureSq_nonneg (G : Iteration.Field E) (j : ℕ) (z : X) :
    0 ≤ curvatureSq G j z := Finset.sum_nonneg fun _ _ => sq_nonneg _

namespace Ambient

private theorem coordinate_bound (j m : ℕ) (M : ℝ) (hm : 1 ≤ m) (hj : j ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Sample (m+1) M, curvatureSq s.G j s.z ≤ C * majorant s ^ 2 := by
  have hg := metric_jet (state_jet (m+1) M (by omega) (m+2))
  have hr := curvatureJet_jet j (k := 0) (r := 0) (hg.restrict (by omega) (by omega))
  obtain ⟨C,hC,h⟩ := hr.base
  refine ⟨(4:ℝ)^(4+j) * C^2,by positivity,fun s => ?_⟩
  have hs : ‖Chart.curvatureJet (metric (metricField s.G)) j s.z‖ ≤ C * majorant s :=
    (h s).2 (by omega) (by omega)
  have he (I : Fin (4+j) → Fin 4) :
      (Chart.curvatureJet (metric (metricField s.G)) j s.z (axis ∘ I))^2 ≤
        (C * majorant s)^2 := by
    have hu := (Chart.curvatureJet (metric (metricField s.G)) j s.z).le_opNorm (axis ∘ I)
    simp only [Function.comp_apply,Sobolev.norm_axis,Finset.prod_const_one,mul_one] at hu
    exact sq_le_sq.mpr ((Real.norm_eq_abs _).symm.le.trans (hu.trans (hs.trans (le_abs_self _))))
  refine (Finset.sum_le_sum (s := Finset.univ) fun I _ => he I).trans_eq ?_
  simp [mul_pow,mul_assoc]

end Ambient

theorem curvature_estimate (m : ℕ) (M : ℝ) (hm : 1 ≤ m) (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {T R : ℝ} {D : ℕ → ℕ → ℝ} {G₀ v₀ : Domain → E}
      {G : Iteration.Field E} {U : Iteration.Field State},
      Uniform 4 T R D G₀ v₀ G U → ∀ z ∈ openSlab T, size (m+1) (U (z 0)) ≤ M →
      (∑ j ∈ Finset.range (m+1), curvatureSq G j z) ≤ C * ‖Z (m+1) (U (z 0)) (spacePart z)‖^2 := by
  choose C hC h using fun j : ℕ => Ambient.coordinate_bound (min j m) m M hm (min_le_right _ _)
  refine ⟨∑ j ∈ Finset.range (m+1), C j,Finset.sum_nonneg fun j _ => hC j,?_⟩
  intro T R D G₀ v₀ G U sol z hz hv
  let s : Ambient.Sample (m+1) M := ⟨by omega,hM,T,R,D,G₀,v₀,G,U,sol,z,hz,hv⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have he := h j s
  rw [min_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hj))] at he
  exact he

variable {T R : ℝ} {D : ℕ → ℕ → ℝ} {G₀ v₀ : Domain → E}
    {G : Iteration.Field E} {U : Iteration.Field State}

theorem continuous_curvatureSq (h : Uniform 4 T R D G₀ v₀ G U) (j : ℕ) :
    ContinuousOn (curvatureSq G j) (openSlab T) := by
  have hg := isMetricOn (isOpen_openSlab T) h.solves.smooth h.solves.values
  refine continuousOn_finsetSum _ fun I _ => ?_
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (4+j) => X) ℝ (axis ∘ I)).continuous
    |>.comp_continuousOn (hg.smooth_curvatureJet j).continuousOn).pow 2

end Curvature.Einstein.EndWaves
