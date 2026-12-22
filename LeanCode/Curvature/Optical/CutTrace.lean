import Curvature.Optical.CutTrace.Bulk
import Curvature.Optical.CutTrace.Transfer
import Curvature.Optical.CutTrace.Real

/-!
# Weak curvature traces by integration of the rotation form

Proposition `st:a16-null-curvature:trace`, including
`st:a16-null-curvature:bound`. The control constant is chosen before
the optical data. It is independent of the duration and of the heat
profiles. Each classical distribution is realized in the real Sobolev
space with exactly its stated scalar or Euclidean list norm.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.CutTrace

open Sharp (X time slab)
open Sobolev (Hs)
open Sobolev.VectorDistribution (realInjection L1Loc)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s K η t : ℝ} {H : Hodge.Setting s E M} {P : Planar.Geometry K s}

theorem frameDerivative_eq (H : Hodge.Setting s E M) (t : ℝ) (x : X) :
    frameDerivative H t x = √(∑ i, ∑ j, ∑ k : Fin 2,
      |fderiv ℝ (fun y => entry H i j (t,y)) x (Sobolev.axis k)| ^ 2) := by
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [← Initial.EntireGraph.norm_gradient,Sobolev.gradient_norm_sq]
  exact Finset.sum_congr rfl fun k _ => rfl

theorem listSize_le_sum {ι : Type*} [Fintype ι] (a : ℝ) (f : ι → X → ℝ) :
    listSize a f ≤ ∑ i, size a (f i) := by
  refine (ENNReal.rpow_le_rpow (Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun i => size a (f i)) (fun _ _ => bot_le))
    (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
  rw [← ENNReal.rpow_natCast_mul]
  norm_num

def signalCost (K : ℝ) := |rhoCost K| + |sigmaCost K| + |betaCost K|

theorem signalCost_nonneg (K : ℝ) : 0 ≤ signalCost K := by
  unfold signalCost
  positivity

def constant (K : ℝ) :=
  6 * signalCost K + |bulkCost K| + (|gaussCost K| + |weightedCost K|) + 1

theorem constant_pos (K : ℝ) : 0 < constant K := by
  have := signalCost_nonneg K
  unfold constant
  positivity

abbrev Signal := EuclideanSpace ℝ (Fin 6)

def signalList (H : Hodge.Setting s E M) (t : ℝ) (x : X) : Signal :=
  WithLp.toLp 2 (signal H (t,x))

/-- The compact-test distribution equals that of a real H^(-1/2) class. -/
def Represents (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (f : X → V) (b : ℝ≥0∞) : Prop :=
  ∃ (hf : LocallyIntegrable f volume) (u : Hs.realSpace (-(1/2)) 2 V),
    realInjection _ u = L1Loc.injection (L1Loc.ofFunction ℝ hf) ∧ ‖u‖ₑ = b

def Distributions (H : Hodge.Setting s E M) : Prop :=
  ∀ t ∈ Icc 0 s, Represents Signal (signalList H t) (signalSize H t) ∧
    Represents ℝ (fun x => gauss H (t,x)) (size (-(1/2)) (fun x => gauss H (t,x))) ∧
    Represents ℝ (fun x => weightedGauss H (t,x))
      (size (-(1/2)) (fun x => weightedGauss H (t,x)))

namespace Assumptions

variable (h : Assumptions H P η)
include h

theorem signal_bound (ht : t ∈ Icc 0 s) (i : Fin 6) :
    Weak (-(1/2)) (fun x => signal H (t,x) i) (signalCost K * η) := by
  have h₁ : rhoCost K ≤ signalCost K := by
    unfold signalCost
    exact (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans
      (le_add_of_nonneg_right (abs_nonneg _)))
  have h₂ : sigmaCost K ≤ signalCost K := by
    unfold signalCost
    exact (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans
      (le_add_of_nonneg_right (abs_nonneg _)))
  have h₃ : betaCost K ≤ signalCost K :=
    (le_abs_self _).trans (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  have r := rows H
  fin_cases i
  · exact (h.rho_bound r ht).mono (mul_le_mul_of_nonneg_right h₁ h.eta.1)
  · exact (h.sigma_bound r ht).mono (mul_le_mul_of_nonneg_right h₂ h.eta.1)
  · exact (h.beta_bound r ht 0).mono (mul_le_mul_of_nonneg_right h₃ h.eta.1)
  · exact (h.beta_bound r ht 1).mono (mul_le_mul_of_nonneg_right h₃ h.eta.1)
  · exact (h.betaBar_bound r ht 0).mono (mul_le_mul_of_nonneg_right h₃ h.eta.1)
  · exact (h.betaBar_bound r ht 1).mono (mul_le_mul_of_nonneg_right h₃ h.eta.1)

theorem distributions : Distributions H := by
  intro t ht
  exact ⟨realizes_list (f := fun i x => signal H (t,x) i)
    (fun i => (h.signal_bound ht i).continuous)
    (fun i => (h.signal_bound ht i).size_le.trans_lt ENNReal.ofReal_lt_top),
    (h.gauss_bound ht).realizes,(h.weighted_bound ht).realizes⟩

theorem signal_size (ht : t ∈ Icc 0 s) :
    signalSize H t ≤ ENNReal.ofReal (6 * signalCost K * η) := by
  refine (listSize_le_sum _ _).trans ((Finset.sum_le_sum
    (fun i _ => (h.signal_bound ht i).size_le)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6)]
  norm_num

set_option maxHeartbeats 700000 in
theorem estimate : Conclusion H (constant K * η) := by
  have hη := h.eta.1
  have hc := signalCost_nonneg K
  refine ⟨fun _ ht i => (h.signal_bound ht i).size_le.trans_lt ENNReal.ofReal_lt_top,
    fun _ ht => (h.gauss_bound ht).size_le.trans_lt ENNReal.ofReal_lt_top,
    fun _ ht => (h.weighted_bound ht).size_le.trans_lt ENNReal.ofReal_lt_top,?_⟩
  have hb := (h.gauss_bulk (rows H)).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_abs_self _) hη))
  have hg (t) (ht : t ∈ Icc 0 s) := (h.gauss_bound ht).size_le.trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) hη))
  have hw (t) (ht : t ∈ Icc 0 s) := (h.weighted_bound ht).size_le.trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) hη))
  refine (add_le_add (add_le_add (iSup₂_le fun t ht => h.signal_size (t := t) ht) hb)
    (iSup₂_le fun t ht => add_le_add (hg t ht) (hw t ht))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by unfold constant; linarith only [hη])

end Assumptions

theorem weak_curvature_traces (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
      {s η : ℝ} (H : Hodge.Setting s E M) (P : Planar.Geometry K s),
      Assumptions H P η → Distributions H ∧ Conclusion H (C*η) :=
  ⟨constant K,constant_pos K,fun _ _ h => ⟨h.distributions,h.estimate⟩⟩

end Curvature.Optical.CutTrace
