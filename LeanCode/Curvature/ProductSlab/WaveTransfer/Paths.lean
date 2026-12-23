import Curvature.ProductSlab.WaveTransfer.Chart

/-!
# The Cauchy paths of the retained-phase half-waves

Step 3 in the proof of Proposition `st:homrestart:wave-transfer:maps`. For k in X let `Ak` be the
graph wave with the data `A(0)k` at time zero and the source `Rk`. The paths are complex linear and
bounded in k, on the smooth core they are the pairs `(Pf,TPf)` at every time, and the difference
from the homogeneous evolution of `A(0)k` is at most `C_Uα‖λk‖₂` in every cap norm.
-/

open Filter MeasureTheory Module Set TopologicalSpace Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Impulse (CapNorm SmoothPair halfWave spectralWeight)
open Optical.NormalizedPhase.Interval
open Restart.Completed (Graph HomOne)
open Strichartz.FixedFace (WaveData initial partial_time)
open Wave.Normal

variable {S : ℝ} {D : Data S} {Λ K ε M η : ℝ} {h : WaveData D Λ K ε M η} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [SeparableSpace X]

/-- The initial cap as a time of `[0,S]`. -/
abbrev zeroCap (D : Data S) : Icc (0:ℝ) S := ⟨0,left_mem_Icc.mpr D.pos.le⟩

local notation "i₀" => @zeroCap S D

namespace CoreData

variable (P : CoreData h X) {k : X} {f : Space → ℂ × ℂ}

theorem exists_path (k : X) : ∃ y : C(Icc (0:ℝ) S, Graph (chartWeight η)), y i₀ = P.A₀ k ∧
    WaveEquation h.chart.cut.whole (graphPosition D.pos.le y) (graphVelocity D.pos.le y)
      fun t => (P.R k t).value := (h.chart.graph_wave i₀ (P.R k) (P.A₀ k)).exists

/-- The graph wave with the data `A(0)k` and the source `Rk`. -/
def pathOf (k : X) : C(Icc (0:ℝ) S, Graph (chartWeight η)) := (P.exists_path k).choose

theorem pathOf_zero (k : X) : P.pathOf k i₀ = P.A₀ k := (P.exists_path k).choose_spec.1

theorem pathOf_equation (k : X) : WaveEquation h.chart.cut.whole
    (graphPosition D.pos.le (P.pathOf k)) (graphVelocity D.pos.le (P.pathOf k))
      fun t => (P.R k t).value := (P.exists_path k).choose_spec.2

theorem pathOf_combine (u v : X) (c : ℂ) :
    P.pathOf (u + c • v) = P.pathOf u + c • P.pathOf v := by
  have e := graph_combine (N := h.chart.cut.whole) (P.pathOf_equation u) (P.pathOf_equation v) c
  have hR : P.R (u + c • v) = P.R u + c • P.R v := by rw [map_add,map_smul]
  have hA : P.A₀ (u + c • v) = P.A₀ u + c • P.A₀ v := by rw [map_add,map_smul]
  rw [← hR] at e
  refine graph_unique (N := h.chart.cut.whole) (s := i₀) (P.pathOf_equation _) e ?_
  exact (P.pathOf_zero _).trans (hA.trans
    (congrArg₂ (fun a b => a + c • b) (P.pathOf_zero u) (P.pathOf_zero v)).symm)

/-- The paths are complex linear in k by uniqueness. -/
def pathLinear : X →ₗ[ℂ] C(Icc (0:ℝ) S, Graph (chartWeight η)) :=
  combinationMap P.pathOf P.pathOf_combine

/-- The norm `‖A(0)‖_{X→(*,0)}`. -/
def initialNorm : ℝ := intoCapNorm (h.chart.cap i₀) (P.A₀ : X →L[ℂ] Graph (chartWeight η))

theorem initialNorm_nonneg : 0 ≤ P.initialNorm := intoCapNorm_nonneg _ _

/-- The constant `M_A = C_U(‖A(0)‖_{X→(*,0)} + α)`. -/
def pathConstant : ℝ := cauchyConstant K * (P.initialNorm + P.α)

theorem pathConstant_nonneg : 0 ≤ P.pathConstant :=
  mul_nonneg h.chart.cauchy_nonneg (add_nonneg P.initialNorm_nonneg P.α_nonneg)

theorem pathOf_le (t : Icc (0:ℝ) S) (k : X) :
    h.chart.cap t (P.pathOf k t) ≤ P.pathConstant * ‖k‖ := by
  have h₁ := h.chart.cap_weighted h.weight_pos (P.pathOf_equation k) i₀ t
  refine h₁.trans ?_
  rw [pathConstant,mul_assoc,add_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) h.chart.cauchy_nonneg
  · exact (congrArg (h.chart.cap i₀) (P.pathOf_zero k)).trans_le (intoCapNorm_le
      (one_le_capEquivalence _ _ _) (h.chart.cap_equiv i₀)
        (P.A₀ : X →L[ℂ] Graph (chartWeight η)) k)
  · exact (P.R_le k).trans (mul_le_mul_of_nonneg_left (P.weight_le_norm k) P.α_nonneg)

/-- The bounded extension `Ak = (Pk,TPk)` of the Cauchy paths to X. -/
def path : X →L[ℂ] C(Icc (0:ℝ) S, Graph (chartWeight η)) :=
  P.pathLinear.mkContinuous (capEquivalence D D.full Λ * P.pathConstant) fun k => by
    have hM := zero_le_one.trans (one_le_capEquivalence D D.full Λ)
    refine (ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg hM P.pathConstant_nonneg)
      (norm_nonneg k))).mpr fun t => ?_
    rw [mul_assoc]
    exact ((h.chart.cap_equiv t).norm_le (one_le_capEquivalence _ _ _) _).trans
      (mul_le_mul_of_nonneg_left (P.pathOf_le t k) hM)

theorem path_zero (k : X) : P.path k i₀ = P.A₀ k := P.pathOf_zero k

/-- The velocity is the weak normal derivative of the position and `□Pk = Rk` on the open slab. -/
theorem path_equation (k : X) : WaveEquation h.chart.cut.whole
    (graphPosition D.pos.le (P.path k)) (graphVelocity D.pos.le (P.path k))
      fun t => (P.R k t).value := P.pathOf_equation k

theorem path_le (t : Icc (0:ℝ) S) (k : X) :
    h.chart.cap t (P.path k t) ≤ P.pathConstant * ‖k‖ := P.pathOf_le t k

/-- The comparison `‖(A(t) - U(t,0)A(0))k‖_{*,t} ≤ C_Uα‖λk‖₂` at every cap. -/
theorem path_compare (t : Icc (0:ℝ) S) (k : X) :
    h.chart.cap t (P.path k t - h.chart.graphEvolution t i₀ (P.A₀ k)) ≤
      cauchyConstant K * P.α * (spectralWeight (P.spectral k)).toReal := by
  have h₁ := h.chart.cap_compare h.weight_pos (P.path_equation k) i₀ t
  rw [mul_assoc]
  exact (congrArg (fun z => h.chart.cap t (P.path k t - h.chart.graphEvolution t i₀ z))
    (P.path_zero k)).symm.trans_le (h₁.trans
      (mul_le_mul_of_nonneg_left (P.R_le k) h.chart.cauchy_nonneg))

/-- On the core the path is the classical pair `(Pf,TPf)` at every time, including both caps. -/
theorem path_core (hf : SmoothPair f) (he : P.spectral k =ᵐ[volume] f) (t : Icc (0:ℝ) S) :
    ((Graph.position (P.path k t)).value : Space → ℂ) =ᵐ[volume]
        (fun x => halfWave D.phaseAt f (t,x)) ∧
      ((Graph.velocity (P.path k t)).value : Space → ℂ) =ᵐ[volume]
        fun x => h.chart.cut.whole.vel (halfWave D.phaseAt f) (t,x) := by
  have hU := halfWave_contDiffOn (h := h) hf
  obtain ⟨i₁,i₂⟩ := P.core_initial k f hf he
  have i₃ : ((Graph.velocity (P.A₀ k)).value : Space → ℂ) =ᵐ[volume]
      fun x => h.chart.cut.whole.vel (halfWave D.phaseAt f) (0,x) :=
    i₂.trans (.of_forall fun x => partial_time hU h.chart.cut (initial D.toFramed,x))
  refine classical_pair (P.path_equation k) hU (P.R_core hf he) i₀ ?_ ?_ t
  · exact (EventuallyEq.of_eq (congrArg (fun z : Graph (chartWeight η) =>
      ((Graph.position z).value : Space → ℂ)) (P.path_zero k))).trans i₁
  · exact (EventuallyEq.of_eq (congrArg (fun z : Graph (chartWeight η) =>
      ((Graph.velocity z).value : Space → ℂ)) (P.path_zero k))).trans i₃

end CoreData
end Curvature.ProductSlab
