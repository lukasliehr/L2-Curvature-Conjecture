import Curvature.Initial.RowDecomposition.Polynomial

/-!
# Admissibility of one separated term

The numerical bounds on the two fields are only used to justify
absolute integration. The sharp estimate will use the bulk or trace
alternative of the same term.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.RowDecomposition
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open StructuredSymbol (Pair)
open Rows (Side Kind Low High)
open Rows.Side Rows.Kind
open Sobolev (classicalGradient axis)
open RowFields (weight factor low high scaled frozen increment side symbol)
open CapIncrements (evaluate)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

open CompactPair (Domain Admissible)

variable {P : Pair} {C : ℝ} {f g : FieldFn} {Q : Rows.Value}
    (h : Term P C f g) (hq : Rows.Polynomial Q) (hn : CapTests.NormalHessian P.G P.C₁)

include h hq in
theorem Term.measurable :
    Measurable (fun t : Domain => coefficient P Q f g t.1 t.2.1 t.2.2) := by
  have hf : Measurable (fun t : Domain => f t.2.1 t.1) :=
    h.first.measurable.comp (measurable_fst.prodMk measurable_snd.fst)
  have hg : Measurable (fun t : Domain => g t.2.2 t.1) :=
    h.second.measurable.comp (measurable_fst.prodMk measurable_snd.snd)
  exact ((measurable_const.mul (q_measurable P hq)).mul hf).mul hg

include h in
theorem Term.zero (Q : Rows.Value) (w z : Sphere) {x : Ambient} (hx : P.G.R₀ < ‖x‖) :
    coefficient P Q f g x w z = 0 := by
  rw [coefficient,mul_assoc _ (f w x),h.support w z x hx,mul_zero]

include h hq hn in
theorem Term.admissible : Admissible P (coefficient P Q f g) := by
  let K := qBound hq P.caps.c P.C₁ P.c₀ P.c₁ P.c₂
  have hk : 0 ≤ K := zero_le_one.trans (qBound_one ..)
  obtain ⟨A,ha,hA⟩ := h.first.bound
  obtain ⟨B,hb,hB⟩ := h.second.bound
  let L := ‖(P.d : ℂ)⁻¹ ^ 2‖ * K * A * B
  let S := closedBall (0:Ambient) P.G.R₀
  let v : Ambient → ℝ := S.indicator (fun _ => L)
  have hi : MemLp v 1 P.G.volumeG :=
    memLp_indicator_const _ measurableSet_closedBall L (.inr (isCompact_closedBall _ _).measure_lt_top.ne)
  refine ⟨(h.measurable hq).indicator (CompactPair.measurable_region P),_,hi.2,
    fun w hw z hz => eLpNorm_mono fun x => ?_⟩
  by_cases hx : x ∈ S
  · rw [show v x = L from indicator_of_mem hx _,Real.norm_of_nonneg
      (show 0 ≤ L by unfold L; positivity),coefficient,norm_mul,norm_mul,norm_mul]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (q_le P hq hn hw hz x)
      (norm_nonneg _)) (hA (x,w)) (norm_nonneg _) (by positivity)) (hB (x,z))
      (norm_nonneg _) (by positivity)
  rw [h.zero Q w z (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hx)),norm_zero]
  exact norm_nonneg _

end Curvature.Initial.RowDecomposition
