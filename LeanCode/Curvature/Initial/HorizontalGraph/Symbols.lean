import Curvature.Initial.HorizontalGraph.Fields
import Curvature.Initial.Continuity.Rotation.Orders

/-!
# Cartesian connection coefficients on every closed slice

For `st:fd062-2:products`, the orthogonal change of axes preserves
the square sum over the three ordered derivatives of the metric.
Use that comparison for the original Cartesian Christoffel array,
retaining the ambient frame used to represent tensors.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.HorizontalGraph
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ slope metric horizontal)
open RicciCoordinates (Mat form)
open Sobolev (axis)
open Local (rotate)
open Continuity (times box)
open ForcedStrip (Phase)
open HorizontalCalculus (Coeff LeafData symbols)
open StripParabolic.Transport (position)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

open SpatialBounds (partialLength)
open ForcedStrip (Low)
open FirstOrder.Metric (G G_norm G_compact G_smooth metricCost metricCost_nonneg)

theorem rotated {Q : Mat 3} (hQ : Qᵀ * Q = 1) {g : Field} (hg : ContDiff ℝ ∞ g) (x : Ambient) :
    partialLength (rotate Q g) x = partialLength g (euclideanOperator Q x) := by
  simp only [partialLength,RicciCoordinates.grad,RicciCoordinates.part,
    Continuity.Rotation.derivative Q hg,Continuity.Rotation.conjugate_norm hQ]
  change √(∑ i, ‖fderiv ℝ g (euclideanOperator Q x) (euclideanOperator Q (axis i))‖^2) = _
  rw [Continuity.Rotation.matrix_sum hQ]
  rfl

variable {C ε : ℝ}

theorem length_le {g k : Field} (h : Continuity.Prepared C ε g k) (x : Ambient) :
    Low.symbolLength g x ≤ 54 * partialLength g x := by
  have hh (i : Fin 3 × Fin 3 × Fin 3) : |Low.symbols g x i| ≤ 9 * partialLength g x := by
    refine (ConnectionTrace.Γ_bound g x (h.positive x) (fun v => (h.bounds x v).1)
      i.1 i.2.1 i.2.2).trans_eq ?_
    unfold partialLength
    norm_num
  have hp : 0 ≤ partialLength g x := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [Low.symbolLength,EuclideanSpace.real_norm_sq_eq]
  refine le_trans (b := ∑ _ : Fin 3 × Fin 3 × Fin 3, (9*partialLength g x)^2)
    (Finset.sum_le_sum fun i _ => ?_) ?_
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hh _) 2
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat]
  nlinarith only [sq_nonneg (partialLength g x)]

theorem symbols_smooth {g k : Field} (h : Continuity.Prepared C ε g k) :
    ContDiff ℝ ∞ (Low.symbols g) := by
  have ht := (Local.of_radius h.toData).patch
  have hc := contDiffOn_univ.mp ht.chart.smooth_christoffel
  refine (contDiff_piLp 2).mpr ?_
  rintro ⟨i,j,l⟩
  have he (x : Ambient) : Low.symbols g x (i,j,l) =
      Chart.christoffel (RicciCoordinates.field g) x (axis j) (axis l) i :=
    RicciCoordinates.Γ_chart ht.metric₂ h.metric.contDiffOn (mem_univ x) i j l
  simp_rw [he]
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
    ((hc.clm_apply contDiff_const).clm_apply contDiff_const)

variable {d : ℝ} {g k : Field} {F : Phase} {w : Sphere} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate (F.Q w) g) (rotate (F.Q w) k) S}
    (H : TrialPrefix C ε g k (F.Q w) u 2 d) (he : EqOn (F.f w) u.solution.f (box 2))

variable {s : ℝ} (ht : s ∈ times 2)
include H he ht

theorem symbol_bound (y : Plane) :
    ‖symbols g F w s y‖ ≤ 54 * ‖partialLength (rotate (F.Q w) g) (Φ u.solution.f (s,y))‖ := by
  rw [symbols,Real.norm_of_nonneg (show 0 ≤ Low.symbolLength g (F.X w (s,y)) from norm_nonneg _),position he (show (s,y) ∈ box 2 from ⟨ht,trivial⟩),
    Real.norm_of_nonneg (show 0 ≤ partialLength (rotate (F.Q w) g) (Φ u.solution.f (s,y)) from Real.sqrt_nonneg _),
    rotated (F.orthogonal w) H.prepared.metric]
  exact length_le H.prepared _

theorem symbol_lp {p : ℝ≥0∞} (hp : p = 2 ∨ p = 4) :
    eLpNorm (symbols g F w s) p volume ≤ ENNReal.ofReal (54 * metricCost C * ε) := by
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := symbols g F w s)
    (g := fun y => partialLength (rotate (F.Q w) g) (Φ u.solution.f (s,y)))
    (.of_forall (symbol_bound H he ht)) p).trans ?_
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 54),
    ENNReal.ofReal_mul (metricCost_nonneg _)]
  exact mul_le_mul_right (PrefixTilt.metric_trace H.toNormalizedPrefix hp ht) _

theorem symbol_top : MemLp (symbols g F w s) ⊤ volume := by
  have ha := (G_compact H.compact).exists_bound_of_continuous (G_smooth H.measures.metric).continuous
  obtain ⟨B,hB⟩ := ha
  have hm : Continuous (symbols g F w s) :=
    (symbols_smooth H.prepared).continuous.norm.comp (F.chart w ht).1.continuous
  refine memLp_top_of_bound hm.aestronglyMeasurable (54 * B) (.of_forall fun y => ?_)
  refine (symbol_bound H he ht y).trans ?_
  rw [← G_norm,Real.norm_of_nonneg (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hB _) (by norm_num)

end Curvature.Initial.HorizontalGraph
