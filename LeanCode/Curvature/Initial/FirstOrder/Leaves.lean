import Curvature.Initial.FirstOrder.Budget

/-!
# The two leaf estimates and the component trace

For `st:fd067-1:graph-first-order`, the trace is chosen once per
Cartesian component, continuously at half order. All estimates
use that same trace on every slice of the closed interval.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial.FirstOrder
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Continuity (times box region dV area)
open SpatialBounds (partialLength)
open Sobolev (Hs)

abbrev Trace (b : ℝ) := C(times b,Hs.realSpace (1/2) 2 ℝ)

def traceCost (m : ℕ) (C K : ℝ) := (m:ℝ≥0∞) * (18 * componentCost C K)
def leafCost (K : ℝ) (P : ℝ≥0∞) := ENNReal.ofReal K * (8 * P)

variable {ι : Type*} [Fintype ι] {b C K : ℝ} {g : Field} {f dt : Label → ℝ}
    {T : ι → Ambient → ℝ} {u v : Ambient → ℝ}
    (h : GraphMeasures.Data b g f dt) (c : Components b g f T u v K)
    (hG : eLpNorm (partialLength g) 4 volume ≤ ENNReal.ofReal (Metric.metricCost C))

def Represents (b : ℝ) (f : Label → ℝ) (T : ι → Ambient → ℝ) (z : ι → Trace b) :=
  ∀ i, ∀ t : times b, ⇑(Hs.realPhysical (by norm_num) (z i t)) =ᵐ[volume]
    fun y => T i (Φ f (t,y))

def traceSize (z : ι → Trace b) : ℝ≥0∞ := ⨆ t : times b, ∑ i, ‖z i t‖ₑ

include h c hG in
theorem component_trace (he : energy b g f u v < ⊤) (i : ι) :
    ∃ z : Trace b,
      (∀ t : times b, ⇑(Hs.realPhysical (by norm_num) (z t)) =ᵐ[volume]
        fun y => T i (Φ f (t,y))) ∧
      ‖z‖ₑ ≤ 18 * componentCost C K * energy b g f u v := by
  have hc := pull_smooth h (c.smooth i)
  have hv := (values (C := C) h c i).1
  have hd := derivative_product h c hG i
  have hb := ENNReal.mul_lt_top (componentCost_finite C K) he
  have h₀ : MemLp (T i ∘ Φ f) 2 (product b) :=
    ⟨hc.continuousOn.aestronglyMeasurable (GraphMeasures.measurable_box b),hv.trans_lt hb⟩
  have h₁ : MemLp (ProductTrace.diff (T i ∘ Φ f)) 2 (product b) :=
    ⟨diff_measurable h.lower hc,hd.trans_lt (ENNReal.mul_lt_top (by norm_num) hb)⟩
  obtain ⟨z,hz,hn⟩ := traces h.lower hc h₀ h₁
  exact ⟨z,hz,hn.trans ((mul_le_mul_right (add_le_add hv hd) _).trans_eq (by ring))⟩

include h c hG in
theorem trace_bound (he : energy b g f u v < ⊤) :
    ∃ z : ι → Trace b, Represents b f T z ∧
      traceSize z ≤ traceCost (Fintype.card ι) C K * energy b g f u v := by
  choose z hz hn using component_trace h c hG he
  refine ⟨z,hz,iSup_le fun t => ?_⟩
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (enorm_le_iff_norm_le.mpr ((z i).norm_coe_le_norm t)).trans (hn i)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,traceCost,← mul_assoc]

include h c

theorem leaf_bound {p P : ℝ≥0∞} (hp : 1 ≤ p) {z : ι → Trace b}
    (hz : ∀ i, ∀ t : times b,
      eLpNorm (fun y => T i (Φ f (t,y))) p volume ≤ P * ‖z i t‖ₑ) :
    supLeaf b g f u p ≤ leafCost K P * traceSize z := by
  refine iSup₂_le fun s hs => ?_
  let t : times b := ⟨s,hs⟩
  let W (i : ι) (y : Plane) := ‖T i (Φ f (s,y))‖
  have hc (i : ι) : Continuous (W i) :=
    (Parabolic.Graph.slice_continuous (pull_smooth h (c.smooth i)).continuousOn hs).norm
  have hu (i : ι) : eLpNorm (W i) p (area g f s) ≤ 8 * P * ‖z i t‖ₑ := by
    refine (leaf_upper h hs hp (W i)).trans ?_
    unfold W
    rw [eLpNorm_norm,mul_assoc]
    exact mul_le_mul_right (hz i t) _
  have hx : ∀ᵐ y ∂area g f s, ‖u (Φ f (s,y))‖ ≤ K * ‖(∑ i, W i) y‖ := by
    refine .of_forall fun y => ?_
    have hm := maps b f (show (s,y) ∈ box b from ⟨hs,trivial⟩)
    rw [Real.norm_of_nonneg (c.nonneg _ hm),Finset.sum_apply,Real.norm_of_nonneg
      (Finset.sum_nonneg fun i _ => norm_nonneg _)]
    exact c.lower _ hm
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hx p).trans ?_
  rw [leafCost,mul_assoc]
  refine mul_le_mul_right ((eLpNorm_sum_le (s := Finset.univ) (fun i _ =>
    (hc i).aestronglyMeasurable) hp).trans
      ((Finset.sum_le_sum fun i _ => hu i).trans ?_)) _
  rw [← Finset.mul_sum]
  exact mul_le_mul_right (le_iSup (fun τ : times b => ∑ i, ‖z i τ‖ₑ) t) _

theorem leaf_pair {z : ι → Trace b} (hz : Represents b f T z) :
    supLeaf b g f u 2 ≤ leafCost K 1 * traceSize z ∧
    supLeaf b g f u 4 ≤ leafCost K planeCost * traceSize z := by
  constructor
  · exact leaf_bound h c (by norm_num) fun i t =>
      (leaf_norms (hz i t)).1.trans_eq (one_mul _).symm
  · exact leaf_bound h c (by norm_num) fun i t => (leaf_norms (hz i t)).2

end Curvature.Initial.FirstOrder
