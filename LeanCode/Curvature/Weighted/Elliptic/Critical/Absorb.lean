import Curvature.Weighted.Elliptic.Critical.Exhaust
import Curvature.Weighted.Elliptic.FilledInverse
import Curvature.Weighted.Elliptic.Energy
import Curvature.Green.Capacity.Chain.Constants

/-!
# Absorption of the exterior error

Step 4 of Theorem 16.25. We may cancel the estimated norm only
for a single truncated function, whose full weighted norm is already
finite. No division by a data norm or a lower bound for it is needed.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic
open Harmonic (metricMatrix volumeMeasure)
open Harmonic.Buffered (symbols)
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}

namespace Critical

theorem absorb {Y K J a : ℝ≥0∞} (hy : Y < ⊤)
    (ha : 7*a ≤ 1/2) (hb : Y ≤ 7 * (K + (a*Y+J))) : Y ≤ 14 * (K+J) := by
  have hc : 2 * (7*a) ≤ 1 := by
    rw [mul_comm]
    exact (ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inr (by simp))).mp ha
  apply ENNReal.le_of_add_le_add_left hy.ne
  rw [← two_mul]
  refine (mul_le_mul_right hb _).trans ?_
  calc
    _ = 2 * (7*a) * Y + 14 * (K+J) := by ring
    _ ≤ _ := add_le_add (mul_le_of_le_one_left zero_le hc) le_rfl

theorem split (f : X → ℝ) (R : ℝ) :
    eLpNorm f 2 volume ≤ eLpNorm f 2 (volume.restrict (Metric.closedBall (0:X) (2*R))) +
      eLpNorm f 2 (vol (exterior (2*R))) := by
  let U := fun b : Bool => if b then Metric.closedBall (0:X) (2*R)
    else (exterior (2*R) : Set X)
  have he : ⋃ b, U b = univ := by
    refine iUnion_eq_univ_iff.mpr fun x => ?_
    rcases le_or_gt ‖x‖ (2*R) with hx|hx
    · refine ⟨true,?_⟩
      change x ∈ Metric.closedBall (0:X) (2*R)
      rwa [Metric.mem_closedBall,dist_zero_right]
    · exact ⟨false,hx⟩
  have h := Green.Capacity.finite_union_two volume U f
  rw [he,Measure.restrict_univ,Fintype.sum_bool] at h
  exact h

end Critical

namespace AtlasData
variable [MeasurableSpace M] [BorelSpace M]
    (A : AtlasData hg) (i : Fin A.ne) {V : M → ℝ} {R : ℝ} {z : X → ℝ}

theorem radius_exists (hV : A.Potential V) :
    ∃ R : ℝ, A.R₀ ≤ R ∧ 7 * A.error V R ≤ 1/2 := by
  have ht := ENNReal.Tendsto.const_mul (a := 7) (A.error_tendsto hV.weighted)
    (.inr (by norm_num))
  rw [mul_zero] at ht
  exact ((eventually_ge_atTop A.R₀).and
    (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ≥0∞) < 1/2)))).exists.imp
      fun _ h => ⟨h.1,h.2.le⟩

theorem endJ_measurable (hV : A.Potential V) (hR : A.R₀ ≤ R)
    (hz : LocalSobolev ⊤ 2 z) :
    AEStronglyMeasurable (fun x => weight x * A.endJ i V z x) (vol (exterior (2*R))) := by
  have he : target (A.ends i) = exterior A.R₀ := TopologicalSpace.Opens.ext (A.end_target i)
  have hm := Operator.chart_metric hg (A.end_atlas i)
  have hv := (Operator.local_square_iff hg).mp (A.source_local hV.weighted).1 _ (A.end_atlas i)
  have hs : exterior (2*R) ≤ target (A.ends i) := A.outer_target i hR
  unfold endJ
  rw [← he]
  exact weight_smooth.continuous.aestronglyMeasurable.mul
    (((hm.operator_local hv (hz.restrict le_top)).restrict hs).aestronglyMeasurable)

theorem exterior_split (hV : A.Potential V) (hR : A.R₀ ≤ R)
    (hz : MemWeighted ⊤ 2 (-1/2) z) :
    eLpNorm (weight • Euclidean.laplace z) 2 (vol (exterior (2*R))) ≤
      A.error V R * ellipticNorm 2 (-1/2) z +
      eLpNorm (fun x => weight x * A.endJ i V z x) 2 (vol (exterior (2*R))) := by
  let μ := vol (exterior (2*R))
  let p := fun x => weight x * A.endJ i V z x
  let f := weight • Euclidean.laplace z
  have hp := A.endJ_measurable i hV hR hz.1
  have hf : AEStronglyMeasurable f μ := (Euclidean.laplace_mem hz).1.restrict
  have ht := eLpNorm_sub_le (hp.add hf) hp (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hh : p + f = (fun x => weight x * (A.endJ i V z x + Euclidean.laplace z x)) :=
    funext fun x => (mul_add _ _ _).symm
  change eLpNorm (p + f - p) 2 μ ≤ eLpNorm (p+f) 2 μ + eLpNorm p 2 μ at ht
  rw [add_sub_cancel_left,hh] at ht
  exact ht.trans (add_le_add (A.filled_error i hV.weighted hR hz) le_rfl)

theorem absorb_end (hV : A.Potential V) (hR : A.R₀ ≤ R)
    (ha : 7 * A.error V R ≤ 1/2) (hz : MemWeighted ⊤ 2 (-1/2) z) :
    ellipticNorm 2 (-1/2) z ≤ 14 *
      (eLpNorm (weight • Euclidean.laplace z) 2 (volume.restrict (Metric.closedBall (0:X) (2*R))) +
        eLpNorm (fun x => weight x * A.endJ i V z x) 2 (vol (exterior (2*R)))) :=
  Critical.absorb (mem_elliptic_iff.mp hz).2 ha ((Euclidean.estimate hz).trans
    (mul_le_mul_right ((Critical.split _ _).trans
      (add_le_add le_rfl (A.exterior_split i hV hR hz))) _))

end AtlasData
end Curvature.Weighted.Elliptic
