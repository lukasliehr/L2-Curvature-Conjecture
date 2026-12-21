import Curvature.Weighted.Elliptic.Connection
import Curvature.Weighted.EllipticNorms

/-!
# Weighted products in the scalar Laplacian

For `st:weighted-elliptic-b:filled-inverse` and Step 6 of
`sc:weighted-elliptic:scalar-critical`, separate the two controlled
ordered derivatives from their scalar coefficients. The same
inequalities apply on every measurable portion of the exterior.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

open Harmonic.Buffered (symbols)
open Harmonic (metricMatrix)
open Sobolev (S₃)

namespace Ordered

def first (z : X → ℝ) (x : X) := weight x * ‖gradient ⊤ z x‖
def second (z : X → ℝ) (x : X) := weight x * ‖hessian ⊤ z x‖

def sixCost := ENNReal.ofReal ((1+√2)*S₃)

theorem sixCost_finite : sixCost < ⊤ := ENNReal.ofReal_lt_top

variable {z : X → ℝ} (hz : MemWeighted ⊤ 2 (-1/2) z)
include hz

theorem first_measurable : AEStronglyMeasurable (first z) volume :=
  weight_smooth.continuous.aestronglyMeasurable.mul (mem_central.mp hz).2.2.1.1.norm

theorem second_measurable : AEStronglyMeasurable (second z) volume := by
  have he : second z = fun x => ‖(weight • hessian ⊤ z) x‖ := by
    funext x; rw [second,Pi.smul_apply',norm_smul,Real.norm_of_nonneg (weight_pos x).le]
  rw [he]
  exact (mem_central.mp hz).2.2.2.1.norm

theorem first_bound :
    eLpNorm (first z) 6 volume ≤ sixCost * weightedNorm ⊤ 2 (-1/2) z := by
  refine Eq.trans_le (eLpNorm_congr_norm_ae ?_) hz.metric_six.2
  filter_upwards with x
  rw [first,Real.norm_of_nonneg (mul_nonneg (weight_pos _).le (norm_nonneg _)),
    norm_smul,Real.norm_of_nonneg (weight_pos _).le,gradient_eq_ordered]

omit hz in
theorem second_bound :
    eLpNorm (second z) 2 volume ≤ ellipticNorm 2 (-1/2) z := by
  have he : second z = fun x => ‖(weight • hessian ⊤ z) x‖ := by
    funext x; rw [second,Pi.smul_apply',norm_smul,Real.norm_of_nonneg (weight_pos x).le]
  rw [he,eLpNorm_norm]
  apply le_of_sq_eNorm
  rw [central_sq]
  exact le_add_self

theorem second_multi :
    eLpNorm (second z) 2 volume ≤ ENNReal.ofReal (√2) * weightedNorm ⊤ 2 (-1/2) z := by
  have he := (ordered_weight_comparison hz.1 (-1/2)).2
  refine le_trans second_bound ?_
  simpa [Nat.factorial] using he

theorem pair {Ω : Region} {s : X → ℝ} (hs : AEStronglyMeasurable s (vol Ω)) :
    eLpNorm (s * first z) 2 (vol Ω) ≤ eLpNorm s 3 (vol Ω) *
      (sixCost * weightedNorm ⊤ 2 (-1/2) z) := by
  haveI : ENNReal.HolderTriple 3 6 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  refine le_trans ?_ (mul_le_mul_right ((eLpNorm_mono_measure _
    (Measure.restrict_le_self (s := (Ω : Set X)))).trans (first_bound hz)) _)
  refine (eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (p := 3) (q := 6) (r := 2) hs
    ((first_measurable hz).restrict) (fun u v : ℝ => u*v) 1 ?_).trans_eq ?_
  · filter_upwards with x; simp [norm_mul]
  · simp

end Ordered

namespace AtlasData
local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    (A : AtlasData hg) (q : A.Index)

theorem symbols_norm_continuous : ContinuousOn
    (fun x => ‖symbols (metricMatrix (A.chart q) g) x‖) (A.chart q).target := by
  have h := continuousOn_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
    continuousOn_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) =>
      continuousOn_finsetSum Finset.univ fun k (_ : k ∈ Finset.univ) =>
        (A.gamma_smooth q k i j).continuousOn.pow 2
  refine h.sqrt.congr fun x _ => ?_
  rw [← Real.sqrt_sq (norm_nonneg _),Harmonic.Buffered.array_sq]
  rfl

theorem laplace_chart {Ω : Region} (hs : (Ω : Set X) ⊆ (A.chart q).target)
    {z : X → ℝ} (hz : MemWeighted ⊤ 2 (-1/2) z) :
    eLpNorm (fun x => weight x * Geometric.laplace ⊤ (metricMatrix (A.chart q) g) z x)
      2 (vol Ω) ≤ ENNReal.ofReal (√3*A.Λ) *
        (ENNReal.ofReal (√2) * weightedNorm ⊤ 2 (-1/2) z +
         eLpNorm (symbols (metricMatrix (A.chart q) g)) 3 (vol Ω) *
           (Ordered.sixCost * weightedNorm ⊤ 2 (-1/2) z)) := by
  let G := metricMatrix (A.chart q) g
  let s := fun x => ‖symbols G x‖
  have hm : AEStronglyMeasurable s (vol Ω) :=
    ((A.symbols_norm_continuous q).mono hs).aestronglyMeasurable Ω.isOpen.measurableSet
  have ht := Ordered.pair hz hm
  rw [show eLpNorm s 3 (vol Ω) = _ from eLpNorm_norm (symbols G)] at ht
  have he : ∀ᵐ x ∂vol Ω, ‖weight x * Geometric.laplace ⊤ G z x‖ ≤
      √3*A.Λ * ‖(Ordered.second z + s * Ordered.first z) x‖ := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hw := weight_pos x
    have hb := laplace_bound ⊤ G z x (A.inverse_norm q (hs hx))
    rw [norm_mul,Real.norm_of_nonneg hw.le,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left hb hw.le).trans_eq ?_
    simp only [Pi.add_apply,Pi.mul_apply,Ordered.first,Ordered.second,s]
    rw [Real.norm_of_nonneg (by positivity)]
    ring
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul he 2).trans (mul_le_mul_right ?_ _)
  refine (eLpNorm_add_le (Ordered.second_measurable hz).restrict
    (hm.mul (Ordered.first_measurable hz).restrict) (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans ?_
  exact add_le_add ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    (Ordered.second_multi hz)) ht

end AtlasData
end Curvature.Weighted.Elliptic
