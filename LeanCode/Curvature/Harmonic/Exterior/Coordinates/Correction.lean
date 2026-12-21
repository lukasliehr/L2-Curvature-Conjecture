import Curvature.Harmonic.Exterior.Coordinates.Weighted
import Curvature.Weighted.GeometricOps.Laplace

/-!
# The scalar equation for the anchored correction

For `st:a3-harmonic-end:coordinates` choose a single radius for the
filled metric and all three columns. The classical divergence vanishes
pointwise. The geometric operator formed with weak derivatives therefore
vanishes almost everywhere for Lebesgue measure.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorCoordinates

open Weighted
open RicciCoordinates (Mat laplace part)
open MetricChange (jac)
open FilledMetric (fill)

structure Correction (G : X → Mat 3) (L : ℝ) (v : X → X) : Prop where
  large : 4 ≤ L
  smooth : ContDiff ℝ ∞ v
  origin : v 0 = 0
  derivative : Anchored.MemA (jac v)
  small : ∀ x, ‖jac v x‖ ≤ 1/4
  regular : ContDiff ℝ ∞ (fill G L)
  positive : ∀ x, (fill G L x).PosDef
  bounds : ∀ x, TensorChange.Comparable (fill G L x) (1/2) (3/2)
  weighted : Anchored.MemA (fill G L - 1)
  equation : ∀ i : Fin 3, ∀ x, laplace (fill G L) (fun z => z i + v z i) x = 0

variable {G : X → Mat 3} {L : ℝ} {v : X → X}

theorem correction_exists (hG : ContDiffOn ℝ ∞ G (exterior 1))
    (hpos : ∀ x ∈ exterior 1, (G x).PosDef)
    (hm : MemWeighted (exterior 1) 2 (-1/2) (G-1)) :
    ∃ (L : ℝ) (v : X → X), Correction G L v := by
  obtain ⟨L,hL,hf,hq,hp,_,he,hg,hw,ht⟩ :=
    FilledMetric.small_fill hG hpos hm Anchored.τ_pos
  have hs (x) : (FilledMetric.density G L x).IsSymm :=
    Finish.density_symmetric (Matrix.isHermitian_iff_isSymm.mp (hp x).isHermitian)
  obtain ⟨v,hv,hz,hu,hb,hd,_⟩ := Anchored.correction hq hs hw
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top ht).trans_eq
      (ENNReal.toReal_ofReal Anchored.τ_pos.le))
  refine ⟨L,v,by exact_mod_cast hL,hv,hz,hu,hb,hf,hp,he,hg,fun i x => ?_⟩
  rw [laplace]
  exact mul_eq_zero_of_right _ (hd i x)

namespace Correction

variable (h : Correction G L v)

include h

theorem metric : Geometric.Metric ⊤ (fill G L) :=
  ⟨h.regular.contDiffOn,fun x _ => h.positive x⟩

private theorem smooth_component (i : Fin 3) :
    ContDiffOn ℝ 2 (fun z : X => z i + v z i) (⊤ : Region) := by
  have hu : ContDiff ℝ ∞ (fun z : X => z i + v z i) :=
    (EuclideanSpace.proj i : X →L[ℝ] ℝ).contDiff.add
      ((EuclideanSpace.proj i : X →L[ℝ] ℝ).contDiff.comp h.smooth)
  exact (hu.of_le (by simpa using ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffOn

/-- The Christoffel formula for the smooth representative holds everywhere. -/
theorem classical_equation (i : Fin 3) (x : X) :
    let u := fun z : X => z i + v z i
    let g := fill G L
    (∑ a, ∑ b, (g x)⁻¹ a b * (part a (part b u) x -
      ∑ k, RicciCoordinates.Γ g k a b x * part k u x)) = 0 := by
  intro u g
  have hx : x ∈ (⊤ : Region) := trivial
  rw [← h.equation i x,h.metric.one.laplace_formula hx (h.smooth_component i)]
  simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  refine congrArg (_ - ·) ?_
  trans ∑ a, ∑ k, ∑ b, (g x)⁻¹ a b * (RicciCoordinates.Γ g k a b x * part k u x)
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← h.metric.one.contraction hx]
  simp only [Finset.sum_mul,mul_assoc]
  rfl

theorem weak_equation (i : Fin 3) :
    Geometric.laplace ⊤ (fill G L) (fun z => z i + v z i) =ᵐ[volume] 0 := by
  have he := h.metric.laplace_classical (h.smooth_component i)
  rw [vol_top] at he
  exact he.trans (Eventually.of_forall (h.equation i))

/-- The equation on the unfilled end, using agreement on a neighbourhood. -/
theorem exterior_equation (i : Fin 3) {x : X} (hx : x ∈ exterior (2*L)) :
    laplace G (fun z => z i + v z i) x = 0 := by
  have he : G =ᶠ[𝓝 x] fill G L :=
    ((exterior (2*L)).isOpen.eventually_mem hx).mono fun _ hy =>
      (FilledMetric.on_exterior G (by linarith [h.large] : 0 < L) hy).symm
  rw [← h.equation i x]
  unfold laplace
  rw [RicciCoordinates.density,RicciCoordinates.density,he.eq_of_nhds]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun a _ => ?_)
  unfold part
  refine congrArg (fun A : X →L[ℝ] ℝ => A _) (EventuallyEq.fderiv_eq ?_)
  filter_upwards [he] with y hy
  simp only [RicciCoordinates.flux,RicciCoordinates.density,hy]

end Correction
end Curvature.Harmonic.ExteriorCoordinates
