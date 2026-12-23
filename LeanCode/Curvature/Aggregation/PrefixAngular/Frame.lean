import Curvature.Optical.Alignment.Gradients.Slab
import Curvature.Optical.Buffer.UpperTriangle
import Curvature.Strategy.Provisional.AngularCharts.Product
import Curvature.Strategy.Provisional.Bounds
import Curvature.Strategy.Selected.PrefixNorms

/-!
# The common frame and the low bounds on every slice

For `st:fd147-3:buffer`, fields (3) and (4) of the prepared buffer. The adapted frame of a framed
product is a smooth orthonormal frame of the slices. The entries `(A_μ)_{ij}`, `i < j`, are the
pairs of the framed product, so (B3) and (B4) at size `m ≤ η` give the four slice norms at `η`.
The length of the curvature for the observer metric is the length of the array of its frame
entries, so (B1) bounds it on every slice, both caps included.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation.PrefixAngular

open Angular (Space)
open Bel (ChartPoint)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (SliceFrame Upper)
open Optical.Lapse (Framed slab)
open Optical.PhaseSlab (sliceVolume)
open Strategy.Provisional

variable {S m η : ℝ} (B : Framed S)

/-- The adapted frame of a framed product as a frame of its slices. -/
def commonFrame : SliceFrame B.product where
  E i p := (B.e i.succ p).2
  smooth i := Alignment.smoothVector_space
    (contDiffOn_const.prodMk (Framed.regular (B.smooth_e i.succ)).snd)
  ortho p hp i j := B.spatial_ortho (z := p) ⟨hp,mem_univ _⟩ i j

section Point
variable {p : ChartPoint} (hp : p.1 ∈ Icc 0 S)
include hp

theorem commonFrame_vec (μ : Fin 4) : (commonFrame B).vec μ p = B.e μ p := by
  have hz : p ∈ slab S := ⟨hp,mem_univ _⟩
  refine Fin.cases ?_ (fun i => ?_) μ
  · exact (B.adapted p hz).symm
  · exact (B.frame_succ hz i).symm

/-- The connection entries of the common frame are the lowered entries of the framed product. -/
theorem commonFrame_conn (μ β γ : Fin 4) : (commonFrame B).conn μ β γ p = B.conn μ γ β p := by
  have hz : p ∈ slab S := ⟨hp,mem_univ _⟩
  rw [SliceFrame.conn,commonFrame_vec B hp,commonFrame_vec B hp,
    Alignment.cov_on_slab (Z := B.e β) (fun q hq => commonFrame_vec B hq β) hp,B.conn_eq hz]
  exact congrArg (fun a : ChartPoint →L[ℝ] ChartPoint => B.metric p (a (B.e μ p)) (B.e γ p))
    (B.product_cov p _)

theorem commonFrame_diff {f g : ChartPoint → ℝ} (h : ∀ q : ChartPoint, q.1 ∈ Icc 0 S → f q = g q)
    (ν : Fin 4) : diff B.times f p ((commonFrame B).vec ν p) =
      fderivWithin ℝ g (slab S) p (B.e ν p) := by
  rw [commonFrame_vec B hp,slab_diff]
  exact congrArg (fun a : ChartPoint →L[ℝ] ℝ => a (B.e ν p))
    (fderivWithin_congr (s := slab S) (fun q (hq : q ∈ slab S) => h q hq.1) (h p hp))

theorem size_upper : SliceFrame.size (commonFrame B).upper p = √(∑ a, B.pairs a p ^ 2) :=
  congrArg Real.sqrt (Finset.sum_congr rfl fun _ _ =>
    congrArg (· ^ 2) (commonFrame_conn B hp _ _ _))

theorem size_upper₀ : SliceFrame.size (commonFrame B).upper₀ p = √(∑ a, B.pairs₀ a p ^ 2) :=
  congrArg Real.sqrt (Finset.sum_congr rfl fun _ _ =>
    congrArg (· ^ 2) (commonFrame_conn B hp _ _ _))

theorem dframe_upper : (commonFrame B).dframe (commonFrame B).upper p =
    √(∑ a, B.full B.pairs a p ^ 2) := by
  refine congrArg Real.sqrt ?_
  rw [Finset.sum_comm,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun a _ => congrArg (· ^ 2)
    (commonFrame_diff B hp (g := B.pairs a) (fun q hq => commonFrame_conn B hq _ _ _) ν)

theorem dspace_upper₀ : (commonFrame B).dspace (commonFrame B).upper₀ p =
    √(∑ a, B.d B.pairs₀ a p ^ 2) := by
  refine congrArg Real.sqrt ?_
  rw [Finset.sum_comm,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun a _ => congrArg (· ^ 2)
    (commonFrame_diff B hp (g := B.pairs₀ a) (fun q hq => commonFrame_conn B hq _ _ _) ν.succ)

end Point

section Slices
variable {B} {ι : Type*} [Fintype ι] {U : ι → ChartPoint → ℝ}

/-- A slice norm of an array is at most its mixed norm, at the caps too. -/
theorem slice_array_le {f : ChartPoint → ℝ} {q : ℝ} (hq : 1 ≤ q)
    (hU : ∀ i, ContinuousOn (U i) (slab S))
    (h : ∀ p : ChartPoint, p.1 ∈ Icc 0 S → f p = √(∑ i, U i p ^ 2)) {t : ℝ} (ht : t ∈ Icc 0 S) :
    eLpNorm (fun x => f (t,x)) (ENNReal.ofReal q) (sliceVolume B.product t) ≤
      B.mixed ⊤ (ENNReal.ofReal q) U := by
  rw [sliceVolume_leaf B ht,show (fun x => f (t,x)) = fun x => √(∑ i, U i (t,x) ^ 2) from
    funext fun x => h (t,x) ht]
  exact B.leaf_bound hU hq ht

/-- Field (3) of the prepared buffer, from the connection bounds (B3) and (B4). -/
theorem commonFrame_small (hm : m ≤ η)
    (h₃ : B.mixed ⊤ 2 B.pairs + B.mixed ⊤ 2 (B.full B.pairs) ≤ ENNReal.ofReal m)
    (h₄ : B.mixed ⊤ 4 B.pairs₀ + B.mixed ⊤ 2 (B.d B.pairs₀) ≤ ENNReal.ofReal m) :
    (commonFrame B).Small η := by
  have h2 : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  have h4 : ENNReal.ofReal 4 = 4 := ENNReal.ofReal_ofNat 4
  have hm' := ENNReal.ofReal_le_ofReal hm
  constructor
  · refine le_trans (add_le_add (iSup₂_le fun t ht => ?_) (iSup₂_le fun t ht => ?_))
      (h₃.trans hm')
    · have h := slice_array_le (B := B) one_le_two
        (fun a => (B.pairs_smooth a).continuousOn) (fun p hp => size_upper B hp) ht
      rwa [h2] at h
    · have h := slice_array_le (B := B) one_le_two
        (fun a => (B.full_smooth B.pairs_smooth a).continuousOn)
        (fun p hp => dframe_upper B hp) ht
      rwa [h2] at h
  · refine le_trans (add_le_add (iSup₂_le fun t ht => ?_) (iSup₂_le fun t ht => ?_))
      (h₄.trans hm')
    · have h := slice_array_le (B := B) (by norm_num : (1:ℝ) ≤ 4)
        (fun a => (B.pairs₀_smooth a).continuousOn) (fun p hp => size_upper₀ B hp) ht
      rwa [h4] at h
    · have h := slice_array_le (B := B) one_le_two
        (fun a => (B.d_smooth B.pairs₀_smooth a).continuousOn)
        (fun p hp => dspace_upper₀ B hp) ht
      rwa [h2] at h

end Slices
end Curvature.Aggregation.PrefixAngular
