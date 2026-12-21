import Curvature.Initial.GraphExtension.Decay.Algebra

/-!
# Assembling the differential from fixed directions

The coordinates of a derivative need only be controlled one at
a time. A finite basis of the label space recovers the full linear
map, including the graph-time direction.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.GraphExtension.Decay.Fast
open Parabolic.Graph (Label Plane)

variable {V F G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f f' : Label → V} {x x' : V} {g : Label → F} {y : F} {b : ℝ}

theorem apply (h : Fast b f x) {φ : V → F} (hφ : ContDiff ℝ ∞ φ) :
    Fast b (fun w => φ (f w)) (φ x) := h.map hφ.contDiffAt

theorem linear (h : Fast b f x) (L : V →L[ℝ] F) :
    Fast b (fun w => L (f w)) (L x) := h.apply L.contDiff

theorem add (h : Fast b f x) (h' : Fast b f' x') :
    Fast b (fun w => f w + f' w) (x+x') :=
  (h.pair h').apply (contDiff_fst.add contDiff_snd)

theorem sub (h : Fast b f x) (h' : Fast b f' x') :
    Fast b (fun w => f w - f' w) (x-x') :=
  (h.pair h').apply (contDiff_fst.sub contDiff_snd)

theorem smul {a : Label → ℝ} {a₀ : ℝ} (ha : Fast b a a₀) (h : Fast b f x) :
    Fast b (fun w => a w • f w) (a₀ • x) :=
  (ha.pair h).apply (contDiff_fst.smul contDiff_snd)

theorem mul {a c : Label → ℝ} {a₀ c₀ : ℝ} (ha : Fast b a a₀) (hc : Fast b c c₀) :
    Fast b (fun w => a w * c w) (a₀ * c₀) :=
  (ha.pair hc).apply (contDiff_fst.mul contDiff_snd)

theorem inv {a : Label → ℝ} {a₀ : ℝ} (ha : Fast b a a₀) (h₀ : a₀ ≠ 0) :
    Fast b (fun w => (a w)⁻¹) a₀⁻¹ :=
  ha.map (φ := fun z => z⁻¹) (contDiffAt_id.inv h₀)

theorem clm_apply {L : Label → V →L[ℝ] F} {L₀ : V →L[ℝ] F}
    (hL : Fast b L L₀) (h : Fast b f x) :
    Fast b (fun w => L w (f w)) (L₀ x) :=
  (hL.pair h).apply (contDiff_fst.clm_apply contDiff_snd)

theorem clm_comp {L : Label → F →L[ℝ] G} {L₀ : F →L[ℝ] G}
    {M : Label → V →L[ℝ] F} {M₀ : V →L[ℝ] F} (hL : Fast b L L₀) (hM : Fast b M M₀) :
    Fast b (fun w => (L w).comp (M w)) (L₀.comp M₀) :=
  (hL.pair hM).apply (contDiff_fst.clm_comp contDiff_snd)

theorem sum {ι : Type*} (s : Finset ι) {u : ι → Label → V} {a : ι → V}
    (h : ∀ i, Fast b (u i) (a i)) :
    Fast b (fun w => ∑ i ∈ s, u i w) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem euclidean {ι : Type*} [Fintype ι]
    {u : Label → EuclideanSpace ℝ ι} {a : EuclideanSpace ℝ ι}
    (h : ∀ i, Fast b (fun w => u w i) (a i)) : Fast b u a := by
  classical
  let e := EuclideanSpace.basisFun ι ℝ
  have he (v : EuclideanSpace ℝ ι) : (∑ i, v i • e i) = v := by
    simpa only [e,EuclideanSpace.basisFun_repr] using e.sum_repr v
  have hh := sum Finset.univ (fun i => (h i).smul (const (e i)))
  simp only [he] at hh
  exact hh

theorem clm {L : Label → V →L[ℝ] F} {L₀ : V →L[ℝ] F} [FiniteDimensional ℝ V]
    (h : ∀ v, Fast b (fun w => L w v) (L₀ v)) : Fast b L L₀ := by
  let e := Module.finBasis ℝ V
  let A (i) := ContinuousLinearMap.smulRightL ℝ V F ((e.coord i).toContinuousLinearMap)
  have he (T : V →L[ℝ] F) : (∑ i, A i (T (e i))) = T := by
    ext v
    rw [_root_.sum_apply]
    change (∑ i, e.repr v i • T (e i)) = T v
    simpa only [map_sum,map_smul] using congrArg T (e.sum_repr v)
  have hh := sum Finset.univ (fun i => (h (e i)).linear (A i))
  simp only [he] at hh
  exact hh

theorem differential (h : Fast b f x) : Fast b (fderiv ℝ f) 0 :=
  clm fun v => h.deriv v

end Curvature.Initial.GraphExtension.Decay.Fast
