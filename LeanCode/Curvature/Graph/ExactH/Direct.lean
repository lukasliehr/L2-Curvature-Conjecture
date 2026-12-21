import Curvature.Graph.ExactH.Classical

/-!
# The direct graph equation

In the time-space chart the conormal has time component one. The
positive normalization of the future unit normal is common to all
entries of the second form, so it cancels in the maximal equation.

See `st:graph-a:exact-H`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Graph
open Sobolev (axis)

variable {G : MetricField} {Z : WaveMap} {z : Param} {p : Slope}
    {O : Set Einstein.X} {V : Set Param} {Ω : Set X} {f : X → ℝ} {x : X}

open Einstein (spacetime point spacePart)

theorem direct_time (z : Param) : timeVector spacetime z = axis 0 := by
  rw [timeVector,spacetime.hasFDerivAt.fderiv]
  exact Einstein.spacetime_time

theorem direct_tangent (z : Param) (p : Slope) (i : Fin 3) :
    tangent spacetime z p i = directE p i := by
  rw [tangent,timeVector,spacetime.hasFDerivAt.fderiv]
  change spacetime (0,axis i) + p (axis i) • spacetime (1,0) = _
  rw [← map_smul,← map_add]
  simp [Prod.smul_mk,Prod.mk_add_mk,directE]

theorem direct_induced (x : X) (s : ℝ) (p : Slope) :
    induced G spacetime (s,x) p = directH G x s p := by
  ext i j
  simp only [induced,directH,Matrix.of_apply,direct_tangent]
  rfl

theorem direct_second (z : Param) (p : Slope) (H : Hess) (i j : Fin 3) :
    secondJet G spacetime z p H i j =
      H (axis i) (axis j) • axis 0 +
      Chart.christoffel G (spacetime z) (directE p i) (directE p j) := by
  have he : fderiv ℝ spacetime = fun _ => spacetime.toContinuousLinearMap :=
    funext fun _ => spacetime.hasFDerivAt.fderiv
  simp only [secondJet,direct_time,direct_tangent,he,fderiv_const_apply,zero_apply,smul_zero,
    add_zero]

theorem annihilator (T : Einstein.X →L[ℝ] ℝ) (h : ∀ i, T (directE p i) = 0)
    (u : Einstein.X) : T u = T (axis 0) * conormal p u := by
  let L : X →L[ℝ] Einstein.X := spacetime.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ X)
  have he : T.comp L = (-T (axis 0)) • p := by
    apply axis_ext
    intro i
    have hh := h i
    rw [← direct_tangent (0,0),tangent,direct_time,spacetime.hasFDerivAt.fderiv,
      map_add,map_smul,smul_eq_mul] at hh
    change T (spacetime.toContinuousLinearMap (0,axis i)) = -T (axis 0) * p (axis i)
    linarith
  have hv : u = u 0 • axis 0 + L (spacePart u) := by
    change u = u 0 • axis 0 + spacetime (0,spacePart u)
    rw [← Einstein.spacetime_time,← map_smul,← map_add]
    simp [Prod.smul_mk,Prod.mk_add_mk]
  have hw : T (L (spacePart u)) = -T (axis 0) * p (spacePart u) :=
    DFunLike.congr_fun he (spacePart u)
  conv_lhs => rw [hv,map_add,map_smul,smul_eq_mul,hw]
  rw [conormal]
  ring

def directFactor (G : MetricField) (x : X) (s : ℝ) (p : Slope) :=
  -G (point s x) (normal G spacetime (s,x) p) (axis 0)

def directSum (G : MetricField) (x : X) (s : ℝ) (p : Slope) (H : Hess) :=
  ∑ i, ∑ j, (directH G x s p)⁻¹ i j *
    (H (axis i) (axis j) +
      conormal p (Chart.christoffel G (point s x) (directE p i) (directE p j)))

variable {s : ℝ} (hG : Chart.IsMetricOn G O)
    (ht : ∀ y ∈ O, G y (axis 0) (axis 0) < 0)

include hG in
theorem direct_lower (hy : point s x ∈ O) (hp : (directH G x s p).PosDef) (u : Einstein.X) :
    G (point s x) (normal G spacetime (s,x) p) u =
      -directFactor G x s p * conormal p u := by
  rw [directFactor,neg_neg]
  refine annihilator _ (fun i => ?_) _
  rw [← direct_tangent (s,x)]
  exact normal_orthogonal (Z := spacetime) (z := (s,x)) hG hy (by rwa [direct_induced]) i

include hG ht in
theorem directFactor_pos (hy : point s x ∈ O) (hp : (directH G x s p).PosDef) :
    0 < directFactor G x s p := by
  have he := normal_future (Z := spacetime) (z := (s,x)) (p := p) hG hy
    (by rw [direct_time]; exact ht _ hy) (by rwa [direct_induced])
  rw [direct_time] at he
  exact neg_pos.mpr he

include hG in
theorem direct_jet (hy : point s x ∈ O) (hp : (directH G x s p).PosDef) (H : Hess) :
    jetMean G spacetime (s,x) p H = -directFactor G x s p * directSum G x s p H := by
  have he : G (point s x) (normal G spacetime (s,x) p) (axis 0) =
      -directFactor G x s p := by simp [directFactor]
  simp only [jetMean,direct_induced,direct_second,Einstein.spacetime_apply,
    map_add,map_smul,smul_eq_mul,he,directSum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [direct_lower hG hy hp (Chart.christoffel _ _ _ _)]
  ring

include hG ht

theorem direct_mean (ho : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω)
    (hgraph : ∀ x ∈ Ω, point (f x) x ∈ O)
    (hpos : ∀ x ∈ Ω, (directH G x (f x) (fderiv ℝ f x)).PosDef) (hx : x ∈ Ω) :
    mean G spacetime f x =
      -directFactor G x (f x) (fderiv ℝ f x) *
        directSum G x (f x) (fderiv ℝ f x) (fderiv ℝ (fderiv ℝ f) x) := by
  have he : ∀ z ∈ spacetime ⁻¹' O, G (spacetime z) (timeVector spacetime z)
      (timeVector spacetime z) < 0 := fun z hz => by rw [direct_time]; exact ht _ hz
  rw [mean_eq_jetMean hG ho (hG.isOpen.preimage spacetime.continuous)
    spacetime.contDiff.contDiffOn (mapsTo_preimage _ _) he hf hgraph
    (fun y hy => by rw [direct_induced]; exact hpos y hy) hx]
  exact direct_jet hG (hgraph x hx) (hpos x hx) _

omit ht in
theorem direct_maximal_iff (ho : IsOpen Ω) (ht : ∀ y ∈ O, G y (axis 0) (axis 0) < 0)
    (hf : ContDiffOn ℝ 2 f Ω) (hgraph : ∀ x ∈ Ω, point (f x) x ∈ O)
    (hpos : ∀ x ∈ Ω, (directH G x (f x) (fderiv ℝ f x)).PosDef) (hx : x ∈ Ω) :
    mean G spacetime f x = 0 ↔ directEquation G f x := by
  rw [direct_mean hG ht ho hf hgraph hpos hx,mul_eq_zero,neg_eq_zero,
    or_iff_right (directFactor_pos hG ht (hgraph x hx) (hpos x hx)).ne']
  rfl

end Curvature.Graph
