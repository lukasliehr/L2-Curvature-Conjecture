import Curvature.Harmonic.Flatten.Parallel
import Curvature.Analysis.ConvexPrimitive
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Integrating the parallel coframe

For `st:fd019-2:chart-lengths`, the one-forms dual to the parallel
frame are closed by metric compatibility and zero torsion. Integrate
each on the given convex domain and centre the resulting map at the
chosen point. Its pullback identity holds in all ambient directions.
-/

open Filter Metric Set Module
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Harmonic.Flatten
open Chart

variable {U : Set X} {c x : X} {g : X → Lin X (Lin X ℝ)} {V : X → X}

/-- Differentiating the one-form dual to a parallel vector leaves only
the connection acting on the fixed argument. -/
theorem coframe_derivative (hg : IsMetricOn g U) (hx : x ∈ U)
    (hV : DifferentiableAt ℝ V x)
    (hp : ∀ v, fderiv ℝ V x v + christoffel g x v (V x) = 0) (v w : X) :
    fderiv ℝ (fun y => g y (V y)) x v w = g x (V x) (christoffel g x v w) := by
  have hd := (hg.smooth.contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt (by simp)
  rw [(hd.hasFDerivAt.clm_apply hV.hasFDerivAt).fderiv]
  change g x (fderiv ℝ V x v) w + fderiv ℝ g x v (V x) w = _
  rw [hg.compatible hx, ← add_assoc, ← add_apply, ← map_add, hp v, map_zero, zero_apply, zero_add]

theorem parallel_primitive (hU : Convex ℝ U) (hg : IsMetricOn g U)
    (hs : ContDiffOn ℝ ∞ V U)
    (hp : ∀ x ∈ U, ∀ v, fderiv ℝ V x v + christoffel g x v (V x) = 0) :
    ∃ P : X → ℝ, ContDiffOn ℝ ∞ P U ∧ ∀ x ∈ U, HasFDerivAt P (g x (V x)) x := by
  apply smooth_primitive hg.isOpen hU (hg.smooth.clm_apply hs)
  intro x hx v w
  have hd := (hs.contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt (by simp)
  rw [coframe_derivative hg hx hd (hp x hx), coframe_derivative hg hx hd (hp x hx),
    hg.christoffel_symm hx v w]

/-- Three orthonormal columns span the ambient three-space. -/
theorem frame_pairing {B : Lin X (Lin X ℝ)} {e : Fin 3 → X}
    (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0) (v w : X) :
    ∑ i, B (e i) v * B (e i) w = B v w := by
  have hli : LinearIndependent ℝ e := by
    refine Fintype.linearIndependent_iff.mpr fun a ha i => ?_
    have h := congrArg (B (e i)) ha
    simpa only [map_sum, map_smul, smul_eq_mul, he, mul_ite, mul_one, mul_zero,
      Fintype.sum_ite_eq, map_zero] using h
  let b := basisOfLinearIndependentOfCardEqFinrank hli finrank_euclideanSpace.symm
  have hb : ⇑b = e := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hv (i : Fin 3) : B (e i) v = b.repr v i := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, smul_eq_mul, hb, he, mul_ite, mul_one, mul_zero,
      Fintype.sum_ite_eq]
  simp_rw [hv]
  conv_rhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, hb]

/-- The development is smooth on all of U. Its differential is an
isometry at every point, and the map sends the prescribed centre to zero. -/
theorem coframe_primitive (hU : Convex ℝ U) (hc : c ∈ U) (hg : IsMetricOn g U)
    (hflat : ∀ x ∈ U, ∀ u v w, curvatureOp (christoffel g) x u v w = 0)
    (e : Fin 3 → X) (he : ∀ i j, g c (e i) (e j) = if i = j then 1 else 0) :
    ∃ f : X → X, ContDiffOn ℝ ∞ f U ∧ f c = 0 ∧
      ∀ x ∈ U, ∀ v w, inner ℝ (fderiv ℝ f x v) (fderiv ℝ f x w) = g x v w := by
  obtain ⟨E,hE,_,hp,ho⟩ := parallel_frame_on hU hc hg hflat e he
  choose P hP hd using fun i => parallel_primitive hU hg (hE i)
    (fun x hx => hp x hx i)
  let F : X → X := fun y => WithLp.toLp 2 (fun i => P i y)
  have hs : ContDiffOn ℝ ∞ F U := (contDiffOn_piLp 2).mpr hP
  refine ⟨fun y => F y - F c, hs.sub contDiffOn_const, sub_self _, fun x hx v w => ?_⟩
  have hf := (hs.contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hcoord (i : Fin 3) (z : X) : fderiv ℝ F x z i = g x (E i x) z := by
    have h := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (F x) i).comp x hf.hasFDerivAt
    exact DFunLike.congr_fun (h.unique (hd i x hx)) z
  rw [fderiv_sub_const, PiLp.inner_apply]
  simp only [Real.inner_apply, hcoord]
  exact frame_pairing (e := fun i => E i x) (ho x hx) v w

end Curvature.Harmonic.Flatten
