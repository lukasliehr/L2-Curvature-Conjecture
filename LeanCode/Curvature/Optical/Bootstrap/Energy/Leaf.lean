import Curvature.Optical.Hodge.Analysis.Leaf
import Curvature.Optical.Planar.Energy
import Curvature.Optical.ParallelFrame.RaySup.Metric
import Curvature.Heat.Plane.Flux

/-!
# Matching the two derivative lists on a plane

For `st:fd112-2:frame`, the section metric and frame agree on
the actual time interval. The planar graph uses the triangular
coframe in its last slot. Its squared length is exactly the same
as the squared length in the transported pair.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold Real
noncomputable section

namespace Curvature.Optical.Bootstrap.Energy

open Sharp (X)
open Sharp.Frame (Leaf ListSpace basis)
open Sobolev (Complexified axis)
open Sobolev.Complexified (embed)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s t K : ℝ} (H : Hodge.Setting s E M) (P : Planar.Geometry K s)
    (hγ : ∀ z ∈ Planar.strip s, (P.P z.1).g z.2 = H.γ z)
    (he : ∀ z ∈ Planar.strip s, P.e z.1 z.2 = H.e z.1 z.2)
    {r : ℕ}

open scoped Sharp.Frame.Leaf
attribute [local instance] InnerProductSpace.complexToReal
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 750000

theorem basis_axis (i : Fin 2) : basis i = axis i := by simp [basis,axis]

theorem norm_rows (L : Leaf K) (f : X → ListSpace r) (x : X) :
    L.gradLength f x ^ 2 = ∑ i, ‖L.derivative f x (L.e x i)‖ ^ 2 := by
  let R := L.derivative f x
  have hh := RaySup.spatialNorm_eq (G := L.P.g x) (L.orthogonal x) R
  rw [← Real.sq_sqrt (show 0 ≤ ∑ i, ‖R (L.e x i)‖ ^ 2 by positivity),← hh]
  apply congrArg (· ^ (2:ℕ))
  rw [Leaf.gradLength,RaySup.spatialNorm,← Real.sqrt_sq (norm_nonneg _),L.P.orthogonal_length,
    Heat.Plane.Comparable.formPair,L.P.gram_eq]
  apply congrArg Real.sqrt
  simp only [Complex.re_sum,basis_axis,Complexified.inner_embed,← Complex.ofReal_mul,
    Complex.ofReal_re]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (_ * ·) (real_inner_comm _ _)

def comparison (hγ : ∀ z ∈ Planar.strip s, (P.P z.1).g z.2 = H.γ z) :
    Hodge.Comparison H where
  K _ := K
  one _ := (P.P 0).one_le
  bounds t x v := by
    rw [← hγ (t,x) ⟨t.property,mem_univ _⟩]
    exact (P.P t).bounds x v


private theorem cmp_ext {c : ℝ} (B B' : Heat.Plane.Comparable c) (h : B.g = B'.g) : B = B' := by
  cases B
  cases B'
  congr

include hγ

theorem metric_eq (ht : t ∈ Icc 0 s) :
    P.P t = (comparison H P hγ).plane ⟨t,ht⟩ :=
  cmp_ext _ _ (funext fun x => hγ (t,x) ⟨ht,mem_univ _⟩)

theorem measure (ht : t ∈ Icc 0 s) : (P.P t).μ = H.area t := by
  rw [metric_eq H P hγ ht]
  exact (comparison H P hγ).measure ⟨t,ht⟩

include he

theorem omega (ht : t ∈ Icc 0 s) (x : X) (i j k : Fin 2) :
    (P.leaf t ht).omega x (P.e t x i) j k = H.omega ht i j k x := by
  have he' : P.e t = H.e t := funext fun y => he (t,y) ⟨ht,mem_univ _⟩
  rw [← (comparison H P hγ).omega ⟨t,ht⟩]
  change (P.P t).g x (Sharp.Frame.frameGradient (P.P t) (P.e t) x (P.e t x i) k)
    (P.e t x j) = _
  rw [he',metric_eq H P hγ ht]
  rfl

theorem derivative (ht : t ∈ Icc 0 s) (u : X → ListSpace r) (x : X) (i : Fin 2) :
    (P.leaf t ht).derivative u x (P.e t x i) = H.grad ht u x i := by
  rw [Leaf.derivative_apply]
  change _ - Sharp.Frame.Slot.action ((P.leaf t ht).omega x (P.e t x i)) (u x) =
    H.conn ht u x i
  rw [Hodge.Setting.conn,Hodge.Components.action_real,
    show (P.leaf t ht).omega x (P.e t x i) = fun j k => H.omega ht i j k x from
      funext fun j => funext (omega H P hγ he ht x i j),he (t,x) ⟨ht,mem_univ _⟩]

theorem gradLength (ht : t ∈ Icc 0 s) (f : X → ListSpace r) (x : X) :
    (P.leaf t ht).gradLength f x = ‖H.grad ht f x‖ := by
  apply (sq_eq_sq₀ (show 0 ≤ (P.leaf t ht).gradLength f x from norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_rows,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun v => ‖v‖^2) (derivative H P hγ he ht f x i)

end Curvature.Optical.Bootstrap.Energy
