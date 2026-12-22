import Curvature.Einstein.FixedCylinder
import Curvature.Exterior.ModelNorm

/-!
# Canonical jets at the comparison face

Step 1 of `st:fd094-1:comparison`. The two-sided solution is smooth
across the initial face. Restrict its canonical jets to the open
cylinder to identify the signed second form. The normal on the face
is the constant time vector, so its tangential derivative vanishes.
-/

open Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Exterior.ModelData

open Einstein (X SpatialVector Sym point metric eta jet block)
open Einstein.CanonicalData (g₀ g₁ sliceIn sliceIn_axis patch)
open Einstein.FixedCylinder (Development)
open Sobolev (axis)

structure Matching (τ a : ℝ) (C : ℕ → ℝ) (h k : Einstein.ConstraintFields.Field)
    (G : X → Sym 4) : Prop where
  value : ∀ x ∈ ball (0:SpatialVector) (5/4),
    (G (point 0 x)).val = block (-1) 0 0 (h x)
  velocity : ∀ x ∈ ball (0:SpatialVector) (5/4),
    (jet G (point 0 x) 0).val = block (2 * Einstein.CanonicalData.trace h k x)
      (Einstein.CanonicalData.shift h x) (Einstein.CanonicalData.shift h x) ((-2:ℝ) • k x)
  second : ∀ x ∈ ball (0:SpatialVector) (5/4), ∀ i j : Fin 3,
    -metric G (point 0 x) (Chart.christoffel (metric G) (point 0 x) (axis i.succ) (axis 0))
      (axis j.succ) = k x i j
  small : ∀ q, modelNorm τ q (fun z => G z - eta) ≤
    ENNReal.ofReal ((((q:ℝ) + 1)^4 * C q) * a)

variable {τ a Λ : ℝ} {C A : ℕ → ℝ} {h k : Einstein.ConstraintFields.Field}
    {V : Set X} {G : X → Sym 4} {x : SpatialVector}

private theorem signed (hτ : 0 < τ)
    (p : Einstein.CanonicalData.Patch (ball 0 (5/4)) h k)
    (d : Development τ a C h k V G) (hx : x ∈ ball (0:SpatialVector) (5/4)) (i j : Fin 3) :
    -metric G (point 0 x) (Chart.christoffel (metric G) (point 0 x) (axis i.succ) (axis 0))
      (axis j.succ) = k x i j := by
  let J : Time.Domain := ⟨⟨Ioo (-τ) τ,ordConnected_Ioo⟩,
    0,⟨neg_neg_of_pos hτ,hτ⟩,τ/2,⟨by linarith,by linarith⟩,by linarith⟩
  let D := patch J (ball 0 (5/4))
  have h₀ : (0:ℝ) ∈ J.carrier := ⟨neg_neg_of_pos hτ,hτ⟩
  have ho : IsOpen D :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj 0 : X →L[ℝ] ℝ).continuous).inter
      (isOpen_ball.preimage Einstein.CanonicalData.spatialOut.continuous)
  have hD : D ⊆ V := by
    intro z hz
    have ht : z 0 ∈ Ioo (-τ) τ := hz.1
    simpa only [Einstein.point_spacePart] using
      d.contains _ (Ioo_subset_Icc_self ht) (Einstein.spacePart z) hz.2
  have hd : Einstein.HasData D G (g₀ h) (g₁ h k) := by
    intro y hy
    rw [Einstein.jetWithin_eq (ho.interior_eq.symm ▸ hy : point 0 y ∈ interior D)]
    exact d.initial y (Einstein.CanonicalData.mem_patch.mp hy).2
  have hm : point 0 x ∈ D := Einstein.CanonicalData.mem_patch.mpr ⟨h₀,hx⟩
  have hr : G (point 0 x) ∈ Einstein.regular := by
    rw [(d.initial _ hx).1]
    exact Einstein.admissible_regular (p.g₀_admissible hx)
  have hw := d.smooth.continuousOn.isOpen_inter_preimage d.opened Einstein.isOpen_regular
  have he : WithLp.toLp 2 (Einstein.CanonicalData.derivativeNormal D G x i) =
      Chart.christoffel (metric G) (point 0 x) (axis i.succ) (axis 0) := by
    apply PiLp.ext
    intro l
    change Einstein.CanonicalData.derivativeNormal D G x i l = _
    rw [p.derivativeNormal_initial h₀ hd hx,
      Einstein.jetWithin_eq (ho.interior_eq.symm ▸ hm : point 0 x ∈ interior D)]
    exact Einstein.christoffel_eq hw (d.smooth.mono inter_subset_left) inter_subset_right
      ⟨hD hm,hr⟩ l _ _
  have hs : Einstein.CanonicalData.secondForm D G x = k x :=
    p.secondForm_initial h₀ ((d.smooth.mono hD).of_le (by simp)) hd hx
  rw [← hs,Einstein.CanonicalData.secondForm,Matrix.of_apply,he,Einstein.CanonicalSlab.metric_pair]

theorem matching (hτ : 0 < τ) (hd : Einstein.FixedCylinder.Data Λ a A h k)
    (d : Development τ a C h k V G) : Matching τ a C h k G := by
  have hs : ball (0:SpatialVector) (5/4) ⊆ ball 0 2 := ball_subset_ball (by norm_num)
  have p : Einstein.CanonicalData.Patch (ball 0 (5/4)) h k :=
    ⟨isOpen_ball,fun i j => ((hd.patch.metric i j).mono hs).of_le (by simp),
      fun i j => ((hd.patch.second i j).mono hs).continuousOn,
      fun _ hx => hd.patch.positive _ (hs hx),fun _ hx => hd.patch.symmetric _ (hs hx)⟩
  refine ⟨fun y hy => ?_,fun y hy => ?_,fun _ hy => signed hτ p d hy,modelNorm_development d⟩
  · rw [(d.initial _ hy).1,p.g₀_val hy]
  · rw [(d.initial _ hy).2,p.g₁_val hy]

namespace Matching

variable (m : Matching τ a C h k G)
include m

theorem induced (hx : x ∈ ball (0:SpatialVector) (5/4)) (u v : SpatialVector) :
    metric G (point 0 x) (point 0 u) (point 0 v) = RicciCoordinates.form (h x) u v := by
  rw [metric,RicciCoordinates.field,m.value x hx,RicciCoordinates.form_apply,
    RicciCoordinates.form_apply]
  simp only [Fin.sum_univ_succ (n := 3),Einstein.block_zero,Einstein.block_succ,
    Einstein.prepend_succ,Einstein.point_time,Einstein.point_space,
    Pi.zero_apply,zero_mul,mul_zero,Finset.sum_const_zero,zero_add]

theorem second_pair (hx : x ∈ ball (0:SpatialVector) (5/4)) (u v : SpatialVector) :
    -metric G (point 0 x) (Chart.christoffel (metric G) (point 0 x) (point 0 u) (axis 0))
      (point 0 v) = RicciCoordinates.form (k x) u v := by
  let B : Chart.Form SpatialVector := -((sliceIn.precomp ℝ).comp
    ((metric G (point 0 x)).comp
      (((Chart.christoffel (metric G) (point 0 x)).flip (axis 0)).comp sliceIn)))
  have he : B = RicciCoordinates.form (k x) := by
    apply ContinuousLinearMap.coe_injective
    apply (RicciCoordinates.basis 3).ext
    intro i
    apply ContinuousLinearMap.coe_injective
    apply (RicciCoordinates.basis 3).ext
    intro j
    simp only [RicciCoordinates.basis_apply]
    change -metric G (point 0 x)
      (Chart.christoffel (metric G) (point 0 x) (sliceIn (axis i)) (axis 0))
        (sliceIn (axis j)) = _
    rw [sliceIn_axis,sliceIn_axis]
    exact (m.second x hx i j).trans (RicciCoordinates.form_axis _ i j).symm
  exact DFunLike.congr_fun (DFunLike.congr_fun he u) v

end Matching
end Curvature.Exterior.ModelData
