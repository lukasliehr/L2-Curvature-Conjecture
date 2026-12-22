import Curvature.Optical.Bootstrap.Energy.Tests
import Curvature.Optical.Bootstrap.Energy.Leaf

/-!
# Equality of the initial half-order sizes

For `st:fd112-2:frame` compare both interpolation integrals on
the same physical input, using the common compact tests. The
identity includes the case of infinite half-order size.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold Real
noncomputable section

namespace Curvature.Optical.Bootstrap.Energy

open Sharp (X)
open Sharp.Frame (Leaf ListSpace basis)
open Sharp.Frame.Leaf (Test)
open Sobolev (L2Class)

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

private theorem norm_sub_eq {μ ν : Measure X} (hm : μ = ν)
    (u a : Lp (ListSpace r) 2 μ) (v b : Lp (ListSpace r) 2 ν)
    (f : X → ListSpace r) (hu : ⇑u =ᵐ[μ] v) (ha : ⇑a =ᵐ[μ] f) (hb : ⇑b =ᵐ[ν] f) :
    ‖u - a‖ = ‖v - b‖ := by
  subst ν
  exact congrArg norm (congrArg₂ (· - ·) (Lp.ext hu) (Lp.ext (ha.trans hb.symm)))

include hγ

theorem leaf_measure (ht : t ∈ Icc 0 s) :
    (P.leaf t ht).P.μ = H.area t :=
  measure H P hγ ht

theorem distance (ht : t ∈ Icc 0 s) (u : H.H0 t ℝ r) (v : (P.leaf t ht).Pivot r)
    (huv : ⇑u =ᵐ[volume] v) (f : Test r) :
    ‖u - H.include₁ ht ℝ r (lift H ht f)‖ =
    ‖v - (P.leaf t ht).include₁ r ((P.leaf t ht).lift f)‖ := by
  exact norm_sub_eq (leaf_measure H P hγ ht).symm u _ v _ f
    ((H.area_ae ht).mpr huv) (lift_ae H ht f) ((P.leaf t ht).lift_ae f)

include he

theorem norm_eq (ht : t ∈ Icc 0 s) (f : Test r) :
    ‖lift H ht f‖ = ‖(P.leaf t ht).lift f‖ := by
  have hg : (P.leaf t ht).gradLength f = fun x => ‖H.grad ht f x‖ :=
    funext (gradLength H P hγ he ht f)
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [lift_norm,Leaf.lift_norm,Leaf.testNorm,Real.sq_sqrt (by positivity),hg,
    eLpNorm_norm,leaf_measure H P hγ ht]

theorem size_eq (ht : t ∈ Icc 0 s) (u : H.H0 t ℝ r) (v : (P.leaf t ht).Pivot r)
    (huv : ⇑u =ᵐ[volume] v) (a : ℝ) :
    H.HsSize ht a u = ((P.leaf t ht).pair r).size a v :=
  size_dense (H.include₁ ht ℝ r) (H.include₁_injective ht ℝ r)
    ((P.leaf t ht).include₁ r) ((P.leaf t ht).include₁_injective r)
    (lift_dense H ht) (planar_dense (P.leaf t ht))
    (distance H P hγ ht u v huv) (norm_eq H P hγ he ht) a

theorem cap (v : L2Class 2 (ListSpace r)) :
    H.capSize v = (P.initialLeaf.pair r).size (1/2) ((P.initialLeaf.read r).symm v) := by
  let L := P.initialLeaf
  have hμ : L.P.μ = H.area 0 := leaf_measure H P hγ H.initial
  have hm : MemLp v 2 (H.area 0) := by
    rw [← hμ]
    exact (Lp.memLp ((L.read r).symm v)).ae_eq (L.unread_ae r v)
  rw [Hodge.Setting.capSize,dif_pos hm]
  have h₀ : ⇑(hm.toLp _) =ᵐ[volume] v := (H.area_ae H.initial).mp hm.coeFn_toLp
  have h₁ : ⇑((L.read r).symm v) =ᵐ[volume] v := L.P.ae_iff.mp (L.unread_ae r v)
  exact size_eq H P hγ he H.initial (hm.toLp _) ((L.read r).symm v)
    (h₀.trans h₁.symm) (1/2)

end Curvature.Optical.Bootstrap.Energy
