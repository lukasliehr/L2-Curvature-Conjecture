import Curvature.Optical.CutTrace.Transfer.Tangent

/-!
# Covariant derivatives on the parameter plane and the cut

The isometric pullback differentiates ordinary tensor fields on their
open domains. For `st:a16-null-curvature:trace`, apply that identity to
each cut separately, using the local regularity supplied by the actual
ambient box.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.CutTrace.Transfer

open Sharp (X)
open Sharp.Frame (basis SlabField)
open ClosedData
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s t : ℝ} (H : Hodge.Setting s E M) (ht : t ∈ Icc 0 s)

local notation "R" => 𝓘(ℝ,X)
local notation "C" => H.d.cutLevel ht

attribute [local instance] charts manifold CutLevel.finite

set_option backward.isDefEq.respectTransparency false

def Corresponds {r : ℕ} (F : SlabField 0 r) (B : (C).CovField H.u₀ r) : Prop :=
  ∀ (x : X) (v : Fin r → X),
    value (F (t,x)) v = value (B (point H ht x)) (push H ht x ∘ v)

theorem pull_value {r : ℕ} (B : (C).CovField H.u₀ r) (x : X) (v : Fin r → X) :
    value (IsometricPullback.pull (diffeo H ht) B x) v =
      value (B (point H ht x)) (push H ht x ∘ v) := by
  have he := IsometricPullback.evaluate (diffeo H ht) B x Fin.elim0 v
  refine he.trans ?_
  exact congrArg (fun u => Tensor.evaluate u (push H ht x ∘ v) (B (point H ht x)))
    (Subsingleton.elim _ _)

theorem pull {r : ℕ} {F : SlabField 0 r} {B : (C).CovField H.u₀ r}
    (h : Corresponds H ht F B) (x : X) :
    F (t,x) = IsometricPullback.pull (diffeo H ht) B x := by
  apply Optical.ext
  exact fun v => (h x v).trans (pull_value H ht B x v).symm

theorem derivative {r : ℕ} {F : SlabField 0 r} {B : (C).CovField H.u₀ r}
    (h : Corresponds H ht F B) {U : Set (Leaf H ht)} (ho : IsOpen U) (hB : (C).Regular B U)
    (x : X) (hx : point H ht x ∈ U) (u : X) (v : Fin r → X) :
    value (H.spatial F ht x u) v =
      value ((C).covariant B (point H ht x) (push H ht x u)) (push H ht x ∘ v) := by
  letI := tangent_finite R x
  let A : Tensor.Field X X 0 r := fun y => F (t,y)
  let L : (C).CovField H.u₀ (r+1) :=
    Tensor.covariantDerivative basis ((C).riemannian H.u₀).toSmoothMetric B
  have hD := IsometricPullback.covariantDerivative_on (diffeo H ht) (H.γ_metric ht)
    ((C).riemannian H.u₀) (induced H ht) basis (A := A) (B := B) ho hB
    (fun y _ => pull H ht h y) x hx
  have h₀ : H.gradient F ht x = IsometricPullback.pull (diffeo H ht) L x := hD
  have hi : Tensor.insert 0 u (H.gradient F ht x) = H.spatial F ht x u :=
    SectionCurl.spatial_insert (H.γ_metric ht) (fun y => F (t,y)) x u
  have hj : Tensor.insert 0 (push H ht x u) (L (point H ht x)) =
      (C).covariant B (point H ht x) (push H ht x u) :=
    Tensor.covariantDerivative_insert basis ((C).riemannian H.u₀).toSmoothMetric B
      (point H ht x) (push H ht x u)
  rw [← hi,← hj,value_insert,value_insert,h₀]
  refine (pull_value H ht L x (Fin.cons u v)).trans ?_
  apply congrArg (value _)
  funext i
  cases i using Fin.cases <;> simp

theorem regular (p : Leaf H ht) :
    (∃ W : Set (Leaf H ht), IsOpen W ∧ p ∈ W ∧ (C).Regular (H.cut ht).chi W) ∧
    (∃ W : Set (Leaf H ht), IsOpen W ∧ p ∈ W ∧ (C).Regular (H.cut ht).chiBar W) ∧
    (∃ W : Set (Leaf H ht), IsOpen W ∧ p ∈ W ∧ (C).Regular (H.cut ht).kappa W) := by
  letI := tangent_finite 𝓘(ℝ,E) p.val
  obtain ⟨A,Q,hx,hy,h,P⟩ := H.d.cut_patch ht p
  let R₀ := ClosedData.realization p hx hy h P
  have hm := (H.cut ht).model h P p hx hy
  have hz := CutRows.mem_box R₀
  obtain ⟨U,hu,hp,_,h₁⟩ := R₀.regular_local Q.isOpen hz
    (CutRows.two_smooth (Q.second_smooth Q.L_smooth)) hm.outgoing
  obtain ⟨V,hv,hq,_,h₂⟩ := R₀.regular_local Q.isOpen hz
    (CutRows.two_smooth (Q.second_smooth Q.B_smooth)) hm.incoming
  obtain ⟨W,hw,hr,_,h₃⟩ := R₀.regular_local Q.isOpen hz
    (CutRows.one_smooth Q.torsion_smooth) hm.torsion
  exact ⟨⟨U,hu,hp,h₁⟩,⟨V,hv,hq,h₂⟩,W,hw,hr,h₃⟩

end Curvature.Optical.CutTrace.Transfer
