import Curvature.Optical.CutTrace.Transfer.Derivative

/-!
# Pulling back the cut fields and their derivatives

The two second forms and the mixed component of k use the actual
spatial tangent map. Differentiate after identifying their full fields
on each cut. This gives the frame components of the cut derivatives
with the derivative direction in the first lower slot.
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

local notation "S" => 𝓘(ℝ,E)
local notation "C" => H.d.cutLevel ht

attribute [local instance] charts manifold CutLevel.finite

theorem chi : Corresponds H ht H.χ (H.cut ht).chi := by
  intro x v
  letI := tangent_finite S (point H ht x).val
  have hz : (t,x) ∈ ClosedData.cylinder 0 s X := ClosedData.mem ht
  rw [value_two,ClosedData.Cut.chi,ClosedData.Cut.restrict,CutLevel.Lift.restrict_apply,value_two]
  simp only [Function.comp_apply]
  erw [lift_push H ht x (v 0),lift_push H ht x (v 1)]
  exact (H.chi_lift hz (v 0) (v 1)).symm

theorem chiBar : Corresponds H ht H.χBar (H.cut ht).chiBar := by
  intro x v
  letI := tangent_finite S (point H ht x).val
  have hz : (t,x) ∈ ClosedData.cylinder 0 s X := ClosedData.mem ht
  rw [value_two,ClosedData.Cut.chiBar,ClosedData.Cut.restrict,CutLevel.Lift.restrict_apply,value_two]
  simp only [Function.comp_apply]
  erw [lift_push H ht x (v 0),lift_push H ht x (v 1)]
  exact (H.chiBar_lift hz (v 0) (v 1)).symm

theorem kappa : Corresponds H ht H.kappa (H.cut ht).kappa := by
  intro x v
  letI := tangent_finite S (point H ht x).val
  have hz : (t,x) ∈ ClosedData.cylinder 0 s X := ClosedData.mem ht
  rw [value_one,ClosedData.Cut.kappa,ClosedData.Cut.restrict,CutLevel.Lift.restrict_apply,value_one]
  simp only [Function.comp_apply]
  erw [lift_push H ht x (v 0)]
  exact (H.kappa_lift hz (v 0)).symm

theorem first_entry (x : X) (i : Pair) :
    oneFormEquiv _ ((H.cut ht).kappa (point H ht x)) (frame H ht x i) =
      first H H.kappa i (t,x) := by
  have h := kappa H ht x (fun _ => H.e t x i)
  rw [value_one,value_one] at h
  exact h.symm

theorem first_derivative (x : X) (i j : Pair) :
    oneFormEquiv _ ((C).covariant (H.cut ht).kappa (point H ht x) (frame H ht x i))
      (frame H ht x j) = gradOne H H.kappa ht i j x := by
  obtain ⟨W,hw,hp,hB⟩ := (regular H ht (point H ht x)).2.2
  have h := derivative H ht (kappa H ht) hw hB x hp (H.e t x i) (fun _ => H.e t x j)
  rw [value_one,value_one] at h
  exact h.symm

variable {F : SlabField 0 2} {B : (H.d.cutLevel ht).CovField H.u₀ 2}

theorem second_entry (h : Corresponds H ht F B) (x : X) (i j : Pair) :
    bilinear (B (point H ht x)) (frame H ht x i) (frame H ht x j) =
      second H F i j (t,x) := by
  have hh := h x ![H.e t x i,H.e t x j]
  rw [value_two,value_two] at hh
  exact hh.symm

theorem second_derivative (h : Corresponds H ht F B) (x : X)
    {W : Set (Leaf H ht)} (hw : IsOpen W) (hp : point H ht x ∈ W) (hB : (C).Regular B W)
    (i j k : Pair) :
    bilinear ((C).covariant B (point H ht x) (frame H ht x i))
      (frame H ht x j) (frame H ht x k) = gradTwo H F ht i j k x := by
  have he := derivative H ht h hw hB x hp (H.e t x i) ![H.e t x j,H.e t x k]
  rw [value_two,value_two] at he
  exact he.symm

theorem trace_entry (h : Corresponds H ht F B) (x : X) :
    (C).trace B (point H ht x) = CutTrace.trace H F (t,x) := by
  rw [CutLevel.trace_eq _ (ortho H ht x)]
  exact Finset.sum_congr rfl fun i _ => second_entry H ht h x i i

theorem dot_entry (h : Corresponds H ht F B) (x : X) (i : Pair) :
    (C).dot B (H.cut ht).kappa (point H ht x) (frame H ht x i) =
      CutTrace.dot H F H.kappa i (t,x) := by
  rw [CutLevel.dot_eq _ (ortho H ht x)]
  exact Finset.sum_congr rfl fun j _ => congrArg₂ (· * ·)
    (second_entry H ht h x i j) (first_entry H ht x j)

theorem divergence_entry (h : Corresponds H ht F B) (x : X)
    {W : Set (Leaf H ht)} (hw : IsOpen W) (hp : point H ht x ∈ W) (hB : (C).Regular B W)
    (i : Pair) :
    (C).div B (point H ht x) (frame H ht x) (frame H ht x i) = divergence H F ht i x :=
  Finset.sum_congr rfl fun j _ => second_derivative H ht h x hw hp hB j j i

theorem dTrace_entry (h : Corresponds H ht F B) (x : X)
    {W : Set (Leaf H ht)} (hw : IsOpen W) (hp : point H ht x ∈ W) (hB : (C).Regular B W)
    (i : Pair) :
    (C).dP ((C).trace B) (point H ht x) (frame H ht x i) = dTrace H F ht i x := by
  rw [CutLevel.dP_trace _ (ortho H ht x) hw hp hB]
  exact Finset.sum_congr rfl fun j _ => second_derivative H ht h x hw hp hB i j j

end Curvature.Optical.CutTrace.Transfer
