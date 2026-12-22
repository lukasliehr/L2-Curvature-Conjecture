import Curvature.Initial.PacketInput.Smooth
import Curvature.Initial.PacketInput.Area

/-!
# Geometric inputs for the scalar packet

Definition `st:fd085-1:inputs`. A list may use a profile more than
once, with different constants. Its common constant and threshold
are chosen before the geometric input. For the empty list there
are no tests and one may use the original geometric parameters.
-/

open Filter MeasureTheory Set Metric Manifold
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PacketInput
open Angular (Sphere Space planeAt)
open Inversion (Seed Sign p)
open Parabolic.Graph (Field Plane)
open Bounds (GraphData Profile State)
open ScalarAssembly (Phase Comparison)
open DiagonalCaps (Geometry)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


structure Supply where
  word : Word
  cost : ℝ
  threshold : ℝ
  positive : 0 < threshold

structure Uniform (L : List Supply) (C δ : ℝ) : Prop where
  positive : 0 < δ
  valid : ∀ i ∈ L, i.cost ≤ C ∧ δ ≤ i.threshold
  attained : L ≠ [] → (∃ i ∈ L, i.cost = C) ∧ (∃ i ∈ L, i.threshold = δ)

theorem finite_choice (P : Parameters) (L : List Supply) : ∃ C δ, Uniform L C δ := by
  classical
  by_cases he : L = []
  · subst L
    exact ⟨P.C,P.ε₀,P.range.1,by simp,by simp⟩
  have hn : L.toFinset.Nonempty := by
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil L he
    exact ⟨i,List.mem_toFinset.mpr hi⟩
  obtain ⟨i,hi,hu⟩ := L.toFinset.exists_max_image Supply.cost hn
  obtain ⟨j,hj,hl⟩ := L.toFinset.exists_min_image Supply.threshold hn
  exact ⟨i.cost,j.threshold,j.positive,
    fun k hk => ⟨hu k (List.mem_toFinset.mpr hk),hl k (List.mem_toFinset.mpr hk)⟩,
    fun _ => ⟨⟨i,List.mem_toFinset.mp hi,rfl⟩,⟨j,List.mem_toFinset.mp hj,rfl⟩⟩⟩

theorem Uniform.apply {L : List Supply} {C δ : ℝ} (h : Uniform L C δ)
    {P : Parameters} {ε : ℝ} (D : Input P ε) (hε : ε ≤ δ) {i : Supply} (hi : i ∈ L) :
    i.cost ≤ C ∧ ε ∈ Ioc (0:ℝ) i.threshold :=
  ⟨(h.valid i hi).1,D.size.1,hε.trans (h.valid i hi).2⟩

end Curvature.Initial.PacketInput
