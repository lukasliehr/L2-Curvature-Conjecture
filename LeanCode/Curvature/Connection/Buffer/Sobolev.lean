import Curvature.Connection.Buffer.Jets
import Curvature.Einstein.State.Graph.Isometry

/-!
# Real Sobolev classes with the sum of L² partial norms

Definition 39.6 and Lemma 39.7. The graph contains each multi-index
once. The Fourier encoding and decoding use the already constructed
real subspace. The decoding on the whole tuple gives a continuous
projection onto the graph. The norm on that graph remains the sum norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Connection.Buffer

open Weighted (X JetIndex)
open Sobolev (L2Class Hs HasWeakPartial)
open Einstein.Iteration (Order)
open Einstein.Iteration.Graph (part weak decode decode_part)

variable {r : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

def encode (r : ℕ) : Order E r →L[ℝ] Tuple r (L2Class 3 E) :=
  join fun α => part r α.val

def recover (r : ℕ) : Tuple r (L2Class 3 E) →L[ℝ] Order E r :=
  (decode r).comp (PiLp.continuousLinearEquiv 1 ℝ
    (fun _ : JetIndex r => L2Class 3 E)).toContinuousLinearMap

theorem recover_encode (u : Order E r) : recover r (encode r u) = u := decode_part u

def H (r : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    Submodule ℝ (Tuple r (L2Class 3 E)) :=
  (encode (E := E) r).range

namespace H

theorem closed (r : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : IsClosed (H r E : Set (Tuple r (L2Class 3 E))) := by
  have he : (H r E : Set (Tuple r (L2Class 3 E))) = {u | encode r (recover r u) = u} := by
    ext u
    constructor
    · rintro ⟨w,rfl⟩
      exact congrArg (encode r) (recover_encode w)
    · exact fun h => ⟨recover r u,h⟩
  rw [he]
  exact isClosed_eq ((encode r).continuous.comp (recover r).continuous) continuous_id

instance complete : CompleteSpace (H r E) := by
  letI := FiniteDimensional.complete ℝ E
  exact (closed r E).isComplete.completeSpace_coe

def read (α : JetIndex r) : H r E →L[ℝ] L2Class 3 E :=
  (project α).comp (H r E).subtypeL

def value (r : ℕ) : H r E →L[ℝ] L2Class 3 E := read (zero r)

def fourier (r : ℕ) : H r E →L[ℝ] Order E r :=
  (recover r).comp (H r E).subtypeL

def ofFourier (r : ℕ) : Order E r →L[ℝ] H r E :=
  (encode r).codRestrict _ (fun u => ⟨u,rfl⟩)

theorem ofFourier_fourier (u : H r E) : ofFourier r (fourier r u) = u := by
  obtain ⟨u,w,rfl⟩ := u
  exact Subtype.ext (congrArg (encode r) (recover_encode w))

theorem formula (u : H r E) (α : JetIndex r) : part r α.val (fourier r u) = read α u :=
  congrArg (read α) (ofFourier_fourier u)

theorem physical (u : H r E) : Hs.realPhysical (Nat.cast_nonneg r) (fourier r u) = value r u := by
  letI := FiniteDimensional.complete ℝ E
  have h := weak (zero r).property (fourier r u)
  rw [formula] at h
  apply Lp.ext
  simpa only [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] using!
    (Sobolev.weakPartial_zero_iff.mp h).2

theorem weak_partial (u : H r E) (α : JetIndex r) :
    HasWeakPartial ⊤ α.val (value r u) (read α u) := by
  rw [← physical,← formula]
  exact weak α.property _

theorem mem_iff (u : Tuple r (L2Class 3 E)) :
    u ∈ H r E ↔ ∀ α : JetIndex r, HasWeakPartial ⊤ α.val (u (zero r)) (u α) := by
  letI := FiniteDimensional.complete ℝ E
  refine ⟨fun h α => weak_partial ⟨u,h⟩ α,fun h => ?_⟩
  obtain ⟨w,hw⟩ := (Hs.mem_real_integer_iff r (u (zero r))).mpr
    (fun α ha => ⟨u ⟨α,ha⟩,h ⟨α,ha⟩⟩)
  refine ⟨w,PiLp.ext fun α => Lp.ext ?_⟩
  have he := weak α.property w
  rw [hw] at he
  simpa only [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] using! he.unique (h α)

theorem exists_iff (r : ℕ) (f : L2Class 3 E) :
    (∃ u : H r E, value r u = f) ↔ Sobolev.HasL2Partials r f := by
  refine ⟨?_,fun h => ?_⟩
  · rintro ⟨u,rfl⟩ α ha
    exact ⟨_,weak_partial u ⟨α,ha⟩⟩
  · obtain ⟨w,hw⟩ := (Hs.mem_real_integer_iff r f).mpr h
    refine ⟨ofFourier r w,?_⟩
    rw [← physical]
    change Hs.realPhysical _ (recover r (encode r w)) = _
    rw [recover_encode,hw]

theorem ext {u v : H r E} (h : value r u = value r v) : u = v := by
  rw [← physical,← physical] at h
  exact (ofFourier_fourier u).symm.trans ((congrArg (ofFourier r)
    (Hs.realPhysical_injective _ h)).trans (ofFourier_fourier v))

theorem norm_eq (u : H r E) : ‖u‖ = ∑ α, ‖read α u‖ := PiLp.norm_eq_of_L1 u.val

set_option maxHeartbeats 500000 in
theorem bounds (u : H r E) :
    ‖u‖ ≤ Real.sqrt (Fintype.card (JetIndex r)) * ‖fourier r u‖ ∧
    ‖fourier r u‖ ≤ 2^r * ‖u‖ := by
  have h := Hs.real_integer_norm_bounds (u := fourier r u) (g := fun α => part r α (fourier r u))
    (fun _ ha => weak ha _)
  rw [← Finset.sum_coe_sort (Sobolev.indices 3 r)] at h
  simp only [formula, Nat.cast_ofNat,show (3:ℝ)+1 = 4 by norm_num] at h
  rw [norm_eq]
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have he := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : JetIndex r => (1:ℝ))
      (fun α => ‖read α u‖)
    simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at he
    exact he.trans (mul_le_mul_of_nonneg_left h.1 (by positivity))
  · apply le_of_sq_le_sq _ (by positivity)
    have he : ((2:ℝ)^r)^2 = 4^r := by rw [← pow_mul,mul_comm r 2,pow_mul]; norm_num
    rw [mul_pow,he]
    exact h.2.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _) (by positivity))

end H
end Curvature.Connection.Buffer
