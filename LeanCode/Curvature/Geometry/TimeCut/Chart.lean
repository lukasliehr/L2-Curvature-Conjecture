import Curvature.Geometry.TimeCut.Patch

/-!
# Actual half-space charts of a restricted spacetime

The affine change of the first coordinate in each patch puts the
retained side in Euclidean half-space. The remaining three coordinates
are unchanged. Both maps are open partial homeomorphisms on the given
subspace topologies.

See `st:finite-P1:cauchy-restriction`.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.TimeCut
open Harmonic (X)

def pack : Temporal.Model ≃L[ℝ] Model :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => WithLp.toLp 2 (Fin.cons y.1 (fun i : Fin 3 => y.2 i))
      invFun := fun x => (x 0,WithLp.toLp 2 (fun i => x i.succ))
      left_inv := fun _ => rfl
      right_inv := by
        intro x
        ext i
        cases i using Fin.cases <;> rfl
      map_add' := by
        intro x y
        ext i
        cases i using Fin.cases <;> rfl
      map_smul' := by
        intro a y
        ext i
        cases i using Fin.cases <;> rfl }

namespace Patch

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {t : M → ℝ} {K J : Time.Domain}
    {p : Cut t K} (P : Patch I J t K p)

def into (y : Temporal.Model) : Model := pack (P.ε * y.1 + P.shift,y.2)

def out (x : Model) : Temporal.Model :=
  (P.ε * ((pack.symm x).1 - P.shift),(pack.symm x).2)

theorem into_zero (y : Temporal.Model) : P.into y 0 = P.ε * y.1 + P.shift := rfl

theorem into_smooth : ContDiff ℝ ∞ P.into := by
  unfold into
  fun_prop

theorem out_smooth : ContDiff ℝ ∞ P.out := by
  unfold out
  fun_prop

@[simp] theorem out_into (y : Temporal.Model) : P.out (P.into y) = y := by
  rw [out,into,pack.symm_apply_apply]
  simp only [add_sub_cancel_right,← mul_assoc,P.sign,one_mul]

@[simp] theorem into_out (x : Model) : P.into (P.out x) = x := by
  rw [out,into]
  simp only [← mul_assoc,P.sign,one_mul,sub_add_cancel,Prod.mk.eta,pack.apply_symm_apply]

def source : Set (Cut t K) := Subtype.val ⁻¹' (P.flat.e.source ∩ P.flat.e ⁻¹' P.V)

def target : Set Half := (fun x : Half => P.out x.val) ⁻¹' P.V

theorem mem_source : p ∈ P.source := ⟨P.flat.mem,P.center⟩

theorem open_source : IsOpen P.source :=
  (P.flat.continuous.isOpen_inter_preimage P.flat.open_source P.isOpen).preimage continuous_subtype_val

theorem open_target : IsOpen P.target :=
  P.isOpen.preimage (P.out_smooth.continuous.comp continuous_subtype_val)

theorem source_half {q : Cut t K} (hq : q ∈ P.source) :
    0 ≤ P.into (P.flat.e q.val) 0 := by
  rw [P.into_zero,P.side _ hq.2,P.flat.e.left_inv hq.1]
  exact ⟨P.flat.e.map_source hq.1,q.property⟩

theorem target_side {x : Half} (hx : x ∈ P.target) :
    P.out x.val ∈ P.flat.e.target ∧ t (P.flat.e.symm (P.out x.val)) ∈ K.carrier := by
  rw [← P.side _ hx,← P.into_zero,P.into_out]
  exact x.property

open Classical in
def forward (q : Cut t K) : Half :=
  if hq : q ∈ P.source then ⟨P.into (P.flat.e q.val),P.source_half hq⟩ else 0

open Classical in
def backward (x : Half) : Cut t K :=
  if hx : x ∈ P.target then ⟨P.flat.e.symm (P.out x.val),(P.target_side hx).2⟩ else p

theorem forward_apply {q : Cut t K} (hq : q ∈ P.source) :
    (P.forward q).val = P.into (P.flat.e q.val) := by
  rw [forward,dif_pos hq]

theorem backward_apply {x : Half} (hx : x ∈ P.target) :
    (P.backward x).val = P.flat.e.symm (P.out x.val) := by
  rw [backward,dif_pos hx]

theorem forward_target {q : Cut t K} (hq : q ∈ P.source) : P.forward q ∈ P.target := by
  change P.out (P.forward q).val ∈ P.V
  rw [P.forward_apply hq,P.out_into]
  exact hq.2

theorem backward_source {x : Half} (hx : x ∈ P.target) : P.backward x ∈ P.source := by
  have he := (P.target_side hx).1
  change (P.backward x).val ∈ P.flat.e.source ∧ P.flat.e (P.backward x).val ∈ P.V
  rw [P.backward_apply hx,P.flat.e.right_inv he]
  exact ⟨P.flat.e.map_target he,hx⟩

def chart : OpenPartialHomeomorph (Cut t K) Half where
  toFun := P.forward
  invFun := P.backward
  source := P.source
  target := P.target
  map_source' _ := P.forward_target
  map_target' _ := P.backward_source
  left_inv' := by
    intro q hq
    apply Subtype.ext
    rw [P.backward_apply (P.forward_target hq),P.forward_apply hq,P.out_into,P.flat.e.left_inv hq.1]
  right_inv' := by
    intro x hx
    apply Subtype.ext
    rw [P.forward_apply (P.backward_source hx),P.backward_apply hx,
      P.flat.e.right_inv (P.target_side hx).1,P.into_out]
  open_source := P.open_source
  open_target := P.open_target
  continuousOn_toFun := by
    have hi : Topology.IsEmbedding (fun x : Half => x.val) := Topology.IsEmbedding.subtypeVal
    rw [hi.continuousOn_iff]
    exact (P.into_smooth.continuous.comp_continuousOn
      (P.flat.continuous.comp continuous_subtype_val.continuousOn (fun _ h => h.1))).congr
        (fun _ h => P.forward_apply h)
  continuousOn_invFun := by
    rw [Topology.IsEmbedding.subtypeVal.continuousOn_iff]
    exact (P.flat.continuous_inv.comp
      (P.out_smooth.continuous.comp continuous_subtype_val).continuousOn
        (fun _ h => (P.target_side h).1)).congr (fun _ h => P.backward_apply h)

end Patch
end Curvature.TimeCut
