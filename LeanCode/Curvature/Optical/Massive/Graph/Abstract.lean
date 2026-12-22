import Curvature.Optical.Hodge.Operators.Core
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The two shifts and the adjoint of a symmetric core

Use the orthogonal graph characterization to pass the test identity
to the closure. Surjectivity with the opposite sign then separates
any two proposed preimages, even when one belongs only to the adjoint
domain. This proves equality with the maximal adjoint and the adjoint
identity of the two bounded inverses.
-/

open Filter Set
open scoped InnerProductSpace ComplexConjugate
noncomputable section

namespace Curvature.Optical.Massive

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →ₗ.[ℂ] H}

namespace Shift

variable (hd : Dense (T.domain : Set H)) (hs : T.IsFormalAdjoint T)
include hd hs

theorem closable : T.IsClosable :=
  (LinearPMap.adjoint_isClosed hd).isClosable.leIsClosable (hs.le_adjoint hd)

theorem subgraph : T.closure.graph ≤ T.adjoint.graph := by
  rw [← (closable hd hs).graph_closure_eq_closure_graph]
  exact closure_minimal (LinearPMap.le_graph_of_le (hs.le_adjoint hd)) (LinearPMap.adjoint_isClosed hd)

theorem pair {x y : H} (h : (x,y) ∈ T.adjoint.graph) (u : T.closure.domain) :
    ⟪T.closure u,x⟫_ℂ = ⟪u.val,y⟫_ℂ := by
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hd,Submodule.mem_adjoint_iff] at h
  have he : closure (T.graph : Set (H × H)) ⊆
      {z : H × H | ⟪z.2,x⟫_ℂ = ⟪z.1,y⟫_ℂ} := by
    refine closure_minimal ?_ (isClosed_eq (continuous_snd.inner continuous_const)
      (continuous_fst.inner continuous_const))
    rintro ⟨v,w⟩ hw
    exact sub_eq_zero.mp (h v w hw)
  have hc := T.closure.mem_graph u
  rw [← (closable hd hs).graph_closure_eq_closure_graph] at hc
  exact he hc

theorem pair_shift {x y : H} (h : (x,y) ∈ T.adjoint.graph) (u : T.closure.domain) (c : ℂ) :
    ⟪shift T.closure c u,x⟫_ℂ = ⟪u.val,y + conj c • x⟫_ℂ := by
  rw [shift_apply,inner_add_left,inner_smul_left,inner_add_right,inner_smul_right,
    pair hd hs h]

theorem closure_adjoint : T.closure.adjoint = T.adjoint := by
  have hD : Dense (T.closure.domain : Set H) := hd.mono T.le_closure.1
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hD]
  apply SetLike.ext
  rintro ⟨x,y⟩
  rw [Submodule.mem_adjoint_iff]
  constructor
  · intro h
    rw [LinearPMap.adjoint_graph_eq_graph_adjoint hd,Submodule.mem_adjoint_iff]
    exact fun a b hab => h a b (LinearPMap.le_graph_of_le T.le_closure hab)
  · intro h a b hab
    obtain ⟨v,ha,hb⟩ := T.closure.mem_graph_iff.mp hab
    exact sub_eq_zero.mpr (by rw [← show v.val = a from ha,← show T.closure v = b from hb]
                              exact pair hd hs h v)

theorem injective (c : ℂ) (h : Function.Surjective (shift T.closure (conj c))) :
    Function.Injective (shift T.closure c) := by
  intro u v he
  apply Subtype.ext
  apply ext_inner_left ℂ
  intro x
  obtain ⟨w,rfl⟩ := h x
  have hu := subgraph hd hs (T.closure.mem_graph u)
  have hv := subgraph hd hs (T.closure.mem_graph v)
  rw [pair_shift hd hs hu,pair_shift hd hs hv,starRingEnd_self_apply]
  exact congrArg (fun z => ⟪w.val,z⟫_ℂ) he

theorem maximal (hp : Function.Surjective (shift T.closure Complex.I))
    (hm : Function.Surjective (shift T.closure (-Complex.I))) :
    T.adjoint = T.closure := by
  apply LinearPMap.eq_of_eq_graph
  refine le_antisymm ?_ (subgraph hd hs)
  rintro ⟨x,y⟩ h
  obtain ⟨u,hu⟩ := hp (y + Complex.I • x)
  have he : u.val = x := by
    apply ext_inner_left ℂ
    intro z
    obtain ⟨v,rfl⟩ := hm z
    have hg := subgraph hd hs (T.closure.mem_graph u)
    rw [pair_shift hd hs hg,pair_shift hd hs h,map_neg,Complex.conj_I,neg_neg]
    exact congrArg (fun w => ⟪v.val,w⟫_ℂ) hu
  refine T.closure.mem_graph_iff.mpr ⟨u,he,?_⟩
  rw [shift_apply,he] at hu
  exact add_right_cancel hu

theorem inverses (P N : H →L[ℂ] H)
    (hp : ∀ x, (P x,x) ∈ (shift T.closure Complex.I).graph)
    (hm : ∀ x, (N x,x) ∈ (shift T.closure (-Complex.I)).graph) :
    ContinuousLinearMap.adjoint P = N := by
  ext x
  apply ext_inner_left ℂ
  intro y
  obtain ⟨u,hu,hu'⟩ := (shift T.closure Complex.I).mem_graph_iff.mp (hp y)
  obtain ⟨v,hv,hv'⟩ := (shift T.closure (-Complex.I)).mem_graph_iff.mp (hm x)
  have h := pair_shift hd hs (subgraph hd hs (T.closure.mem_graph v)) u Complex.I
  rw [Complex.conj_I] at h
  rw [ContinuousLinearMap.adjoint_inner_right,← show u.val = P y from hu,
    ← show v.val = N x from hv,← show shift T.closure Complex.I u = y from hu',
    ← show shift T.closure (-Complex.I) v = x from hv']
  exact h.symm

theorem graph (hp : Function.Surjective (shift T.closure Complex.I))
    (hm : Function.Surjective (shift T.closure (-Complex.I))) :
    IsSelfAdjoint T.closure ∧ T.adjoint = T.closure ∧
    Function.Bijective (shift T.closure Complex.I) ∧
    Function.Bijective (shift T.closure (-Complex.I)) := by
  have he := maximal hd hs hp hm
  exact ⟨LinearPMap.isSelfAdjoint_def.mpr ((closure_adjoint hd hs).trans he),he,
    ⟨injective hd hs _ (by rw [Complex.conj_I]; exact hm),hp⟩,⟨injective hd hs _ (by rw [map_neg,Complex.conj_I,neg_neg]; exact hp),hm⟩⟩

end Shift
end Curvature.Optical.Massive
