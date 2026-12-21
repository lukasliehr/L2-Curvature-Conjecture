import Curvature.Heat.WeakGradient.Components.Weak
import Curvature.Heat.WeakGradient.Components.Local

/-!
# Local H¹ regularity in every smooth orthonormal frame

Lemma 22.11(5) (`st:heat-a:form-domain`). The component theorem
applies separately to every member of any smooth local complex frame.
The expression for the weak partial uses the derivative of the frame
section, so this statement does not need orthonormality.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Heat.Plane.BundleData
open Sobolev (axis HasWeakDeriv)

variable (B : BundleData) {c : ℝ} (P : Comparable c)
    {F : B.H P} {G : B.G P}

/-- For all smooth local sections `s`, the scalar pairing with `F` and
the indicated weak coordinate derivative are square integrable on
every compact subset of their domain. -/
theorem component_local (h : B.Weak P F G) {U : Opens X} {s : B.Section}
    (hs : B.SmoothOn s U) (i : Fin 2) :
    let f := fun x => ⟪B.coords.encode s x,F x⟫_ℂ
    let d := fun x => ⟪B.coords.encode s x,P.row G i x⟫_ℂ +
      ⟪B.coords.encode (fun y => B.cov s y i) x,F x⟫_ℂ
    HasWeakDeriv volume U [axis i] f d ∧
      ∀ K ⊆ (U : Set X), IsCompact K →
        MemLp f 2 (volume.restrict K) ∧ MemLp d 2 (volume.restrict K) := by
  intro f d
  apply local_weak
  intro K hk hK
  obtain ⟨t,ht⟩ := B.local_test U.isOpen hs hK hk
  have hf := P.memLp_iff.mp (Lp.memLp F)
  have hg := P.row_memLp (P.memLp_iff.mp (Lp.memLp G)) i
  refine ⟨_,_,B.component_mem P t hf,
    (B.component_mem P t hg).add (B.component_mem P (B.testRow t i) hf),
    B.component_weak P h t i,?_,?_⟩
  · intro x hx
    dsimp only [f]
    rw [B.encode,B.encode,(ht x hx).1]
  · intro x hx
    dsimp only [d,Pi.add_apply,testRow]
    rw [B.encode,B.encode,B.encode,B.encode,(ht x hx).1,(ht x hx).2]

end Curvature.Heat.Plane.BundleData
