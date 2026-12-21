import Curvature.Sharp.Frame.Time.Read

/-!
# Time derivatives in the parallel orthonormal frame

Peel off upper indices by a covector test, then lower indices
by a vector test. At rank zero the assertion is the scalar axiom.
This proves the formula for the full list and all the component
time derivatives, including at the boundary.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Sharp.Frame

variable {K T t : ℝ} {p q p' q' : ℕ}
open SlabField

namespace TimeConnection

variable {A : Slab K T} (D : TimeConnection A)

theorem component {U : SlabField p q} (hU : Smooth T U) (ht : t ∈ Icc 0 T) (x : X)
    (I : Word p) (J : Word q) :
    HasDerivWithinAt (fun s => Tensor.components (A.e s x) p q (U (s,x)) (I,J))
      (Tensor.components (A.e t x) p q (D.D U (t,x)) (I,J)) (Icc 0 T) t := by
  induction p with
  | zero =>
    induction q with
    | zero =>
      simp only [Tensor.scalar_component]
      exact D.scalar hU t ht x
    | succ q ih =>
      have h := ih (Fin.tail J) (hU.down (A.smooth_frame (J 0)))
      rw [D.read_down U hU ht,Fin.cons_self_tail] at h
      exact h.congr (fun _ _ => by rw [A.down_frame,Fin.cons_self_tail])
        (by rw [A.down_frame,Fin.cons_self_tail])
  | succ p ih =>
    have h := ih (hU.up (A.smooth_dualFrame (I 0))) (Fin.tail I)
    rw [D.read_up U hU ht,Fin.cons_self_tail] at h
    exact h.congr (fun s hs => by rw [A.up_frame _ hs,Fin.cons_self_tail])
      (by rw [A.up_frame _ ht,Fin.cons_self_tail])

theorem components_time {U : SlabField p q} (hU : Smooth T U) (ht : t ∈ Icc 0 T) (x : X) :
    HasDerivWithinAt (fun s => components (A.e s x) p q (U (s,x)))
      (components (A.e t x) p q (D.D U (t,x))) (Icc 0 T) t := by
  have hc : HasDerivWithinAt (fun s w => components (A.e s x) p q (U (s,x)) w)
      (fun w => components (A.e t x) p q (D.D U (t,x)) w) (Icc 0 T) t := by
    refine hasDerivWithinAt_pi.mpr fun w => ?_
    obtain ⟨⟨I,J⟩,rfl⟩ := (words p q).surjective w
    change HasDerivWithinAt (fun s => components (A.e s x) p q (U (s,x)) (Fin.append I J))
      (components (A.e t x) p q (D.D U (t,x)) (Fin.append I J)) (Icc 0 T) t
    simp only [components_append]
    exact D.component hU ht x I J
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Word (p+q) => ℝ)).symm
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hc

theorem add {U V : SlabField p q} (hU : Smooth T U) (hV : Smooth T V)
    (ht : t ∈ Icc 0 T) (x : X) :
    D.D (U+V) (t,x) = D.D U (t,x) + D.D V (t,x) := by
  apply (components (A.e t x) p q).injective
  rw [map_add]
  have h := D.components_time (hU.add hV) ht x
  simp only [Pi.add_apply,map_add] at h
  exact (h.derivWithin (uniqueDiffOn_Icc A.time.1 _ ht)).symm.trans
    (((D.components_time hU ht x).add (D.components_time hV ht x)).derivWithin
      (uniqueDiffOn_Icc A.time.1 _ ht))

theorem smul {U : SlabField p q} (hU : Smooth T U) (r : ℝ)
    (ht : t ∈ Icc 0 T) (x : X) : D.D (r • U) (t,x) = r • D.D U (t,x) := by
  apply (components (A.e t x) p q).injective
  rw [map_smul]
  have h := D.components_time (hU.smul r) ht x
  simp only [Pi.smul_apply,map_smul] at h
  exact (h.derivWithin (uniqueDiffOn_Icc A.time.1 _ ht)).symm.trans
    (((D.components_time hU ht x).const_smul r).derivWithin (uniqueDiffOn_Icc A.time.1 _ ht))

theorem unique (D' : TimeConnection A) {U : SlabField p q} (hU : Smooth T U)
    (ht : t ∈ Icc 0 T) (x : X) : D.D U (t,x) = D'.D U (t,x) := by
  apply (components (A.e t x) p q).injective
  exact ((D.components_time hU ht x).derivWithin (uniqueDiffOn_Icc A.time.1 _ ht)).symm.trans
    ((D'.components_time hU ht x).derivWithin (uniqueDiffOn_Icc A.time.1 _ ht))

end TimeConnection
end Curvature.Sharp.Frame
