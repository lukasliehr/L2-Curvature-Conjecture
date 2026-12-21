import Curvature.Sharp.Frame.Time.Basic

/-!
# Insertion of a vector or covector

The selected slot is the first of its kind. The new testing
factor is appended on the right, and contracted against that
slot. The remaining indices keep their order.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Sharp.Frame

variable {K T t : ℝ} {p q p' q' : ℕ}

namespace SlabField

def down (U : SlabField p (q+1)) (Y : SlabField 1 0) : SlabField p q :=
  contract (Fin.last p) 0 (product (p:=p) (q:=q+1) (p':=1) (q':=0) U Y)

def up (U : SlabField (p+1) q) (Y : SlabField 0 1) : SlabField p q :=
  contract 0 (Fin.last q) (product (p:=p+1) (q:=q) (p':=0) (q':=1) U Y)

abbrev single (i : Fin 2) : Word 1 := Fin.cons i Fin.elim0

private theorem append_zero (u : Word p) : Fin.append u (Fin.elim0 : Word 0) = u := by
  rw [Fin.append_elim0]
  rfl

theorem down_components (e : Basis₂) (U : SlabField p (q+1)) (Y : SlabField 1 0)
    (z : ℝ × X) (I : Word p) (J : Word q) :
    Tensor.components e p q (down U Y z) (I,J) = ∑ a,
      Tensor.components e p (q+1) (U z) (I,Fin.cons a J) *
      Tensor.components e 1 0 (Y z) (single a,Fin.elim0) := by
  rw [down,contract,Tensor.contract_components]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fin.insertNth_last',Fin.insertNth_zero',Fin.snoc_eq_append]
  simpa only [append_zero] using! Tensor.product_components e (U z) (Y z) I
    (single a) (Fin.cons a J) Fin.elim0

theorem up_components (e : Basis₂) (U : SlabField (p+1) q) (Y : SlabField 0 1)
    (z : ℝ × X) (I : Word p) (J : Word q) :
    Tensor.components e p q (up U Y z) (I,J) = ∑ a,
      Tensor.components e (p+1) q (U z) (Fin.cons a I,J) *
      Tensor.components e 0 1 (Y z) (Fin.elim0,single a) := by
  rw [up,contract,Tensor.contract_components]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fin.insertNth_zero',Fin.insertNth_last',Fin.snoc_eq_append]
  simpa only [append_zero] using! Tensor.product_components e (U z) (Y z) (Fin.cons a I)
    Fin.elim0 J (single a)

end SlabField
open SlabField

theorem Smooth.down {U : SlabField p (q+1)} {Y : SlabField 1 0}
    (hu : Smooth T U) (hy : Smooth T Y) : Smooth T (down U Y) :=
  (hu.product hy).contract (Fin.last p) 0

theorem Smooth.up {U : SlabField (p+1) q} {Y : SlabField 0 1}
    (hu : Smooth T U) (hy : Smooth T Y) : Smooth T (up U Y) :=
  (hu.product hy).contract 0 (Fin.last q)

namespace TimeConnection

variable {A : Slab K T} (D : TimeConnection A)

theorem down_rule {U : SlabField p (q+1)} {Y : SlabField 1 0}
    (hu : Smooth T U) (hy : Smooth T Y) (ht : t ∈ Icc 0 T) (x : X) :
    D.D (down U Y) (t,x) = down (D.D U) Y (t,x) + down U (D.D Y) (t,x) := by
  have hm : Smooth T (SlabField.product U Y) := hu.product hy
  exact (D.contract (p := p) (q := q) hm (Fin.last p) 0 t ht x).trans
    ((congrArg (Tensor.contract (Fin.last p) 0) (D.product hu hy t ht x)).trans (map_add _ _ _))

theorem up_rule {U : SlabField (p+1) q} {Y : SlabField 0 1}
    (hu : Smooth T U) (hy : Smooth T Y) (ht : t ∈ Icc 0 T) (x : X) :
    D.D (up U Y) (t,x) = up (D.D U) Y (t,x) + up U (D.D Y) (t,x) := by
  have hm : Smooth T (SlabField.product U Y) := hu.product hy
  exact (D.contract (p := p) (q := q) hm 0 (Fin.last q) t ht x).trans
    ((congrArg (Tensor.contract 0 (Fin.last q)) (D.product hu hy t ht x)).trans (map_add _ _ _))

theorem down_parallel {U : SlabField p (q+1)} {Y : SlabField 1 0}
    (hu : Smooth T U) (hy : Smooth T Y) (ht : t ∈ Icc 0 T) (x : X)
    (hp : D.D Y (t,x) = 0) :
    D.D (down U Y) (t,x) = down (D.D U) Y (t,x) := by
  rw [D.down_rule hu hy ht]
  simp [down,SlabField.contract,SlabField.product,hp,Tensor.product]

theorem up_parallel {U : SlabField (p+1) q} {Y : SlabField 0 1}
    (hu : Smooth T U) (hy : Smooth T Y) (ht : t ∈ Icc 0 T) (x : X)
    (hp : D.D Y (t,x) = 0) :
    D.D (up U Y) (t,x) = up (D.D U) Y (t,x) := by
  rw [D.up_rule hu hy ht]
  simp [up,SlabField.contract,SlabField.product,hp,Tensor.product]

end TimeConnection
end Curvature.Sharp.Frame
