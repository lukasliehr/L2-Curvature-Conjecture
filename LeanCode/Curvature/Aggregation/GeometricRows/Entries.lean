import Curvature.Aggregation.AngularSlots.Products
import Curvature.Aggregation.CapTransfer.SeparatedPair
import Curvature.Aggregation.GeometricRows.Expansion
import Curvature.Aggregation.GeometricRows.Rows

/-!
# Entries of the coefficients in a frame of the slices

For Lemma `st:fd144-1:geometry-degrees`. A point consists of a slab with its compact symbol, a Borel
frame of the slices, a point of the closed slab and two angles with `h > 0`. The entries are the
components of the coefficients attached to the first or to the second angle, of the compact scalars
and their derivatives, and of `k` and `𝔞`, which stand outside. Vectors, linear forms and bilinear
forms have expansions if their components have. The expansions of a bilinear form and of two vectors
give the one of its value.
-/

open Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Aggregation.GeometricRows

open Angular (Space Sphere)
open Angular.Assembled (PairVector)
open CapInputs
open Chart (Form)
open Module (Basis)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Canonical (U V diffN endo endo_pair formTrace logGrad sinSq)
open Optical.NormalData (Event)
open TransportCap (SliceFrame)

/-- The entries of the coefficients at the first angle (`m = 0`) and at the second one, of the
scalars `f, d_P f, Nf` and of the outside factors. -/
inductive Entry
  | field (m : Fin 2) (C : CapField) (I : Fin C.rank → Fin 3)
  | scalar (m : Fin 2) (s : ScalarSlot) (I : Fin s.rank → Fin 3)
  | outside (O : OutsideField) (I : Fin O.rank → Fin 3)

/-- A slab with its symbol and a frame, a point of the closed slab and two angles with `h > 0`. -/
structure PairPoint where
  S : ℝ
  Kg : ℝ
  G : ChartedSlab S Kg
  symbol : SymbolData G
  e : SliceFrame G.slab
  q : Event
  mem : q.1 ∈ Icc 0 S
  θ : Sphere
  θ' : Sphere
  separated : 0 < sinSq G.phase q θ θ'

namespace PairPoint

variable (x : PairPoint)

/-- The two angles. -/
def angle : Fin 2 → Sphere := ![x.θ,x.θ']

/-- The frame at the point. -/
def frame : Basis (Fin 3) ℝ Space := x.e.basis x.q

/-- The components of a vector. -/
def coord (v : Space) (i : Fin 3) : ℝ := x.frame.equivFun v i

theorem coord_eq (v : Space) (i : Fin 3) : x.G.slab.slice x.q v (x.frame i) = x.coord v i :=
  (x.e.ortho x.q x.mem).coord v i

theorem coord_sum (v : Space) : v = ∑ i, x.coord v i • x.frame i :=
  (x.frame.sum_equivFun v).symm

theorem coord_sub (v w : Space) (i : Fin 3) : x.coord (v - w) i = x.coord v i - x.coord w i := by
  simp only [coord,map_sub,Pi.sub_apply]

theorem coord_add (v w : Space) (i : Fin 3) : x.coord (v + w) i = x.coord v i + x.coord w i := by
  simp only [coord,map_add,Pi.add_apply]

theorem coord_smul (r : ℝ) (v : Space) (i : Fin 3) : x.coord (r • v) i = r * x.coord v i := by
  simp only [coord,map_smul,Pi.smul_apply,smul_eq_mul]

theorem coord_frame (i j : Fin 3) : x.coord (x.frame i) j = if i = j then 1 else 0 := by
  rw [← coord_eq]
  exact x.e.ortho x.q x.mem i j

/-- The scalar product in components. -/
theorem product (v w : Space) : x.G.slab.slice x.q v w = ∑ i, x.coord v i * x.coord w i :=
  CapTransfer.frame_product x.e x.mem v w

theorem form_sum (B : Form Space) (v w : Space) :
    B v w = ∑ i, ∑ j, x.coord w j * (B (x.frame i) (x.frame j) * x.coord v i) := by
  conv_lhs => rw [x.coord_sum v,x.coord_sum w]
  simp only [map_sum,map_smul,sum_apply,smul_apply,
    smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem linear_sum (B : Space →L[ℝ] ℝ) (v : Space) :
    B v = ∑ i, B (x.frame i) * x.coord v i := by
  conv_lhs => rw [x.coord_sum v]
  simp only [map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The trace of a bilinear form in the frame. -/
theorem trace_sum (B : Form Space) :
    formTrace x.G.slab x.q B = ∑ i, B (x.frame i) (x.frame i) := by
  rw [formTrace,LinearMap.trace_eq_matrix_trace ℝ x.frame,Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
  refine (x.coord_eq _ i).symm.trans ?_
  exact endo_pair (D := x.G.slab) x.mem B (x.frame i) (x.frame i)

end PairPoint

/-- The value of an entry at a point. -/
def Entry.value : Entry → PairPoint → ℝ
  | .field m C I, x => x.G.tensor C x.q (x.angle m) fun i => x.frame (I i)
  | .scalar m s I, x => x.symbol.scalarTensor s x.q (x.angle m) fun i => x.frame (I i)
  | .outside .k I, x => two (x.G.slab.k x.q) fun i => x.frame (I i)
  | .outside .acc I, x => one (x.G.slab.slice x.q (logGrad x.G.slab x.q)) fun i => x.frame (I i)

/-- The entries are the components of the arrays used in the cap estimates. -/
theorem Entry.value_arrays (x : PairPoint) :
    (∀ m C I, x.G.array x.e C x.q (x.angle m) I = ((Entry.field m C I).value x : ℂ)) ∧
    (∀ m s I, x.symbol.scalarArray x.e s x.q (x.angle m) I = ((Entry.scalar m s I).value x : ℂ)) ∧
    ∀ O I, x.G.outsideArray x.e O x.q I = ((Entry.outside O I).value x : ℂ) :=
  ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun O I => by cases O <;> rfl⟩

/-- The components of the two normals. -/
def normals : NormalPairs PairPoint where
  n x i := x.coord (x.G.N x.q x.θ) i
  n' x i := x.coord (x.G.N x.q x.θ') i
  unit x := by
    simp only [pow_two]
    exact (x.product _ _).symm.trans (PhaseSlab.normal_unit x.G.phase x.mem (mem_univ x.θ))
  unit' x := by
    simp only [pow_two]
    exact (x.product _ _).symm.trans (PhaseSlab.normal_unit x.G.phase x.mem (mem_univ x.θ'))
  separated x := by
    rw [← x.product]
    exact x.separated

/-! ### Expansions of vectors and forms -/

/-- Expansions in the entries of the coefficients. -/
abbrev Ex (c : List (Set Entry)) (d : ℤ) (f : PairPoint → ℝ) : Prop :=
  Expands normals Entry.value c d f

/-- Expansions of the components of a vector. -/
def VecEx (c : List (Set Entry)) (d : ℤ) (X : PairPoint → Space) : Prop :=
  ∀ i, Ex c d fun x => x.coord (X x) i

/-- Expansions of the entries of a linear form. -/
def LinEx (c : List (Set Entry)) (d : ℤ) (L : PairPoint → Space →L[ℝ] ℝ) : Prop :=
  ∀ i, Ex c d fun x => L x (x.frame i)

/-- Expansions of the entries of a bilinear form. -/
def FormEx (c : List (Set Entry)) (d : ℤ) (B : PairPoint → Form Space) : Prop :=
  ∀ i j, Ex c d fun x => B x (x.frame i) (x.frame j)

section Calculus

variable {c c' : List (Set Entry)} {d d' d'' : ℤ} {X Y : PairPoint → Space}
    {L : PairPoint → Space →L[ℝ] ℝ} {A B : PairPoint → Form Space}

theorem VecEx.sub (hX : VecEx c d X) (hY : VecEx c d Y) : VecEx c d fun x => X x - Y x :=
  fun i => ((hX i).sub (hY i)).congr fun x => x.coord_sub _ _ i

theorem VecEx.add (hX : VecEx c d X) (hY : VecEx c d Y) : VecEx c d fun x => X x + Y x :=
  fun i => ((hX i).add (hY i)).congr fun x => x.coord_add _ _ i

theorem VecEx.neg (hX : VecEx c d X) : VecEx c d fun x => -X x :=
  fun i => (hX i).neg.congr fun x => by
    change x.coord (-X x) i = _
    rw [← neg_one_smul ℝ (X x),x.coord_smul,neg_one_mul]

/-- The product with a scalar function without coefficients. -/
theorem VecEx.smul {f : PairPoint → ℝ} (hf : Ex [] d f) (hX : VecEx c d' X) :
    VecEx c (d + d') fun x => f x • X x :=
  fun i => (hf.mul (hX i)).congr fun x => x.coord_smul _ _ i

theorem VecEx.le (hX : VecEx c d X) (h : d ≤ d') : VecEx c d' X := fun i => (hX i).le h

theorem FormEx.sub (hA : FormEx c d A) (hB : FormEx c d B) : FormEx c d fun x => A x - B x :=
  fun i j => (hA i j).sub (hB i j)

theorem FormEx.add (hA : FormEx c d A) (hB : FormEx c d B) : FormEx c d fun x => A x + B x :=
  fun i j => (hA i j).add (hB i j)

/-- The value of a bilinear form, where the second vector contains no coefficient. -/
theorem FormEx.value (hB : FormEx c d B) (hX : VecEx c' d' X) (hY : VecEx [] d'' Y) :
    Ex (c ++ c') (d'' + (d + d')) fun x => B x (X x) (Y x) :=
  (Expands.sum Finset.univ fun i _ => Expands.sum Finset.univ fun j _ =>
    (hY j).mul ((hB i j).mul (hX i))).congr fun x => x.form_sum (B x) (X x) (Y x)

theorem LinEx.value (hL : LinEx c d L) (hX : VecEx c' d' X) :
    Ex (c ++ c') (d + d') fun x => L x (X x) :=
  (Expands.sum Finset.univ fun i _ => (hL i).mul (hX i)).congr fun x => x.linear_sum (L x) (X x)

theorem FormEx.trace (hB : FormEx c d B) : Ex c d fun x => formTrace x.G.slab x.q (B x) :=
  (Expands.sum Finset.univ fun i _ => hB i i).congr fun x => x.trace_sum (B x)

/-- The scalar product of two vectors, of which the second one contains no coefficient. -/
theorem VecEx.product (hX : VecEx c d X) (hY : VecEx [] d' Y) :
    Ex c (d' + d) fun x => x.G.slab.slice x.q (X x) (Y x) :=
  (Expands.sum Finset.univ fun i _ => (hY i).mul (hX i)).congr fun x =>
    (x.product _ _).trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

end Calculus

end Curvature.Aggregation.GeometricRows
