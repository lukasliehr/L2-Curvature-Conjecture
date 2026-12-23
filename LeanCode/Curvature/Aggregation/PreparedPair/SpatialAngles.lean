import Curvature.Aggregation.CapTransfer.SeparatedPair
import Curvature.Aggregation.PreparedPair.SpatialValues
import Curvature.Optical.HessianProjection.Second.Spatial

/-!
# The spatial symbol for two angles

The table of Lemma `st:fd137-2:spatial-monomials` for two angles of a phase family on a charted
slab. For real functions `F` and `G` the product `FM` is the sum of the eleven full contractions of
the normal monomials with the array of `F` and a coefficient of the first angle, the array of
`X' = (d_{P'}G)^♯` and a coefficient of the second angle, and an outside coefficient. All components
are taken in one Borel orthonormal frame of the slices.
-/

open Module Set
noncomputable section

namespace Curvature.Aggregation.PreparedPair

open Angular (Space Sphere)
open CapInputs
open CapTransfer (monomial)
open Optical Optical.AngularGeometry
open Optical.NormalData (Event)
open TransportCap (SliceFrame)

variable {S Kg : ℝ} (G : ChartedSlab S Kg)

/-! ### Arrays -/

/-- The array of a real number, with one component. -/
def scalarSlots (r : ℝ) : Slots 0 := WithLp.toLp 2 fun _ => (r : ℂ)

/-- The components of a vector of the slice in the frame. -/
def vectorSlots (e : SliceFrame G.slab) (q : Event) (v : Space) : Slots 1 :=
  WithLp.toLp 2 fun I => (G.slab.slice q v (e.basis q (I 0)) : ℂ)

variable {G}

theorem attach_product (e : SliceFrame G.slab) (q : Event) (θ : Sphere) {r : ℕ} (x : Slots r)
    (L : List CapField) : G.attach e q θ x L = fieldProduct (fun C => G.array e C q θ) x L := by
  induction L with
  | nil => rfl
  | cons C L ih => exact congrArg (tensorProd (G.array e C q θ)) ih

theorem outside_product (e : SliceFrame G.slab) (q : Event) (L : List OutsideField) :
    G.outsideProduct e q L = outsideTensor (fun K => G.outsideArray e K q) L := by
  induction L with
  | nil => rfl
  | cons K L ih => exact congrArg (tensorProd (G.outsideArray e K q)) ih

/-! ### The point -/

variable (G) in
/-- The metric, the normals, the coefficients and `X' = (d_{P'}f)^♯` for two angles. -/
def anglePoint (f : Event → ℝ) (q : Event) (θ θ' : Sphere) : SpatialPoint Space where
  g := G.slab.slice q
  N := G.N q θ
  N' := G.N q θ'
  chi := Canonical.chi G.phase q θ
  zeta := Canonical.zeta G.phase q θ
  d := Canonical.nonaffinity G.phase q θ
  chi' := Canonical.chi G.phase q θ'
  tau' := PhaseSlab.tau G.phase q θ'
  d' := Canonical.nonaffinity G.phase q θ'
  k := G.slab.k q
  acc := Canonical.logGrad G.slab q
  X := Canonical.screenDual G.phase f q θ'

section Slab

variable (e : SliceFrame G.slab)

/-- The components of the arrays of a charted slab. -/
theorem angle_arrays (f : Event → ℝ) (q : Event) (θ θ' : Sphere) :
    (anglePoint G f q θ θ').Arrays (e.basis q) (fun C => G.array e C q θ)
      (fun C => G.array e C q θ') fun K => G.outsideArray e K q where
  chi _ := rfl
  zeta _ := rfl
  d _ := rfl
  chi' _ := rfl
  tau' _ := rfl
  d' _ := rfl
  k _ := rfl
  acc _ := rfl

variable {q : Event} (hq : q.1 ∈ Icc 0 S)
include hq

/-- A vector of the slice is the sum of its components in the frame. -/
theorem frame_sum (v : Space) : v = ∑ i, G.slab.slice q v (e.basis q i) • e.basis q i := by
  refine ((e.basis q).sum_repr v).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  exact congrArg (· • e.basis q i) ((e.ortho q hq).coord v i).symm

omit e in
/-- The scalar `M` is the symbol of the point. -/
theorem angle_symbol (f : Event → ℝ) {θ θ' : Sphere}
    (hN : PhaseSlab.normal G.phase q θ ≠ PhaseSlab.normal G.phase q θ') :
    Canonical.spatialM G.phase f q θ θ' = (anglePoint G f q θ θ').symbol :=
  (Canonical.angles_spatial G.phase f hq (mem_univ θ) (mem_univ θ') hN).2

/-- The table for two arrays `x` and `y` with the components of `F` and of `X'`. -/
theorem angle_expansion (F : ℝ) (f : Event → ℝ) {θ θ' : Sphere}
    (hN : PhaseSlab.normal G.phase q θ ≠ PhaseSlab.normal G.phase q θ') {x : Slots 0}
    {y : Slots 1} (hx : ∀ J, x J = (F : ℂ)) (hy : ∀ J, y J =
      (G.slab.slice q (Canonical.screenDual G.phase f q θ') (e.basis q (J 0)) : ℂ)) :
    ((F * Canonical.spatialM G.phase f q θ θ' : ℝ) : ℂ) = ∑ t : SpatialTerm, (t.coeff : ℂ) *
      t.contraction.toContraction.value (monomial e t.monomial q θ θ')
        (G.attach e q θ x t.first) (G.attach e q θ' y t.second)
          (G.outsideProduct e q t.outside) := by
  have h := (anglePoint G f q θ θ').symbol_value (angle_arrays e f q θ θ') (frame_sum e hq _)
    (frame_sum e hq _) (frame_sum e hq _) hx hy
  rw [angle_symbol hq f hN,h]
  refine Finset.sum_congr rfl fun t _ => congrArg ((t.coeff : ℂ) * ·) ?_
  have hm : (t.monomial.value (fun u v => (anglePoint G f q θ θ').g u v)
      (fun u i => (anglePoint G f q θ θ').g u (e.basis q i)) (anglePoint G f q θ θ').N
        (anglePoint G f q θ θ').N') = monomial e t.monomial q θ θ' := by
    have h₁ : (fun (u : Space) (i : Fin 3) => G.slab.slice q u (e.basis q i)) =
        fun u => (e.basis q).equivFun u :=
      funext fun u => funext fun i => (e.ortho q hq).coord u i
    exact funext fun J => congrArg (fun c => t.monomial.value (fun u v => G.slab.slice q u v) c
      (G.N q θ) (G.N q θ') J) h₁
  rw [SpatialTerm.value,hm,attach_product,attach_product,outside_product]

/-- **Lemma `st:fd137-2:spatial-monomials`**, the table for two angles. For real functions `F` and
`f` of the point and of the angle, the product of `F` at the first angle with the scalar `M` of `f`
at the second angle is a combination of eleven full contractions. The monomials, the contractions
and the coefficients are the ones of `SpatialTerm`, their counts are `SpatialTerm.counts` and their
rows in the table are `SpatialTerm.mem_table`. -/
theorem spatial_table (F f : Event → Sphere → ℝ) {θ θ' : Sphere}
    (hN : PhaseSlab.normal G.phase q θ ≠ PhaseSlab.normal G.phase q θ') :
    ((F q θ * Canonical.spatialM G.phase (fun p => f p θ') q θ θ' : ℝ) : ℂ) =
      ∑ t : SpatialTerm, (t.coeff : ℂ) * t.contraction.toContraction.value
        (monomial e t.monomial q θ θ') (G.attach e q θ (scalarSlots (F q θ)) t.first)
        (G.attach e q θ' (vectorSlots G e q
          (Canonical.screenDual G.phase (fun p => f p θ') q θ')) t.second)
        (G.outsideProduct e q t.outside) :=
  angle_expansion e hq (F q θ) (fun p => f p θ') hN (fun _ => rfl) fun _ => rfl

end Slab

end Curvature.Aggregation.PreparedPair
