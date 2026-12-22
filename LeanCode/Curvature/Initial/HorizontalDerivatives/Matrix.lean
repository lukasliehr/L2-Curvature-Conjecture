import Curvature.Initial.HorizontalCalculus.Rows
import Curvature.Initial.BranchProducts.Derivative

/-!
# Coordinate differential and matrix multipliers on a leaf

Use the bilinear distribution action of the horizontal classes.
The output component norm is the sum of the Sobolev norms.
-/

open Filter MeasureTheory Set
open scoped Matrix
open scoped ENNReal Real ContDiff Topology Distributions SchwartzMap RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalDerivatives
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box frame)
open RicciCoordinates (form field Mat)
open Sobolev (Hs axis sum_coord_axis)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply schwartz)
open ForcedStrip (Phase)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Leaf (Row rowSize CompactTest Smooth SmoothRow CVec Tangent pull hRow hSize RepresentsC)
open ForcedStrip.Measurable (testMap dense)
open HorizontalCalculus (LeafData Coeff)
open PlanarMultipliers (Action)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
open HorizontalCalculus (Mult Scalar row_eq total total_nonneg)
open ForcedStrip.Leaf (Charts Acts)
open Horizontal.FourierDerivative (derivative part)
open IncomingMultipliers (embed)


variable {ι κ : Type} [Fintype ι] [Fintype κ] {b D : ℝ}

def product (a : κ → ι → Scalar) (f : ι → Scalar) : κ → Scalar :=
  fun i y => ∑ j, a i j y * f j y

omit [Fintype κ] in
theorem product_charts {a : κ → ι → Scalar} (ha : ∀ i j, Mult (a i j) b D)
    {f : ι → Scalar} {z : Row ι b} (hf : Charts f z) :
    Charts (product a f) (HorizontalCalculus.Rows.matrix ha z) := by
  refine ⟨fun i => ContDiff.sum fun j _ => (ha i j).smooth.mul (hf.1 j),?_⟩
  exact fun i => HorizontalCalculus.Rows.smooth (ha i) hf

def differential (b : ℝ) : Horizontal b →L[ℂ] Row (Fin 2) (b-1) :=
  ContinuousLinearMap.pi fun i => derivative b i

theorem differential_bound (z : Horizontal b) :
    rowSize (differential b z) ≤ 2 * ‖z‖ₑ := by
  have he (i : Fin 2) : ‖differential b z i‖ₑ ≤ ‖z‖ₑ :=
    enorm_le_iff_norm_le.mpr (((derivative b i).le_of_opNorm_le
      (Horizontal.FourierDerivative.norm_le _ _) z).trans_eq (one_mul _))
  rw [rowSize,Fin.sum_univ_two,two_mul]
  exact add_le_add (he _) (he _)

theorem differential_charts {z : Horizontal b} {f : Scalar}
    (hs : ContDiff ℝ (∞:ℕ∞ω) f) (hf : Represents f z) :
    Charts (fun i => part i f) (differential b z) :=
  ⟨fun i => BranchProducts.part_smooth i hs,fun i => BranchProducts.derivative_rep i hf hs⟩

variable {C ε d : ℝ} {g : Field} {F : Phase} {w : Sphere} {s : ℝ}
    (h : LeafData C ε d g F w s)

def liftMatrix (F : Phase) (w : Sphere) (s : ℝ) (i : Fin 3) (j : Fin 2) : Scalar :=
  embed fun y => F.push w s y (axis j) i

def inverseMatrix (F : Phase) (g : Field) (w : Sphere) (s : ℝ) (j k : Fin 2) : Scalar :=
  embed fun y => (F.gamma g w s y)⁻¹ j k

include h in
theorem lift_coeff (hb : |b| ≤ 3/2) (i j) : Mult (liftMatrix F w s i j) b C :=
  Mult.of_coeff (h.column j i) hb

include h in
theorem inverse_coeff (hb : |b| ≤ 3/2) (j k) : Mult (inverseMatrix F g w s j k) b C :=
  Mult.of_coeff (h.inverse j k) hb

def liftRow (hb : |b| ≤ 3/2) : Row (Fin 2) b →L[ℂ] Row (Fin 3) b :=
  HorizontalCalculus.Rows.matrix (lift_coeff h hb)

theorem lift_bound (hb : |b| ≤ 3/2) (z : Row (Fin 2) b) :
    rowSize (liftRow h hb z) ≤ ENNReal.ofReal (3*C) * rowSize z := by
  simpa only [Fintype.card_fin,Nat.cast_ofNat] using!
    HorizontalCalculus.Rows.matrix_bound (lift_coeff h hb) z

theorem lift_charts (hb : |b| ≤ 3/2) {f : Fin 2 → Scalar} {z : Row (Fin 2) b}
    (hf : Charts f z) : Charts (product (liftMatrix F w s) f) (liftRow h hb z) :=
  product_charts (lift_coeff h hb) hf

def raiseRow (hb : |b| ≤ 3/2) : Row (Fin 2) b →L[ℂ] Row (Fin 2) b :=
  HorizontalCalculus.Rows.matrix (inverse_coeff h hb)

theorem raise_bound (hb : |b| ≤ 3/2) (z : Row (Fin 2) b) :
    rowSize (raiseRow h hb z) ≤ ENNReal.ofReal (2*C) * rowSize z := by
  simpa only [Fintype.card_fin,Nat.cast_ofNat] using!
    HorizontalCalculus.Rows.matrix_bound (inverse_coeff h hb) z

theorem raise_charts (hb : |b| ≤ 3/2) {f : Fin 2 → Scalar} {z : Row (Fin 2) b}
    (hf : Charts f z) : Charts (product (inverseMatrix F g w s) f) (raiseRow h hb z) :=
  product_charts (inverse_coeff h hb) hf

end Curvature.Initial.HorizontalDerivatives
