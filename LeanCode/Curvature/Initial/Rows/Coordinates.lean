import Curvature.Initial.Rows.Real

/-!
# Cartesian contractions of the geometric factors

For `st:fd084-1:scalar-rows` both metric matrices are allowed in
direction polynomials. Take the coordinate sums only after
covariantly differentiating the contracted fields.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Rows
open Parabolic.Graph (Ambient)
open RicciCoordinates (axis)
open Side Kind

def V0 (v : Vector) : Prop := ∀ i : I, Coeff (fun p => v p i)
def V1 (v : Vector) : Prop := ∀ i : I, Geo (fun p => v p i)
def B1 (T : Form) : Prop := ∀ i j : I, Geo (fun p => T p (axis i) (axis j))

theorem axes (T : Chart.Form Ambient) (v w : Ambient) :
    T v w = ∑ i, ∑ j, v i * w j * T (axis i) (axis j) := by
  conv_lhs => rw [← (RicciCoordinates.basis 3).sum_repr v,← (RicciCoordinates.basis 3).sum_repr w]
  simp only [RicciCoordinates.basis_apply,RicciCoordinates.basis_repr,map_sum,map_smul,
    sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem dot_axes (p : Point) (v w : Ambient) :
    p.M.dot p.x v w = ∑ i, ∑ j, p.M.g p.x i j * (v i * w j) :=
  RicciCoordinates.form_apply _ v w

variable {v w : Vector} {f : RealValue} {T : Form}

theorem V0.axis (i : I) : V0 (fun _ => RicciCoordinates.axis i) :=
  fun _ => Coeff.const _

theorem V0.direction (s : Side) : V0 (fun p => p.direction s p.x) :=
  fun i => Coeff.var (.U s i)

theorem V0.N (s : Side) : V0 (fun p => (p.phase s).N p.x) :=
  fun i => Coeff.var (.normal s i)

theorem V0.R : V0 (fun p => p.D.R p.d p.x) :=
  fun i => Coeff.var (.R i)

theorem V1.alpha (s : Side) : V1 (fun p => (p.phase s).alpha p.x) := Rows.alpha s

theorem V0.dot (hv : V0 v) (hw : V0 w) : Coeff (fun p => p.M.dot p.x (v p) (w p)) := by
  simp_rw [dot_axes]
  exact Coeff.sum fun i => Coeff.sum fun j =>
    (Coeff.var (.metric i j)).mul ((hv i).mul (hw j))

theorem V1.dot (hv : V1 v) (hw : V0 w) : Geo (fun p => p.M.dot p.x (v p) (w p)) := by
  simp_rw [dot_axes]
  exact Geo.sum fun i => Geo.sum fun j => ((hv i).right (hw j)).left (.var (.metric i j))

theorem V0.dot_first (hv : V0 v) (hw : V1 w) : Geo (fun p => p.M.dot p.x (v p) (w p)) :=
  (hw.dot hv).congr fun p => p.M.symmetric p.mem.1 _ _

theorem V1.dot_first (hv : V1 v) (hw : V1 w) : Quadratic (fun p => p.M.dot p.x (v p) (w p)) := by
  simp_rw [dot_axes]
  exact Quadratic.sum fun i => Quadratic.sum fun j =>
    ((hv i).product (hw j)).left (.var (.metric i j))

theorem V1.add (hv : V1 v) (hw : V1 w) : V1 (fun p => v p + w p) :=
  fun i => (hv i).add (hw i)

theorem V1.sub (hv : V1 v) (hw : V1 w) : V1 (fun p => v p - w p) :=
  fun i => (hv i).sub (hw i)

theorem V1.neg (hv : V1 v) : V1 (fun p => -v p) :=
  fun i => (hv i).neg

theorem V1.scale (hv : V1 v) (hf : Coeff f) : V1 (fun p => f p • v p) :=
  fun i => (hv i).left hf

theorem V0.scale (hv : V0 v) (hf : Geo f) : V1 (fun p => f p • v p) :=
  fun i => hf.right (hv i)

theorem B1.form (s : Side) (b : Bool) : B1 (fun p => p.form s b p.x) :=
  theta s b

theorem B1.diff : B1 (fun p => p.D.T p.d p.x) := by
  intro i j
  refine ((B1.form left true i j).add (B1.form right true i j)).congr fun p => ?_
  dsimp only
  rw [p.T_split]
  rfl

theorem B1.apply (h : B1 T) (hv : V0 v) (hw : V0 w) : Geo (fun p => T p (v p) (w p)) := by
  have he (p : Point) := axes (T p) (v p) (w p)
  simp_rw [he]
  exact Geo.sum fun i => Geo.sum fun j => (h i j).left ((hv i).mul (hw j))

theorem B1.apply_first (h : B1 T) (hv : V1 v) (hw : V0 w) :
    Quadratic (fun p => T p (v p) (w p)) := by
  have he (p : Point) := axes (T p) (v p) (w p)
  simp_rw [he]
  exact Quadratic.sum fun i => Quadratic.sum fun j => ((hv i).right (hw j)).product (h i j)

theorem B1.apply_second (h : B1 T) (hv : V0 v) (hw : V1 w) :
    Quadratic (fun p => T p (v p) (w p)) := by
  have he (p : Point) := axes (T p) (v p) (w p)
  simp_rw [he]
  exact Quadratic.sum fun i => Quadratic.sum fun j => ((hw j).left (hv i)).product (h i j)

theorem B1.raise (h : B1 T) (hv : V0 v) : V1 (fun p => p.M.raise p.x (T p) (v p)) := by
  intro i
  have he (p : Point) := p.M.inverse_entries p.mem.1 (p.M.raise p.x (T p) (v p)) i
  simp_rw [he]
  refine Geo.sum fun j => ?_
  exact ((h.apply hv (.axis j)).left (.var (.inverse i j))).congr fun p => by
    rw [p.M.musical p.mem.1]; rfl

theorem B1.trace (h : B1 T) : Geo (fun p => p.M.trace p.x (T p)) := by
  have he (p : Point) : p.M.trace p.x (T p) =
      ∑ i, p.M.raise p.x (T p) (axis i) i := by
    rw [Double.Metric.trace,Chart.traceL_eq_sum _ (RicciCoordinates.basis 3)]
    simp only [RicciCoordinates.basis_apply,RicciCoordinates.basis_repr]
  simp_rw [he]
  exact Geo.sum fun i => h.raise (.axis i) i

end Curvature.Initial.Rows
