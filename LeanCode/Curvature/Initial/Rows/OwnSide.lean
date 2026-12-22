import Curvature.Initial.Rows.Variation
import Curvature.Initial.Rows.Projected

/-!
# Products with two differentiated fields on the same side

For `st:fd084-1:scalar-rows` the normal component need not carry
the separation when it is produced by differentiation of a projected
gradient. Its partner is then the derivative of the same normal field.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Rows
open Parabolic.Graph (Ambient)
open RicciCoordinates (axis)
open Side Kind

def Own (s : Side) (v : Vector) : Prop := ∀ i : I, Raw s 0 (fun p => (v p i : ℂ))

variable {s : Side} {v w : Vector}

theorem Own.alpha (s : Side) : Own s (fun p => (p.phase s).alpha p.x) :=
  fun i => raw s (.alpha i)

theorem Own.dot (hv : Own s v) (hw : V0 w) :
    Raw s 0 (fun p => (p.M.dot p.x (v p) (w p) : ℂ)) := by
  simp only [dot_axes,Complex.ofReal_sum,Complex.ofReal_mul]
  exact Span.sum fun i => Span.sum fun j =>
    ((hv i).right (hw j).poly).left (Polynomial.gen (.metric i j))

theorem Own.shape (s : Side) (hv : V0 v) :
    Own s (fun p => p.M.raise p.x ((p.phase s).theta p.x) (v p)) := by
  intro i
  have he (p : Point) : p.M.raise p.x ((p.phase s).theta p.x) (v p) i =
      ∑ j, (p.M.g p.x)⁻¹ i j * ((p.phase s).theta p.x (v p) (axis j)) := by
    rw [p.M.inverse_entries p.mem.1]
    simp only [p.M.musical p.mem.1]
  have ha (p : Point) (j : I) := axes ((p.phase s).theta p.x) (v p) (axis j)
  simp only [he,ha,Complex.ofReal_sum,Complex.ofReal_mul]
  refine Span.sum fun j => Span.left ?_ (.gen (.inverse i j))
  exact Span.sum fun k => Span.sum fun l =>
    (raw s (.form false k l)).left ((hv k).poly.mul (V0.axis j l).poly)

theorem Own.normal (s : Side) (hv : V0 v) :
    Own s (fun p => p.M.nabla (p.phase s).N p.x (v p)) := by
  intro i
  have he (p : Point) := (p.phase s).nabla_normal p.mem.1 (v p)
  simp only [he,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul]
  exact (Own.shape s hv i).add ((Own.alpha s i).left (hv.dot (.N s)).poly)

theorem own_tan (s : Side) (k : Kind) (i : I) :
    Raw s (grade s k) (fun p => (p.phase s).tan (p.scalar s k) p.x (axis i)) := by
  cases k
  · exact ((Own.alpha s).dot (.axis i)).neg.congr fun p =>
      ((p.phase s).tan_logA p.mem.1 (axis i)).symm
  · exact raw s (.tangent i)

theorem scaled_tan (s : Side) (k : Kind) (i : I) :
    First (grade s k) (fun p => (p.phase s).tan (p.scalar s k) p.x (axis i)) := by
  cases k
  · exact ((V1.alpha s).dot (.axis i)).first.neg.congr fun p =>
      ((p.phase s).tan_logA p.mem.1 (axis i)).symm
  · exact tangent s i

theorem tan_value (s : Side) (k : Kind) (hv : V0 v) :
    First (grade s k) (fun p => (p.phase s).tan (p.scalar s k) p.x (v p)) := by
  have he (p : Point) := (p.phase s).tan_coordinates (p.scalar s k) p.x (v p)
  simp only [he]
  exact Span.sum fun i => (scaled_tan s k i).left (hv i).poly

theorem tan_first (s : Side) (k : Kind) (hv : V1 v) :
    Second (grade s k) (fun p => (p.phase s).tan (p.scalar s k) p.x (v p)) := by
  have he (p : Point) := (p.phase s).tan_coordinates (p.scalar s k) p.x (v p)
  rw [← zero_add (grade s k)]
  simp only [he]
  exact Span.sum fun i => two (hv i).first (scaled_tan s k i)

theorem tan_own (k : Kind) (hv : Own s v) :
    Second (grade s k) (fun p => (p.phase s).tan (p.scalar s k) p.x (v p)) := by
  have he (p : Point) := (p.phase s).tan_coordinates (p.scalar s k) p.x (v p)
  rw [← zero_add (grade s k)]
  simp only [he]
  exact Span.sum fun i => same (hv i) (own_tan s k i)

theorem hessian (s : Side) (k : Kind) (hv : V0 v) (hw : V0 w) :
    Second (grade s k) (fun p =>
      p.M.complexHessian (p.scalar s k) p.x (v p) ((p.phase s).project p.x (w p))) := by
  have he (p : Point) := (p.phase s).hessian_coordinates (p.scalar s k) p.x (v p) (w p)
  simp only [he]
  exact Span.sum fun i => Span.sum fun j =>
    (second s (.hessian k i j)).left ((hv i).poly.mul (hw j).poly)

end Curvature.Initial.Rows
