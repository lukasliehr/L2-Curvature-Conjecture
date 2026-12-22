import Curvature.Initial.Rows.Products

/-!
# Real coefficients in the complex row algebra

The real geometric fields in `st:fd084-1:scalar-rows` have no
symbol occurrences. Their complexification is compatible with
all finite Cartesian contractions.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Rows
open Parabolic.Graph (Ambient)
open RicciCoordinates (axis)
open Side Kind

abbrev RealValue := Point → ℝ
abbrev Vector := Point → Ambient
abbrev Form := Point → Chart.Form Ambient

def Coeff (f : RealValue) := Polynomial (fun p => (f p : ℂ))

namespace Coeff
variable {f g : RealValue}

theorem poly (h : Coeff f) : Polynomial (fun p => (f p : ℂ)) := h

theorem var (a : Variable) : Coeff a.eval := Polynomial.gen a

theorem const (a : ℝ) : Coeff (fun _ => a) := Polynomial.const _

theorem add (h : Coeff f) (k : Coeff g) : Coeff (fun p => f p + g p) := by
  simpa only [Coeff,Complex.ofReal_add] using h.poly.add k.poly

theorem neg (h : Coeff f) : Coeff (fun p => -f p) := by
  simpa only [Coeff,Complex.ofReal_neg] using h.poly.neg

theorem sub (h : Coeff f) (k : Coeff g) : Coeff (fun p => f p - g p) := by
  simpa only [Coeff,Complex.ofReal_sub] using h.poly.sub k.poly

theorem mul (h : Coeff f) (k : Coeff g) : Coeff (fun p => f p * g p) := by
  simpa only [Coeff,Complex.ofReal_mul] using h.poly.mul k.poly

theorem square (h : Coeff f) : Coeff (fun p => f p ^ 2) := by simpa only [sq] using h.mul h

theorem sum {ι : Type} [Fintype ι] {F : ι → RealValue} (h : ∀ i, Coeff (F i)) :
    Coeff (fun p => ∑ i, F i p) := by
  classical
  suffices hh : ∀ s : Finset ι, Coeff (fun p => ∑ i ∈ s, F i p) from hh _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

end Coeff

def Geo (f : RealValue) := First 0 (fun p => (f p : ℂ))
def Quadratic (f : RealValue) := Second 0 (fun p => (f p : ℂ))

variable {f g : RealValue}

namespace Geo

theorem first (h : Geo f) : First 0 (fun p => (f p : ℂ)) := h

theorem congr (h : Geo f) (he : ∀ p, f p = g p) : Geo g := funext he ▸ h

theorem zero : Geo (fun _ => 0) := by
  simp only [Geo,Complex.ofReal_zero]
  exact Span.zero _

theorem add (h : Geo f) (k : Geo g) : Geo (fun p => f p + g p) := by
  simpa only [Geo,Complex.ofReal_add] using h.first.add k.first

theorem neg (h : Geo f) : Geo (fun p => -f p) := by
  simpa only [Geo,Complex.ofReal_neg] using h.first.neg

theorem sub (h : Geo f) (k : Geo g) : Geo (fun p => f p - g p) := by
  simpa only [Geo,Complex.ofReal_sub] using h.first.sub k.first

theorem left (h : Geo f) (k : Coeff g) : Geo (fun p => g p * f p) := by
  simpa only [Geo,Complex.ofReal_mul] using h.first.left k.poly

theorem right (h : Geo f) (k : Coeff g) : Geo (fun p => f p * g p) := by
  simpa only [Geo,Complex.ofReal_mul] using h.first.right k.poly

theorem product (h : Geo f) (k : Geo g) : Quadratic (fun p => f p * g p) := by
  simpa only [Quadratic,Complex.ofReal_mul,add_zero] using two h.first k.first

theorem sum {ι : Type} [Fintype ι] {F : ι → RealValue} (h : ∀ i, Geo (F i)) :
    Geo (fun p => ∑ i, F i p) := by
  simp only [Geo,Complex.ofReal_sum]
  exact Span.sum fun i => (h i).first

end Geo

namespace Quadratic

theorem second (h : Quadratic f) : Second 0 (fun p => (f p : ℂ)) := h

theorem congr (h : Quadratic f) (he : ∀ p, f p = g p) : Quadratic g := funext he ▸ h

theorem zero : Quadratic (fun _ => 0) := by
  simp only [Quadratic,Complex.ofReal_zero]
  exact Span.zero _

theorem add (h : Quadratic f) (k : Quadratic g) : Quadratic (fun p => f p + g p) := by
  simpa only [Quadratic,Complex.ofReal_add] using h.second.add k.second

theorem neg (h : Quadratic f) : Quadratic (fun p => -f p) := by
  simpa only [Quadratic,Complex.ofReal_neg] using h.second.neg

theorem sub (h : Quadratic f) (k : Quadratic g) : Quadratic (fun p => f p - g p) := by
  simpa only [Quadratic,Complex.ofReal_sub] using h.second.sub k.second

theorem left (h : Quadratic f) (k : Coeff g) : Quadratic (fun p => g p * f p) := by
  simpa only [Quadratic,Complex.ofReal_mul] using h.second.left k.poly

theorem right (h : Quadratic f) (k : Coeff g) : Quadratic (fun p => f p * g p) := by
  simpa only [Quadratic,Complex.ofReal_mul] using h.second.right k.poly

theorem sum {ι : Type} [Fintype ι] {F : ι → RealValue} (h : ∀ i, Quadratic (F i)) :
    Quadratic (fun p => ∑ i, F i p) := by
  simp only [Quadratic,Complex.ofReal_sum]
  exact Span.sum fun i => (h i).second

end Quadratic

end Curvature.Initial.Rows
