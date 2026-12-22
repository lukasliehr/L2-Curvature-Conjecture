import Curvature.Elliptic.ScalarChart
import Curvature.Elliptic.ReferenceChart.Classes

/-!
# Scalar derivatives in a spatial frame

In `st:fd038-2:conventions` the jth frame vector is column j
of its coordinate matrix. Form the second derivative by taking
a weak derivative of the whole first list, including its frame
coefficients. The outer index is the last differentiation applied.
-/

open Filter MeasureTheory Set Matrix
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Elliptic.ReferenceChart

open Sobolev (classicalGradient axis HasWeakPartial)
open Mixed (unitIndex)

abbrev ρ := ScalarChart.ρ
abbrev q := ScalarChart.q
abbrev b := ScalarChart.b
abbrev γ := RicciCoordinates.Γ (d := 3)

def column (e : Field Mat) (x : Point) (j : Index) : Point :=
  WithLp.toLp 2 fun a => e x a j

def Orthonormal (g e : Field Mat) : Prop :=
  ∀ x i j, (column e x i).ofLp ⬝ᵥ g x *ᵥ (column e x j).ofLp = if i = j then 1 else 0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : Field Mat} {f u : Field E} {G : Field (Form E)}

def read (e : Field Mat) (G : Field (Form E)) (x : Point) : Form E :=
  WithLp.toLp 2 fun j => ∑ a, e x a j • G x a

def d (e : Field Mat) (f : Field E) := read e (Weighted.gradient ⊤ f)
def dd (e : Field Mat) (f : Field E) := d e (d e f)

def classicalD (e : Field Mat) (f : Field E) (x : Point) : Form E :=
  WithLp.toLp 2 fun j => fderiv ℝ f x (column e x j)

theorem read_classical (e : Field Mat) (f : Field E) :
    read e (classicalGradient f) = classicalD e f := by
  refine funext fun x => PiLp.ext fun i => ?_
  have h := congrArg (fderiv ℝ f x) (Sobolev.sum_coord_axis (column e x i))
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h

theorem classicalD_smooth (he : ContDiff ℝ ∞ e) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (classicalD e f) := by
  have hc (j : Index) : ContDiff ℝ ∞ (fun x => column e x j) :=
    (contDiff_piLp 2).mpr fun a => (RicciCoordinates.coord a j).contDiff.comp he
  exact (contDiff_piLp 2).mpr fun j =>
    (hf.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply (hc j)

variable [CompleteSpace E]

theorem d_weak (e : Field Mat) (hf : WeakGradient ⊤ f G) :
    d e f =ᵐ[volume] read e G := by
  have h (a : Index) : HasWeakPartial ⊤ (unitIndex a) f (fun x => G x a) := by
    rw [HasWeakPartial,Weighted.coordinateDirections_unit]
    exact hf.2 a
  have he : Weighted.gradient ⊤ f =ᵐ[volume] G := by
    rw [← Weighted.vol_top]
    filter_upwards [ae_all_iff.mpr fun a => Weighted.derivative_unique (h a)] with x hx
    exact PiLp.ext hx
  filter_upwards [he] with x hx
  simp only [d,read,hx]

theorem d_classical_ae (e : Field Mat) (hu : ContDiff ℝ ∞ u) (hf : f =ᵐ[volume] u) :
    d e f =ᵐ[volume] classicalD e u := by
  have h : ContDiffOn ℝ 1 u (⊤ : Region) := (hu.of_le (by simp)).contDiffOn
  have hw : WeakGradient ⊤ u (classicalGradient u) :=
    ⟨(Sobolev.hasWeakDeriv_of_contDiffOn h (axis 0)).source,
      fun i => Sobolev.hasWeakDeriv_of_contDiffOn h (axis i)⟩
  rw [← read_classical]
  exact d_weak e (WeakGradient.congr_top hw hf.symm .rfl)

theorem d_classical (e : Field Mat) (hf : ContDiff ℝ ∞ f) :
    d e f =ᵐ[volume] classicalD e f :=
  d_classical_ae e hf .rfl

theorem dd_classical (he : ContDiff ℝ ∞ e) (hf : ContDiff ℝ ∞ f) :
    dd e f =ᵐ[volume] classicalD e (classicalD e f) :=
  d_classical_ae e (classicalD_smooth he hf) (d_classical e hf)

end Curvature.Elliptic.ReferenceChart
