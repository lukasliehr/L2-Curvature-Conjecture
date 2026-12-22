import Curvature.Initial.ShellComposition.Basic

/-!
# Smooth coefficients on the base strip

The domain of the chart fields includes the free height, slope and
parameter variables. Differentiate there before restricting to the graph.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ShellComposition
open Parabolic.Graph (Field Ambient Label Plane)
open Parabolic.Interior (Event Q D)
open Parabolic.Interior.Mixed (Letter Word jet clocks order)
open OverlapCoefficients (Domain chartA chartF)
open OverlapCylinder (ℓ ell_pos)
open RicciCoordinates (Mat)
open Sobolev (directional axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open Parabolic.Interior (D_smooth)
open Parabolic.Interior.Mixed (first_eq second_eq smooth)

theorem directional_smooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {V : Set X} {f : X → ℝ} (hv : IsOpen V) (hs : ContDiffOn ℝ ∞ f V) (l : List X) :
    ContDiffOn ℝ ∞ (directional l f) V := by
  induction l with
  | nil => exact hs
  | cons a l ih =>
    exact (ih.fderiv_of_isOpen hv (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffOn_const

variable {Ω : Set Event} {i : Local.Rotation.Index} {g k : Field} {u : Plane}
    {r v w : Event → ℝ}
    (ha : ContDiffOn ℝ ∞ (chartA g i) (univ ×ˢ ball (0:Plane) 1))
    (hf : ContDiffOn ℝ ∞ (chartF g k i) (univ ×ˢ ball (0:Plane) 1))
    (hu : u ∈ ball (0:Plane) 1) (ho : IsOpen Ω) (hr : ContDiffOn ℝ ∞ r Ω)

include ho

theorem smooth_J (hv : ContDiffOn ℝ ∞ v Ω) (b : Letter) : ContDiffOn ℝ ∞ (J b v) Ω := by
  cases b with
  | none => exact hv
  | some a => exact (smooth ho hv [some a]).congr fun _ hx => first_eq ho hv hx a

theorem smooth_DD (hv : ContDiffOn ℝ ∞ v Ω) (a b : Fin 2) :
    ContDiffOn ℝ ∞ (fun x => D (D v) x a b) Ω :=
  (smooth ho hv [some a,some b]).congr fun _ hx => second_eq ho hv hx a b

include hr

theorem smooth_argument (u : Plane) : ContDiffOn ℝ ∞ (argument u r) Ω :=
  (contDiffOn_id.prodMk (hr.prodMk (D_smooth ho hr))).prodMk contDiffOn_const

include hu

theorem smooth_Jet {f : Domain → ℝ}
    (h : ContDiffOn ℝ ∞ f (univ ×ˢ ball (0:Plane) 1)) (l : List Index) :
    ContDiffOn ℝ ∞ (fun x => directional (l.map dir) f (argument u r x)) Ω :=
  (directional_smooth (isOpen_univ.prod isOpen_ball) h _).comp
    (smooth_argument ho hr u) (fun _ _ => ⟨trivial,hu⟩)

include hf in
theorem smooth_F (l : List Index) : ContDiffOn ℝ ∞ (F g k i u r l) Ω :=
  smooth_Jet hu ho hr hf l

include ha

theorem smooth_principal : ContDiffOn ℝ ∞ (principal g i u r) Ω :=
  ha.comp (smooth_argument ho hr u) (fun _ _ => ⟨trivial,hu⟩)

theorem smooth_A (l : List Index) (a b : Fin 2) :
    ContDiffOn ℝ ∞ (A g i u r l a b) Ω :=
  smooth_Jet hu ho hr ((RicciCoordinates.coord a b).contDiff.comp_contDiffOn ha) l

theorem smooth_variationA (l : List Index) (j : Fin 2) (hw : ContDiffOn ℝ ∞ w Ω)
    (a b : Fin 2) : ContDiffOn ℝ ∞ (variationA g i u r l j w a b) Ω :=
  (smooth_A ha hu ho hr _ a b).add (ContDiffOn.sum fun o _ =>
    (smooth_A ha hu ho hr _ a b).mul (smooth_J ho hw o))

include hf

theorem smooth_P (l : List Index) : ContDiffOn ℝ ∞ (P g k i u r l) Ω :=
  (ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
    (smooth_A ha hu ho hr l a b).mul (smooth_DD ho hr a b)).add (smooth_F hf hu ho hr l)

theorem smooth_drift : ContDiffOn ℝ ∞ (drift g k i u r) Ω :=
  (contDiffOn_piLp 2).mpr fun a => smooth_P ha hf hu ho hr [.inl (some a)]

theorem smooth_zeroth : ContDiffOn ℝ ∞ (zeroth g k i u r) Ω :=
  smooth_P ha hf hu ho hr [.inl none]

theorem smooth_first (j : Fin 2) : ContDiffOn ℝ ∞ (first g k i u r j) Ω :=
  smooth_P ha hf hu ho hr [.inr j]

theorem smooth_variationP (l : List Index) (j : Fin 2) (hw : ContDiffOn ℝ ∞ w Ω) :
    ContDiffOn ℝ ∞ (variationP g k i u r l j w) Ω :=
  ((smooth_P ha hf hu ho hr (.inr j :: l)).add (ContDiffOn.sum fun o _ =>
    (smooth_P ha hf hu ho hr (.inl o :: l)).mul (smooth_J ho hw o))).add
      (ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
        (smooth_A ha hu ho hr l a b).mul (smooth_DD ho hw a b))

theorem smooth_second (j l : Fin 2) (hv : ContDiffOn ℝ ∞ v Ω) (hw : ContDiffOn ℝ ∞ w Ω) :
    ContDiffOn ℝ ∞ (second g k i u r j l v w) Ω :=
  ((smooth_variationP ha hf hu ho hr [.inr j] l hw).add
    (ContDiffOn.sum fun o _ => (smooth_variationP ha hf hu ho hr [.inl o] l hw).mul
      (smooth_J ho hv o))).add (ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
        (smooth_variationA ha hu ho hr [] l hw a b).mul (smooth_DD ho hv a b))

end Curvature.Initial.ShellComposition
