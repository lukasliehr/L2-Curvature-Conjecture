import Curvature.Initial.ShellComposition.Chain

/-!
# A finite order estimate at a point of the open graph

The constants for sums and products count the ordered derivative slots.
Reserve two derivatives of the input fields for the Hessian.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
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

open Parabolic.Interior.Mixed (jet_append first_eq second_eq)

structure Estimate (Ω : Set Event) (x : Event) (n : ℕ) (f : Event → ℝ) (A : ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ f Ω
  nonneg : 0 ≤ A
  bound : ∀ l : Word, l.length ≤ n → |jet l f x| ≤ A

namespace Estimate
variable {Ω : Set Event} {x : Event} {n : ℕ} {a b : ℝ} {f g : Event → ℝ}
    (ho : IsOpen Ω) (hx : x ∈ Ω)

theorem enlarge (hf : Estimate Ω x n f a) (hle : a ≤ b) : Estimate Ω x n f b :=
  ⟨hf.smooth,hf.nonneg.trans hle,fun l hl => (hf.bound l hl).trans hle⟩

include ho hx

theorem add (hf : Estimate Ω x n f a) (hg : Estimate Ω x n g b) :
    Estimate Ω x n (fun z => f z + g z) (a+b) := by
  refine ⟨hf.smooth.add hg.smooth,add_nonneg hf.nonneg hg.nonneg,fun l hl => ?_⟩
  rw [Parabolic.Interior.Mixed.add ho hf.smooth hg.smooth l hx]
  exact (abs_add_le ..).trans (add_le_add (hf.bound l hl) (hg.bound l hl))

theorem mul (hf : Estimate Ω x n f a) (hg : Estimate Ω x n g b) :
    Estimate Ω x n (fun z => f z * g z) (2^n * a * b) := by
  have ha := hf.nonneg
  have hb := hg.nonneg
  refine ⟨hf.smooth.mul hg.smooth,by positivity,fun l hl => ?_⟩
  exact (Parabolic.Interior.Mixed.product (l := l) ho hf.smooth hg.smooth hx ha
    (fun v hv _ => hf.bound v (hv.trans hl)) (fun v hv _ => hg.bound v (hv.trans hl))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hl) ha) hb)

theorem sum {ι : Type} [Fintype ι] [Nonempty ι] {u : ι → Event → ℝ}
    (h : ∀ i, Estimate Ω x n (u i) a) :
    Estimate Ω x n (fun z => ∑ i, u i z) (Fintype.card ι * a) := by
  have ha := (h (Classical.arbitrary ι)).nonneg
  have hh (i : ι) := (h i).smooth
  refine ⟨ContDiffOn.sum fun i _ => hh i,by positivity,fun l hl => ?_⟩
  rw [Parabolic.Interior.Mixed.sum u ho hh l hx]
  exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum
    (fun i _ => (h i).bound l hl)).trans_eq (by simp))

theorem column (hf : Estimate Ω x (n+2) f a) (i : Letter) :
    Estimate Ω x n (J i f) a := by
  refine ⟨smooth_J ho hf.smooth _,hf.nonneg,fun l hl => ?_⟩
  cases i with
  | none => exact hf.bound l (by omega)
  | some i =>
    have he : EqOn (J (some i) f) (jet [some i] f) Ω :=
      fun z hz => first_eq ho hf.smooth hz i
    rw [Parabolic.Interior.Mixed.congr ho he l hx,← jet_append]
    exact hf.bound _ (by simp; omega)

theorem hessian (hf : Estimate Ω x (n+2) f a) (i j : Fin 2) :
    Estimate Ω x n (fun z => D (D f) z i j) a := by
  refine ⟨smooth_DD ho hf.smooth _ _,hf.nonneg,fun l hl => ?_⟩
  have he : EqOn (fun z => D (D f) z i j) (jet [some i,some j] f) Ω :=
    fun z hz => second_eq ho hf.smooth hz i j
  rw [Parabolic.Interior.Mixed.congr ho he l hx,← jet_append]
  exact hf.bound _ (by simp; omega)

theorem pair {u : Fin 2 → Fin 2 → Event → ℝ}
    (h : ∀ i j, Estimate Ω x n (u i j) a) :
    Estimate Ω x n (fun z => ∑ i, ∑ j, u i j z) (4*a) :=
  (sum ho hx fun i => sum ho hx (h i)).enlarge (by simp; linarith)

theorem entries {u : Letter → Event → ℝ}
    (h : ∀ i, Estimate Ω x n (u i) a) :
    Estimate Ω x n (fun z => ∑ i, u i z) (3*a) := by
  simpa [Letter] using sum ho hx h

end Estimate

end Curvature.Initial.ShellComposition
