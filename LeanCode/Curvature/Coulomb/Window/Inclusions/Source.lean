import Curvature.Coulomb.Window.Inclusions.Paths
import Curvature.Elliptic.DifferenceQuotient.Flux
import Curvature.Elliptic.WindowEnergy.Forms

/-!
# Divergence form of the framed source

Lemma `st:fd007-1:window-source`. The curl of the coefficients in the frame, multiplied by the
density, is a divergence up to a term without derivatives of the coefficients. The product rule
gives the identity pointwise. The norms and the time paths follow from the bounded products
`W^{m,∞} × H^m → H^m`, `L³ × L² → L^{6/5}` and `L³ × L^∞ → L³`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace
open scoped Curvature.Elliptic.WindowEnergy
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Window

open Sobolev (axis classicalGradient Gradient)
open Elliptic.DifferenceQuotient (divergence coord)
open Weighted (X)

/-- The alternating symbol on the indices `0, 1, 2`, with value one at `(0, 1, 2)`. -/
def alternating (i j l : Fin 3) : ℝ :=
  (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) * (((l : ℕ) : ℝ) - ((i : ℕ) : ℝ)) *
    (((l : ℕ) : ℝ) - ((j : ℕ) : ℝ)) / 2

theorem alternating_values : alternating 0 1 2 = 1 ∧ alternating 1 2 0 = 1 ∧
    alternating 2 0 1 = 1 ∧ (∀ i j l, alternating i l j = -alternating i j l) ∧
      ∀ i j l, alternating j i l = -alternating i j l := by
  refine ⟨?_, ?_, ?_, fun i j l => ?_, fun i j l => ?_⟩
  · norm_num [alternating]
  · norm_num [alternating]
  · norm_num [alternating]
  · unfold alternating; ring
  · unfold alternating; ring

/-- The density, the frame and the coefficients of the source, with all their norm paths. -/
structure FramedSource (s₀ s₁ : ℝ) (ρ : ℝ → X → ℝ) (E : Fin 3 → ℝ → X → X)
    (c : Fin 3 → ℝ → X → ℝ) : Prop where
  smooth_density : ∀ t ∈ Icc s₀ s₁, ContDiff ℝ ∞ (ρ t)
  smooth_frame : ∀ j, ∀ t ∈ Icc s₀ s₁, ContDiff ℝ ∞ (E j t)
  smooth_entry : ∀ l, ∀ t ∈ Icc s₀ s₁, ContDiff ℝ ∞ (c l t)
  density : ∀ m, MultiplierPath s₀ s₁ ⊤ m ρ
  frame : ∀ j m, MultiplierPath s₀ s₁ ⊤ m (E j)
  entry : ∀ l m, SobolevPath s₀ s₁ ⊤ m (c l)
  density_gradient : LebesguePath 3 s₀ s₁ ⊤ fun t => classicalGradient (ρ t)
  frame_gradient : ∀ j, LebesguePath 3 s₀ s₁ ⊤ fun t => classicalGradient (E j t)

variable {s₀ s₁ : ℝ} (ρ : ℝ → X → ℝ) (E : Fin 3 → ℝ → X → X) (c : Fin 3 → ℝ → X → ℝ)

/-- `r = ∑ ε_{ijl} ρ E_j · D a_l`. -/
def curlSource (i : Fin 3) (t : ℝ) (x : X) : ℝ :=
  ∑ j, ∑ l, alternating i j l * (ρ t x * ⟪E j t x, classicalGradient (c l t) x⟫)

/-- `P = ∑ ε_{ijl} ρ E_j a_l`. -/
def curlFlux (i : Fin 3) (t : ℝ) (x : X) : X :=
  ∑ j, ∑ l, alternating i j l • (c l t x • ρ t x • E j t x)

/-- `div(ρ E_j)`. -/
def frameDivergence (j : Fin 3) (t : ℝ) : X → ℝ := divergence fun y => ρ t y • E j t y

/-- `z = ∑ ε_{ijl} div(ρ E_j) a_l`. -/
def curlLower (i : Fin 3) (t : ℝ) (x : X) : ℝ :=
  ∑ j, ∑ l, alternating i j l * (frameDivergence ρ E j t x * c l t x)

/-! ### The pointwise identity -/

theorem divergence_smul {f : X → ℝ} {F : X → X} {x : X} (hf : DifferentiableAt ℝ f x)
    (hF : DifferentiableAt ℝ F x) : divergence (fun y => f y • F y) x =
      f x * divergence F x + ⟪F x, classicalGradient f x⟫ := by
  have hd (p : Fin 3) : coord p (fun y => f y • F y) x p =
      f x * coord p F x p + F x p * fderiv ℝ f x (axis p) := by
    rw [coord, fderiv_fun_smul hf hF]
    change f x * (fderiv ℝ F x (axis p)) p + fderiv ℝ f x (axis p) * F x p = _
    rw [mul_comm (fderiv ℝ f x (axis p))]
    rfl
  rw [divergence, divergence, Finset.sum_congr rfl fun p _ => hd p, Finset.sum_add_distrib,
    Finset.mul_sum, PiLp.inner_apply]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rfl

theorem divergence_sum {ι : Type*} (s : Finset ι) {F : ι → X → X} {x : X}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    divergence (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, divergence (F i) x := by
  simp only [divergence]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coord, fderiv_fun_sum hF, _root_.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  rfl

theorem divergence_const {F : X → X} {x : X} (a : ℝ) (hF : DifferentiableAt ℝ F x) :
    divergence (fun y => a • F y) x = a * divergence F x := by
  simp only [divergence, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coord, fderiv_fun_const_smul hF]
  rfl

variable {ρ E c}

/-- The pointwise identity `r = div P - z`. -/
theorem source_identity (h : FramedSource s₀ s₁ ρ E c) (i : Fin 3) {t : ℝ} (ht : t ∈ Icc s₀ s₁)
    (x : X) :
    curlSource ρ E c i t x = divergence (curlFlux ρ E c i t) x - curlLower ρ E c i t x := by
  have h₁ : DifferentiableAt ℝ (ρ t) x := (h.smooth_density t ht).differentiable (by simp) x
  have h₂ (j : Fin 3) : DifferentiableAt ℝ (E j t) x :=
    (h.smooth_frame j t ht).differentiable (by simp) x
  have h₃ (l : Fin 3) : DifferentiableAt ℝ (c l t) x :=
    (h.smooth_entry l t ht).differentiable (by simp) x
  have h₄ (j : Fin 3) : DifferentiableAt ℝ (fun y => ρ t y • E j t y) x := h₁.fun_smul (h₂ j)
  have h₅ (j l : Fin 3) : DifferentiableAt ℝ (fun y => c l t y • ρ t y • E j t y) x :=
    (h₃ l).fun_smul (h₄ j)
  have h₆ (j l : Fin 3) :
      DifferentiableAt ℝ (fun y => alternating i j l • c l t y • ρ t y • E j t y) x :=
    (h₅ j l).fun_const_smul _
  have hd : divergence (curlFlux ρ E c i t) x = ∑ j, ∑ l, alternating i j l *
      (c l t x * frameDivergence ρ E j t x +
        ⟪ρ t x • E j t x, classicalGradient (c l t) x⟫) := by
    change divergence (fun y => ∑ j, ∑ l, alternating i j l • c l t y • ρ t y • E j t y) x = _
    rw [divergence_sum _ fun j _ => DifferentiableAt.fun_sum fun l _ => h₆ j l]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [divergence_sum _ fun l _ => h₆ j l]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [divergence_const _ (h₅ j l), divergence_smul (h₃ l) (h₄ j)]
    rfl
  rw [hd, curlSource, curlLower, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [real_inner_smul_left]
  ring

/-! ### Norms and paths -/

theorem source_sobolev (h : FramedSource s₀ s₁ ρ E c) (i : Fin 3) (m : ℕ) :
    SobolevPath s₀ s₁ ⊤ m (curlSource ρ E c i) := by
  refine SobolevPath.sum _ fun j _ => SobolevPath.sum _ fun l _ => ?_
  have hg : SobolevPath s₀ s₁ ⊤ m fun t => classicalGradient (c l t) :=
    (h.entry l (m + 1)).gradient fun t ht => h.smooth_entry l t ht
  have h₁ := SobolevPath.multiply (innerSL ℝ : X →L[ℝ] X →L[ℝ] ℝ) (h.frame j m) hg
  have h₂ := SobolevPath.multiply (ContinuousLinearMap.mul ℝ ℝ) (h.density m) h₁
  exact h₂.linear (alternating i j l • ContinuousLinearMap.id ℝ ℝ)

theorem flux_square (h : FramedSource s₀ s₁ ρ E c) (i : Fin 3) :
    LebesguePath 2 s₀ s₁ ⊤ (curlFlux ρ E c i) := by
  refine LebesguePath.sum _ fun j _ => LebesguePath.sum _ fun l _ => ?_
  have h₁ := (h.density 0).lebesgue.apply₂ (q := ⊤) (s := ⊤)
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] X →L[ℝ] X) (h.frame j 0).lebesgue
  have h₂ := (h.entry l 0).lebesgue.apply₂ (q := ⊤) (s := 2)
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] X →L[ℝ] X) h₁
  exact h₂.linear (alternating i j l • ContinuousLinearMap.id ℝ X)

theorem divergence_cube (h : FramedSource s₀ s₁ ρ E c) (j : Fin 3) :
    LebesguePath 3 s₀ s₁ ⊤ (frameDivergence ρ E j) := by
  let T : Gradient 3 X →L[ℝ] ℝ :=
    ∑ p, (EuclideanSpace.proj p : X →L[ℝ] ℝ).comp (PiLp.proj 2 (fun _ : Fin 3 => X) p)
  have hT (y : Gradient 3 X) : T y = ∑ p, y p p := by
    change (∑ p, (EuclideanSpace.proj p : X →L[ℝ] ℝ).comp
      (PiLp.proj 2 (fun _ : Fin 3 => X) p)) y = _
    rw [_root_.sum_apply]
    rfl
  have h₁ := (h.density 0).lebesgue.apply₂ (q := 3) (s := 3) (ContinuousLinearMap.mul ℝ ℝ)
    ((h.frame_gradient j).linear T)
  have h₂ := (h.frame j 0).lebesgue.apply₂ (q := 3) (s := 3)
    (innerSL ℝ : X →L[ℝ] X →L[ℝ] ℝ) h.density_gradient
  refine (h₁.add h₂).congr fun t ht => .of_forall fun x => ?_
  rw [frameDivergence, divergence_smul ((h.smooth_density t ht).differentiable (by simp) x)
    ((h.smooth_frame j t ht).differentiable (by simp) x)]
  change ρ t x * T (classicalGradient (E j t) x) + _ = _
  rw [hT]
  rfl

theorem lower_integrable (h : FramedSource s₀ s₁ ρ E c) (i : Fin 3) :
    LebesguePath (6 / 5) s₀ s₁ ⊤ (curlLower ρ E c i) := by
  haveI : ENNReal.HolderTriple 3 2 (6 / 5) :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
  refine LebesguePath.sum _ fun j _ => LebesguePath.sum _ fun l _ => ?_
  have h₁ := (divergence_cube h j).apply₂ (q := 2) (s := 6 / 5) (ContinuousLinearMap.mul ℝ ℝ)
    (h.entry l 0).lebesgue
  exact h₁.linear (alternating i j l • ContinuousLinearMap.id ℝ ℝ)

/-- **Lemma `st:fd007-1:window-source`.** The divergence form of the framed source, with all norms
and all time paths. On a singleton interval the paths are memberships. -/
theorem window_source (h : FramedSource s₀ s₁ ρ E c) (i : Fin 3) :
    (∀ t ∈ Icc s₀ s₁, ∀ x, curlSource ρ E c i t x =
        divergence (curlFlux ρ E c i t) x - curlLower ρ E c i t x) ∧
      (∀ m, SobolevPath s₀ s₁ ⊤ m (curlSource ρ E c i)) ∧
      LebesguePath 2 s₀ s₁ ⊤ (curlFlux ρ E c i) ∧
      LebesguePath (6 / 5) s₀ s₁ ⊤ (curlLower ρ E c i) ∧
      ∀ j, LebesguePath 3 s₀ s₁ ⊤ (frameDivergence ρ E j) :=
  ⟨fun _ ht x => source_identity h i ht x, source_sobolev h i, flux_square h i,
    lower_integrable h i, divergence_cube h⟩

end Curvature.Coulomb.Window
