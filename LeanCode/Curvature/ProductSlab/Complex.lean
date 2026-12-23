import Curvature.ProductSlab.Parts

/-!
# Complexification of the energy norms and of the forcing class

Lemma `st:fd156-1:complex`. All norms of the energy estimates of a complex test are compared with
those of its real and imaginary parts, and the squared slice norms of both Hessians add. The
complex forcing is compact and smooth on every slice, so it represents its class in the complex
gradient completion, which has the bounded inclusion with the constant of condition (iii).
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Atoms (arraySq Test)
open Optical.NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S : ℝ} {𝕜 : Type*} [RCLike 𝕜]

namespace Framed

variable (D : Framed S) (W : Window S) (φ : W.J × Space → 𝕜)

/-- The slice norm `‖Tφ(s)‖₂`. -/
def normalNorm (s : W.J) : ℝ≥0∞ := D.norm W 2 (herm (timeLen (D.setting W)) φ) s

/-- The forcing norm `‖F‖_{L¹_tL²}`. -/
def sourceMixed : ℝ≥0∞ := D.mixed W 1 2 (herm (boxLen (D.setting W)) φ)

/-- The forcing norm `‖F‖_{L²(dV)}`. -/
def sourceTotal : ℝ≥0∞ := D.total W 2 (herm (boxLen (D.setting W)) φ)

/-- The norm `‖aT²φ‖_{L²(dV)}`. -/
def accTotal : ℝ≥0∞ := D.total W 2 (herm (lapseSecond (D.setting W)) φ)

/-- The commutator norm `∑_i ‖[□,e_i]φ‖_{L²(dV)}`. -/
def commTotal : ℝ≥0∞ := ∑ i : Fin 3, D.total W 2 (herm (commLen (D.setting W) i) φ)

end Framed

/-- The left side of the first energy bound,
`sup_t(‖dφ(t)‖₂ + ‖Tφ(t)‖₂) + sup_H(‖∇_Pφ‖_{L²(H)} + ‖ℓφ‖_{L²(H)})`. -/
def Data.firstNorm (D : Data S) (W : Window S) (φ : W.J × Space → 𝕜) : ℝ≥0∞ :=
  (⨆ t, D.gradNorm W φ t + D.normalNorm W φ t) +
    ⨆ H : Face D W, H.norm 2 (herm H.screen φ) + H.norm 2 (herm H.rayLen φ)

namespace Face

variable {D : Data S} {W : Window S} (H : Face D W)

theorem length_screen : IsLength A H.screen :=
  ⟨fun f p => H.screen_nonneg p f,fun p => H.screen_zero (by
    rw [mvfderiv_const]),fun _ hf => H.screen_continuous hf⟩

theorem length_ray : IsLength A H.rayLen :=
  ⟨fun _ _ => abs_nonneg _,fun p => by
    rw [rayLen,H.ray_zero (by rw [mvfderiv_const]),abs_zero],
    fun _ hf => H.rayLen_continuous hf⟩

theorem length_screenArray : IsLength A H.screenArray :=
  ⟨fun _ _ => Real.sqrt_nonneg _,fun p => H.screenArray_zero (constant_support 0 p),
    fun _ hf => H.screenArray_continuous hf⟩

theorem length_rayArray : IsLength A H.rayArray :=
  ⟨fun _ _ => Real.sqrt_nonneg _,fun p => H.rayArray_zero (constant_support 0 p),
    fun _ hf => H.rayArray_continuous hf⟩

end Face

theorem herm_nonneg {M : Type*} (a : (M → ℝ) → M → ℝ) (f : M → 𝕜) (q : M) : 0 ≤ herm a f q :=
  Real.sqrt_nonneg _

section Comparison

variable {W : Window S} {a : (W.J × Space → ℝ) → W.J × Space → ℝ} (ha : IsLength A a)
    {φ : W.J × Space → 𝕜} (hφ : Tests A φ) {p : ℝ≥0∞} (hp : 1 ≤ p)
include ha

theorem IsLength.real (f : W.J × Space → ℝ) : herm a f = a f :=
  herm_real ha.zero ha.nonneg f

theorem IsLength.parts_eq (q : W.J × Space) : herm a φ q =
    √(herm a (fun q => RCLike.re (φ q)) q ^ 2 + herm a (fun q => RCLike.im (φ q)) q ^ 2) := by
  rw [ha.real,ha.real]
  rfl

include hφ

theorem IsLength.herm_continuous : Continuous (herm a φ) :=
  Real.continuous_sqrt.comp (((ha.continuous _ hφ.1.smooth).pow 2).add
    ((ha.continuous _ hφ.2.smooth).pow 2))

theorem IsLength.parts_continuous : Continuous (herm a fun q => RCLike.re (φ q)) ∧
    Continuous (herm a fun q => RCLike.im (φ q)) := by
  rw [ha.real,ha.real]
  exact ⟨ha.continuous _ hφ.1.smooth,ha.continuous _ hφ.2.smooth⟩

include hp

theorem IsLength.measure (μ : Measure (W.J × Space)) : Parts (eLpNorm (herm a φ) p μ)
    (eLpNorm (herm a fun q => RCLike.re (φ q)) p μ)
      (eLpNorm (herm a fun q => RCLike.im (φ q)) p μ) :=
  .norm hp ha.parts_eq (herm_nonneg _ _) (herm_nonneg _ _)
    (ha.parts_continuous hφ).1.aestronglyMeasurable (ha.parts_continuous hφ).2.aestronglyMeasurable

theorem IsLength.slice (D : Framed S) (t : W.J) : Parts (D.norm W p (herm a φ) t)
    (D.norm W p (herm a fun q => RCLike.re (φ q)) t)
      (D.norm W p (herm a fun q => RCLike.im (φ q)) t) := by
  have hr : Continuous fun x : Space => (t,x) := continuous_const.prodMk continuous_id
  exact .norm hp (fun x => ha.parts_eq (t,x)) (fun x => herm_nonneg _ _ (t,x))
    (fun x => herm_nonneg _ _ (t,x)) ((ha.parts_continuous hφ).1.comp hr).aestronglyMeasurable
      ((ha.parts_continuous hφ).2.comp hr).aestronglyMeasurable

theorem IsLength.mixed (D : Framed S) {P : ℝ≥0∞} (hP : 1 ≤ P) : Parts (D.mixed W P p (herm a φ))
    (D.mixed W P p (herm a fun q => RCLike.re (φ q)))
      (D.mixed W P p (herm a fun q => RCLike.im (φ q))) :=
  .time hP (D.slice_sup W (ha.parts_continuous hφ).1 hp).1
    (D.slice_sup W (ha.parts_continuous hφ).2 hp).1 (ha.slice hφ hp D)

omit hp in
/-- The squared slice norms add. -/
theorem IsLength.square (D : Framed S) (t : W.J) : D.norm W 2 (herm a φ) t ^ 2 =
    D.norm W 2 (herm a fun q => RCLike.re (φ q)) t ^ 2 +
      D.norm W 2 (herm a fun q => RCLike.im (φ q)) t ^ 2 := by
  have hr : Continuous fun x : Space => (t,x) := continuous_const.prodMk continuous_id
  have h₁ := (ha.parts_continuous hφ).1.comp hr
  have h₂ := (ha.parts_continuous hφ).2.comp hr
  have h := array_two (μ := D.μ (D.time W t)) (u := ![fun x : Space =>
    herm a (fun q => RCLike.re (φ q)) (t,x),fun x => herm a (fun q => RCLike.im (φ q)) (t,x)])
    (fun i => by fin_cases i; exacts [h₁.aestronglyMeasurable,h₂.aestronglyMeasurable])
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at h
  refine Eq.trans ?_ h
  exact congrArg (fun F => eLpNorm F 2 _ ^ 2) (funext fun x => ha.parts_eq (t,x))

end Comparison

/-- The comparison of every norm of a complex test with the norms of its two parts, and the
additivity of the squared slice norms of the two Hessians. -/
structure NormParts (D : Data S) (W : Window S) (φ : W.J × Space → 𝕜) (φ₁ φ₂ : W.J × Space → ℝ) :
    Prop where
  grad : ∀ t, Parts (D.gradNorm W φ t) (D.gradNorm W φ₁ t) (D.gradNorm W φ₂ t)
  gradTime : ∀ t, Parts (D.gradTimeNorm W φ t) (D.gradTimeNorm W φ₁ t) (D.gradTimeNorm W φ₂ t)
  hess : ∀ t, Parts (D.hessNorm W φ t) (D.hessNorm W φ₁ t) (D.hessNorm W φ₂ t)
  second : ∀ t, Parts (D.secondNorm W φ t) (D.secondNorm W φ₁ t) (D.secondNorm W φ₂ t)
  normal : ∀ t, Parts (D.normalNorm W φ t) (D.normalNorm W φ₁ t) (D.normalNorm W φ₂ t)
  face : ∀ H : Face D W, Parts (H.derivNorm φ) (H.derivNorm φ₁) (H.derivNorm φ₂)
  D₂ : ∀ s, Parts (D.D₂ W φ s) (D.D₂ W φ₁ s) (D.D₂ W φ₂ s)
  Z₀ : ∀ s, Parts (D.Z₀ W φ s) (D.Z₀ W φ₁ s) (D.Z₀ W φ₂ s)
  Z : Parts (D.Z W φ) (D.Z W φ₁) (D.Z W φ₂)
  Y : Parts (D.Y W φ) (D.Y W φ₁) (D.Y W φ₂)
  JF : Parts (D.JF W φ) (D.JF W φ₁) (D.JF W φ₂)
  BF : Parts (D.BF W φ) (D.BF W φ₁) (D.BF W φ₂)
  first : Parts (D.firstNorm W φ) (D.firstNorm W φ₁) (D.firstNorm W φ₂)
  sourceMixed : Parts (D.sourceMixed W φ) (D.sourceMixed W φ₁) (D.sourceMixed W φ₂)
  sourceTotal : Parts (D.sourceTotal W φ) (D.sourceTotal W φ₁) (D.sourceTotal W φ₂)
  acc : Parts (D.accTotal W φ) (D.accTotal W φ₁) (D.accTotal W φ₂)
  comm : Parts (D.commTotal W φ) (D.commTotal W φ₁) (D.commTotal W φ₂)
  second_square : ∀ t, D.secondNorm W φ t ^ 2 = D.secondNorm W φ₁ t ^ 2 + D.secondNorm W φ₂ t ^ 2
  hess_square : ∀ t, D.hessNorm W φ t ^ 2 = D.hessNorm W φ₁ t ^ 2 + D.hessNorm W φ₂ t ^ 2

/-- **Lemma** `st:fd156-1:complex`, the comparison of the norms. -/
theorem norm_parts (D : Data S) (W : Window S) {φ : W.J × Space → 𝕜} (hφ : Tests A φ) :
    NormParts D W φ (fun q => RCLike.re (φ q)) (fun q => RCLike.im (φ q)) := by
  have h₂ := one_le_two (α := ℝ≥0∞)
  have grad := (length_grad (D.setting W)).slice hφ h₂ D.toFramed
  have gradT := (length_gradT (D.setting W)).slice hφ h₂ D.toFramed
  have hess := (length_hess (D.setting W)).slice hφ h₂ D.toFramed
  have second := (length_second (D.setting W)).slice hφ h₂ D.toFramed
  have normal := (length_time (D.setting W)).slice hφ h₂ D.toFramed
  have face (H : Face D W) := (H.length_screenArray.measure hφ h₂ H.measure).add
    (H.length_rayArray.measure hφ h₂ H.measure)
  exact {
    grad := grad
    gradTime := gradT
    hess := hess
    second := second
    normal := normal
    face := face
    D₂ := fun s => (hess s).add (gradT s)
    Z₀ := grad
    Z := .iSup grad
    Y := (Parts.iSup fun t => (second t).add (gradT t)).add (.iSup face)
    JF := (length_gradBox (D.setting W)).measure hφ h₂ _
    BF := (length_gradBox (D.setting W)).mixed hφ h₂ D.toFramed le_rfl
    first := (Parts.iSup fun t => (grad t).add (normal t)).add (.iSup fun H =>
      (H.length_screen.measure hφ h₂ H.measure).add (H.length_ray.measure hφ h₂ H.measure))
    sourceMixed := (length_box (D.setting W)).mixed hφ h₂ D.toFramed le_rfl
    sourceTotal := (length_box (D.setting W)).measure hφ h₂ _
    acc := (length_acc (D.setting W)).measure hφ h₂ _
    comm := .sum _ fun i => (length_comm (D.setting W) i).measure hφ h₂ _
    second_square := (length_second (D.setting W)).square hφ D.toFramed
    hess_square := (length_hess (D.setting W)).square hφ D.toFramed }

end Curvature.ProductSlab
