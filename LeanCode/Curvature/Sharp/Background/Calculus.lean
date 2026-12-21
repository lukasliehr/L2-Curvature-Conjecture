import Curvature.Sharp.Background.Directions
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic

/-!
# Calculus of finite contractions

The pointwise portion of Remark 23.3 (B16). Complex conjugation
is treated as a real-linear map. No coordinate frame enters the
sum over the differentiated slots.
-/

open Filter Set
open scoped ContDiff ComplexConjugate Topology
noncomputable section

namespace Curvature.Sharp.Background

variable {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : V} {U : Set V} {m : ℕ∞ω}

theorem chain {f : V → W} {g : W → Z} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g (f x)) :
    fderiv ℝ (g ∘ f) x = (fderiv ℝ g (f x)).comp (fderiv ℝ f x) :=
  (hg.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

theorem product {𝕜 : Type*} [RCLike 𝕜] {f g : V → 𝕜}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => f y * g y) x =
      f x • fderiv ℝ g x + g x • fderiv ℝ f x :=
  (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv

theorem regular {𝕜 : Type*} [RCLike 𝕜] {f g : V → 𝕜}
    (hf : ContDiffOn ℝ m f U) (hg : ContDiffOn ℝ m g U) :
    ContDiffOn ℝ m (fun x => f x + g x) U ∧ ContDiffOn ℝ m (fun x => f x * g x) U :=
  ⟨hf.add hg,hf.mul hg⟩

theorem conjugate {f : V → ℂ} (hf : ContDiffOn ℝ m f U) :
    ContDiffOn ℝ m (fun x => conj (f x)) U :=
  Complex.conjCLE.contDiff.comp_contDiffOn hf

theorem sqrt {z : ℝ} (hz : 0 < z) :
    ContDiffAt ℝ ∞ Real.sqrt z ∧ HasDerivAt Real.sqrt (1/(2*Real.sqrt z)) z :=
  ⟨Real.contDiffAt_sqrt hz.ne',Real.hasDerivAt_sqrt hz.ne'⟩

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (L : ContinuousMultilinearMap ℝ E W) {f : ∀ i, V → E i}

theorem contraction_regular (h : ∀ i, ContDiffOn ℝ m (f i) U) :
    ContDiffOn ℝ m (fun y => L (fun i => f i y)) U :=
  L.contDiff.comp_contDiffOn (contDiffOn_pi.mpr h)

theorem contraction [DecidableEq ι] (h : ∀ i, DifferentiableAt ℝ (f i) x) (v : V) :
    fderiv ℝ (fun y => L (fun i => f i y)) x v =
      ∑ i, L (Function.update (fun j => f j x) i (fderiv ℝ (f i) x v)) := by
  let G := fun y i => f i y
  have hd : HasFDerivAt G (ContinuousLinearMap.pi fun i => fderiv ℝ (f i) x) x :=
    hasFDerivAt_pi.mpr fun i => (h i).hasFDerivAt
  have he := DFunLike.congr_fun ((L.hasFDerivAt _).comp x hd).fderiv v
  rw [ContinuousLinearMap.comp_apply,ContinuousMultilinearMap.linearDeriv_apply] at he
  exact he

end Curvature.Sharp.Background
