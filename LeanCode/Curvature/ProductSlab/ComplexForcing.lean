import Curvature.ProductSlab.Complex

/-!
# The complex forcing class

Last part of `st:fd156-1:complex`. The wave operator acts on a complex test through its real and
imaginary parts. On every slice the forcing is compact and smooth, and its class in the complex
gradient completion has the slice norms of the forcing. The completion consists of classes in
`L⁶` and has the bounded inclusion with the constant of condition (iii).
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Atoms (arraySq Test)
open Chart (Form)
open Optical.NormalizedPhase.Interval
open Restart.Completed (Positive length pair_frame)
open Sobolev.Homogeneous (DotH1)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

/-- The squared length of a complex covector is the sum over its two parts. -/
theorem length_complex {B : Form Space} (hB : Positive B) (U : Space →L[ℝ] ℂ) :
    length B U ^ 2 = length B (Complex.reCLM.comp U) ^ 2 + length B (Complex.imCLM.comp U) ^ 2 := by
  obtain ⟨b,hb⟩ := hB.exists_frame
  simp only [hB.length_sq,pair_frame hb,real_inner_self_eq_norm_sq,ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply,Complex.imCLM_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm,Complex.normSq_apply,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}

/-- The wave operator on complex scalars. -/
def complexBox (C : Connection.Setting I g t) (φ : M → ℂ) (p : M) : ℂ :=
  ⟨C.box (fun q => (φ q).re) p,C.box (fun q => (φ q).im) p⟩

namespace Framed

variable {S : ℝ} {D : Framed S} {W : Window S} {lam K : ℝ} {φ : W.J × Space → ℂ}

theorem complexBox_smooth (hφ : Tests A φ) (t : W.J) :
    ContDiff ℝ ∞ fun x => complexBox (D.setting W) φ (t,x) :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    ((slice_contDiff (Atoms.smooth_box (D.setting W) hφ.1.smooth) t).prodMk
      (slice_contDiff (Atoms.smooth_box (D.setting W) hφ.2.smooth) t))

theorem complexBox_compact (hφ : Tests A φ) (t : W.J) :
    HasCompactSupport fun x => complexBox (D.setting W) φ (t,x) := by
  have h₁ := slice_support (Atoms.box_support (D.setting W) hφ.1).2 t
  have h₂ := slice_support (Atoms.box_support (D.setting W) hφ.2).2 t
  refine (h₁.union h₂).of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_
    ((isClosed_tsupport _).union (isClosed_tsupport _)))
  intro x hx
  by_contra h
  rw [mem_union,not_or] at h
  exact hx (Complex.ext (image_eq_zero_of_notMem_tsupport
    (f := fun x => (D.setting W).box (fun q => (φ q).re) (t,x)) h.1)
      (image_eq_zero_of_notMem_tsupport
        (f := fun x => (D.setting W).box (fun q => (φ q).im) (t,x)) h.2))

/-- The forcing of a complex test on a slice. -/
def complexForcing (hφ : Tests A φ) (t : W.J) : Sobolev.Homogeneous.Test ℂ :=
  ⟨fun x => complexBox (D.setting W) φ (t,x),complexBox_smooth hφ t,complexBox_compact hφ t,
    subset_univ _⟩

theorem complexBox_norm (q : W.J × Space) :
    ‖complexBox (D.setting W) φ q‖ = herm (boxLen (D.setting W)) φ q := by
  rw [Complex.norm_eq_sqrt_sq_add_sq,herm,boxLen,boxLen,sq_abs,sq_abs]
  rfl

theorem complexBox_length (hφ : Tests A φ) (t : W.J) (x : Space) :
    length (D.form W t x) (fderiv ℝ (fun x => complexBox (D.setting W) φ (t,x)) x) =
      herm (fun f => gradLen (D.setting W) ((D.setting W).box f)) φ (t,x) := by
  have hd := ((complexBox_smooth (D := D) hφ t).differentiable (by simp) x).hasFDerivAt
  have h₁ := (Complex.reCLM.hasFDerivAt.comp x hd).fderiv
  have h₂ := (Complex.imCLM.hasFDerivAt.comp x hd).fderiv
  have s₁ := D.gradLen_slice W (Atoms.smooth_box (D.setting W) hφ.1.smooth) t x
  have s₂ := D.gradLen_slice W (Atoms.smooth_box (D.setting W) hφ.2.smooth) t x
  have h₃ : 0 ≤ length (D.form W t x)
      (fderiv ℝ (fun x => complexBox (D.setting W) φ (t,x)) x) := Real.sqrt_nonneg _
  rw [← Real.sqrt_sq h₃,length_complex (D.form_positive W t x),← h₁,← h₂]
  refine congrArg Real.sqrt (congrArg₂ (· + ·) (congrArg (· ^ 2) ?_) (congrArg (· ^ 2) ?_))
  · exact s₁.symm
  · exact s₂.symm

/-- The complex forcing represents its class in the complex gradient completion on every slice,
with the slice norms of the forcing. The completion consists of classes in `L⁶` and has the
bounded inclusion with the constant of condition (iii). -/
theorem complex_class (hcut : D.Cut W lam K) (hS : D.Sobolev W K) (hφ : Tests A φ) (t : W.J) :
    ((testElement ℂ (D.complexForcing hφ t)).value : Space → ℂ) =ᵐ[volume]
        (fun x => complexBox (D.setting W) φ (t,x)) ∧
      valueSize (D.form W t) (testElement ℂ (D.complexForcing hφ t)) =
        D.norm W 6 (herm (boxLen (D.setting W)) φ) t ∧
      gradientSize (D.form W t) (testElement ℂ (D.complexForcing hφ t)) =
        D.norm W 2 (herm (fun f => gradLen (D.setting W) ((D.setting W).box f)) φ) t ∧
      (∀ u : DotH1 ℂ ℂ, valueSize (D.form W t) u ≤
        ENNReal.ofReal K * gradientSize (D.form W t) u) ∧
      Function.Injective (DotH1.value (𝕜 := ℂ) (E := ℂ)) := by
  obtain ⟨h₁,h₂⟩ := testElement_sizes (𝕜 := ℂ) (G := D.form W t) (D.complexForcing hφ t)
  refine ⟨testElement_value ℂ _,h₁.trans ?_,h₂.trans ?_,fun u => Sobolev.completion D W hcut hS t u,
    fun u v h => Subtype.ext h⟩
  · rw [D.volume_form W t]
    refine (eLpNorm_norm _).symm.trans ?_
    exact congrArg (fun F => eLpNorm F 6 _) (funext fun x => complexBox_norm (t,x))
  · rw [D.volume_form W t]
    exact congrArg (fun F => eLpNorm F 2 _) (funext fun x => complexBox_length hφ t x)

end Framed
end Curvature.ProductSlab
