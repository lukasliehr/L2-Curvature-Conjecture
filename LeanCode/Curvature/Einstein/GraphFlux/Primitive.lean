import Curvature.Geometry.HarmonicBackground.Calculus
import Curvature.Wave.CompactPartial
import Curvature.Sobolev.SchwartzCoordinates
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Differentiating a primitive with a moving time endpoint

For Lemma 27.43 use the parameter interval [0,1] at every spatial
point. The derivative of the moving endpoint combines with the
derivative of the affine time rescaling into one exact time derivative.

See `st:fm029-4:graph-flux`.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.GraphFlux
open Sobolev (axis)

abbrev Space := Sobolev.Domain 3
abbrev Domain := ℝ × Space

variable {ℓ b : ℝ} {f : Space → ℝ} {O : Set Domain} {p : Domain → ℝ}

def primitive (ℓ : ℝ) (f : Space → ℝ) (p : Domain → ℝ) (x : Space) :=
  ∫ t in ℓ..f x, p (t,x)

def scaled (ℓ : ℝ) (f : Space → ℝ) (p : Domain → ℝ) (z : Space × ℝ) :=
  (f z.1 - ℓ) * p ((f z.1 - ℓ) * z.2 + ℓ,z.1)

theorem primitive_eq (ℓ : ℝ) (f : Space → ℝ) (p : Domain → ℝ) (x : Space) :
    primitive ℓ f p x = ∫ s in (0:ℝ)..1, scaled ℓ f p (x,s) := by
  have he := intervalIntegral.smul_integral_comp_mul_add (fun t => p (t,x))
    (a := 0) (b := 1) (f x - ℓ) ℓ
  simp only [mul_zero,mul_one,zero_add,sub_add_cancel,smul_eq_mul] at he
  simp only [scaled,primitive,intervalIntegral.integral_const_mul,he]

theorem primitive_continuous (hf : Continuous f) (ht : ∀ x, f x ∈ Ioo ℓ b)
    (hp : ContinuousOn p (Icc ℓ b ×ˢ univ)) : Continuous (primitive ℓ f p) := by
  have hb := (ht 0).1.trans (ht 0).2
  let g := fun (x : Space) t => p (max ℓ (min b t),x)
  have hc : Continuous (Function.uncurry g) :=
    hp.comp_continuous (f := fun z : Space × ℝ => (max ℓ (min b z.2),z.1))
      (by fun_prop) (fun _ => ⟨⟨le_max_left _ _,max_le hb.le (min_le_left _ _)⟩,trivial⟩)
  apply (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := ℓ) hc hf).congr
  intro x
  apply intervalIntegral.integral_congr
  intro t h
  rw [uIcc_of_le (ht x).1.le] at h
  exact congrArg p (Prod.ext (by rw [min_eq_right (h.2.trans (ht x).2.le),max_eq_right h.1]) rfl)

theorem in_interval {x : Space} {s : ℝ} (ht : f x ∈ Ioo ℓ b) (hs : s ∈ Icc (0:ℝ) 1) :
    (f x - ℓ) * s + ℓ ∈ Icc ℓ b := by
  constructor <;> nlinarith [ht.1,ht.2,hs.1,hs.2]

theorem spatial_integral {g : Space × ℝ → ℝ} {U : Set (Space × ℝ)}
    (ho : IsOpen U) (hu : univ ×ˢ Icc (0:ℝ) 1 ⊆ U) (hg : ContDiffOn ℝ 1 g U)
    (x v : Space) :
    HasLineDerivAt ℝ (fun y => ∫ s in (0:ℝ)..1, g (y,s))
      (∫ s in (0:ℝ)..1, fderiv ℝ g (x,s) (v,0)) x v := by
  let L := ContinuousLinearMap.inl ℝ Space ℝ
  let D := fun (y : Space) (s : ℝ) => (fderiv ℝ g (y,s)).comp L
  have hc : ContinuousOn (Function.uncurry D) (univ ×ˢ Icc 0 1) :=
    ((hg.continuousOn_fderiv_of_isOpen ho le_rfl).mono hu).clm_comp continuousOn_const
  have h := HarmonicBackground.interval_parameter (F := fun y s => g (y,s))
    isOpen_univ (mem_univ x) zero_le_one (hg.continuousOn.mono hu)
    (D := D) (fun y hy s hs =>
      ((hg.contDiffAt (ho.mem_nhds (hu ⟨hy,hs⟩))).differentiableAt one_ne_zero).hasFDerivAt.comp y
        ((hasFDerivAt_id _).prodMk (hasFDerivAt_const s y))) hc
  have hi := (HarmonicBackground.section_continuous hc (mem_univ x)).intervalIntegrable_of_Icc
    (μ := volume) zero_le_one
  have hh := h.hasLineDerivAt v
  rw [ContinuousLinearMap.intervalIntegral_apply hi] at hh
  exact hh

end Curvature.Einstein.GraphFlux
