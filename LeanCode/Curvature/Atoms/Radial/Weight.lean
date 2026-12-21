import Curvature.Atoms.Background
import Curvature.Fourier.ProductL2
import Mathlib.Analysis.Normed.Module.TransferInstance

/-!
# Weighted frequency classes in three dimensions

Lemma 109.4 (`st:fm161-2:radial`). Store the square-integrable class
of the product by the square of the frequency radius. The representative
of the original function is zero at the null origin. No unweighted
integrability is required there or at infinity.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Real ComplexConjugate
noncomputable section

namespace Curvature.Atoms.Radial
open Angular (Space Sphere σ)

abbrev Square : Type := Lp ℂ 2 (volume : Measure Space)
abbrev product := σ.prod (volume : Measure ℝ)
abbrev Output : Type := Lp ℂ 2 product

/-- An a.e. class on the punctured frequency space, represented by
its weighted L² coordinate. -/
structure W where
  stored : Square

namespace W

private def equiv : W ≃ Square where
  toFun := stored
  invFun := W.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : NormedAddCommGroup W :=
  letI := equiv.addCommGroup
  NormedAddCommGroup.induced _ _ equiv.addEquiv equiv.injective

instance : InnerProductSpace ℂ W :=
  letI := equiv.module ℂ
  InnerProductSpace.induced (equiv.linearEquiv ℂ)

def store : W ≃ₗᵢ[ℂ] Square where
  toLinearEquiv := equiv.linearEquiv ℂ
  norm_map' _ := rfl

instance : CompleteSpace W := store.toIsometryEquiv.completeSpace

instance : Star W where
  star w := ⟨star w.stored⟩

def weight (f : Space → ℂ) (ξ : Space) : ℂ := ‖ξ‖ ^ 2 • f ξ

def rep (w : W) (ξ : Space) : ℂ := (‖ξ‖ ^ 2)⁻¹ • w.stored ξ

theorem measurable_rep (w : W) : Measurable w.rep :=
  (measurable_id.norm.pow_const 2).inv.smul (Lp.stronglyMeasurable w.stored).measurable

@[simp] theorem rep_zero (w : W) : w.rep 0 = 0 := by simp [rep]

theorem punctured : (volume : Measure Space).restrict ({0}ᶜ : Set Space) = volume :=
  Measure.restrict_eq_self_of_ae_mem (Measure.ae_ne volume (0 : Space))

theorem recover (w : W) : weight w.rep =ᵐ[volume] w.stored := by
  filter_upwards [Measure.ae_ne volume (0 : Space)] with ξ hξ
  exact smul_inv_smul₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)) _

theorem rep_iff (w : W) (f : Space → ℂ) :
    w.rep =ᵐ[volume] f ↔ ⇑w.stored =ᵐ[volume] weight f := by
  constructor
  · intro h
    exact w.recover.symm.trans (h.mono fun ξ hξ => congrArg (‖ξ‖ ^ 2 • ·) hξ)
  · intro h
    filter_upwards [h,Measure.ae_ne volume (0 : Space)] with ξ he hn
    rw [rep,he,weight,inv_smul_smul₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))]

theorem ext {w z : W} (h : w.rep =ᵐ[volume] z.rep) : w = z :=
  store.injective (Lp.ext (((w.rep_iff _).mp h).trans z.recover))

theorem mem_weight {w : W} {f : Space → ℂ} (h : w.rep =ᵐ[volume] f) :
    MemLp (weight f) 2 volume :=
  (Lp.memLp w.stored).ae_eq ((w.rep_iff _).mp h)

theorem norm_rep {w : W} {f : Space → ℂ} (h : w.rep =ᵐ[volume] f) :
    ‖w‖ = lpNorm (weight f) 2 volume := by
  change ‖w.stored‖ = _
  rw [Lp.norm_def,eLpNorm_congr_ae ((w.rep_iff _).mp h),toReal_eLpNorm (mem_weight h).1]

theorem existsUnique_of_rep {f : Space → ℂ} (h : MemLp (weight f) 2 volume) :
    ∃! w : W, w.rep =ᵐ[volume] f := by
  let w : W := ⟨h.toLp _⟩
  have he := (w.rep_iff f).mpr h.coeFn_toLp
  exact ⟨w,he,fun z hz => ext (hz.trans he.symm)⟩

theorem rep_star (w : W) : (star w).rep =ᵐ[volume] fun ξ => conj (w.rep ξ) := by
  filter_upwards [Lp.coeFn_star w.stored] with ξ hξ
  change (‖ξ‖ ^ 2)⁻¹ • (star w.stored) ξ = _
  rw [hξ,rep]
  simp [Complex.real_smul]

end W
end Curvature.Atoms.Radial
