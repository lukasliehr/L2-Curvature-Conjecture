import Curvature.Sharp.Single.Primitive
import Curvature.Fourier.Background.Minkowski

/-!
# Integral majorants on the whole plane

The fixed-time and mixed inequalities are extended-norm estimates.
They do not require a separate integrability assumption on a ray.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Sharp

variable {E : Type*} [NormedAddCommGroup E] {f : ℝ × X → E}

theorem majorant_one (T : ℝ) (hf : StronglyMeasurable f) :
    eLpNorm (majorant T f) 1 volume = eLpNorm f 1 (slab T) := by
  rw [eLpNorm_one_eq_lintegral_enorm,eLpNorm_one_eq_lintegral_enorm,slab,
    lintegral_prod_symm _ hf.enorm.aemeasurable]
  simp only [majorant,enorm_eq_self]

theorem majorant_two (T : ℝ) (hf : StronglyMeasurable f) :
    eLpNorm (majorant T f) 2 volume ≤ tx T 1 2 f := by
  have hh := Fourier.lintegral_minkowski (μ := volume) (ν := time T)
    (f := fun z : X × ℝ => ‖f (z.2,z.1)‖ₑ) (by norm_num : (1:ℝ) ≤ 2)
    (hf.enorm.comp measurable_swap).aemeasurable
  simp only [tx,eLpNorm_one_eq_lintegral_enorm,enorm_eq_self,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofNat,majorant]
  exact hh

variable [NormedSpace ℝ E] {T : ℝ}

theorem primitive_bound (T : ℝ) (f : ℝ × X → E) (t : ℝ) (x : X) :
    ‖primitive T f (t,x)‖ₑ ≤ majorant T f x := by
  rcases lt_or_eq_of_le (le_top : majorant T f x ≤ ⊤) with h|h
  · rw [primitive_eq h]
    exact (enorm_integral_le_lintegral_enorm _).trans (setLIntegral_le_lintegral _ _)
  rw [h]
  exact le_top

theorem primitive_size (T : ℝ) (f : ℝ × X → E) (p : ℝ≥0∞) (t : ℝ) :
    eLpNorm (fun x => primitive T f (t,x)) p volume ≤ eLpNorm (majorant T f) p volume :=
  eLpNorm_mono_enorm fun x => (primitive_bound T f t x).trans_eq (enorm_eq_self _).symm

theorem primitive_sup (T : ℝ) (f : ℝ × X → E) (p : ℝ≥0∞) :
    (⨆ t ∈ Icc 0 T, eLpNorm (fun x => primitive T f (t,x)) p volume) ≤
      eLpNorm (majorant T f) p volume :=
  iSup_le fun t => iSup_le fun _ => primitive_size T f p t

theorem primitive_mixed (T : ℝ) (f : ℝ × X → E) (p : ℝ≥0∞) :
    xt T p ⊤ (primitive T f) ≤ eLpNorm (majorant T f) p volume := by
  refine eLpNorm_mono_enorm fun x => ?_
  simp only [enorm_eq_self,eLpNorm_exponent_top]
  exact eLpNormEssSup_le_of_ae_enorm_bound (.of_forall fun t => primitive_bound T f t x)

variable {p : ℝ≥0∞}

theorem primitive_mem (hf : StronglyMeasurable f)
    (hh : eLpNorm (majorant T f) p volume < ⊤) (t : ℝ) :
    MemLp (fun x => primitive T f (t,x)) p volume :=
  ⟨((primitive_measurable T hf).comp_measurable measurable_prodMk_left).aestronglyMeasurable,
    (primitive_size T f p t).trans_lt hh⟩

def primitiveLp (hf : StronglyMeasurable f) (hh : eLpNorm (majorant T f) p volume < ⊤)
    (t : ℝ) : Lp E p (volume : Measure X) := (primitive_mem hf hh t).toLp _

theorem primitiveLp_ae (hf : StronglyMeasurable f) (hh : eLpNorm (majorant T f) p volume < ⊤)
    (t : ℝ) : ⇑(primitiveLp hf hh t) =ᵐ[volume] fun x => primitive T f (t,x) :=
  (primitive_mem hf hh t).coeFn_toLp

theorem primitiveLp_bound (hf : StronglyMeasurable f) (hh : eLpNorm (majorant T f) p volume < ⊤)
    (t : ℝ) : ‖primitiveLp hf hh t‖ₑ ≤ eLpNorm (majorant T f) p volume := by
  rw [primitiveLp,Lp.enorm_toLp]
  exact primitive_size T f p t

end Curvature.Sharp
