import Curvature.Sharp.Sobolev.Embedding

/-!
# Sharp homogeneous interpolation

Compute the first Fourier moment using Plancherel for the
two weak derivatives. Hölder interpolates these moments directly
with no inhomogeneous low-frequency term.
-/

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal NNReal Real Topology InnerProductSpace SchwartzMap ComplexConjugate
noncomputable section

namespace Curvature.Sharp.PlaneSobolev
open Curvature.Sobolev (L2Class Hs Gradient HasWeakGradient Complexified weight)

variable {s t a b : ℝ} {E : Type*} [NormedAddCommGroup E]


private theorem holder_pair (hs : s ∈ Ioo (0:ℝ) 1) :
    ENNReal.HolderTriple (ENNReal.ofReal (2/(1-s))) (ENNReal.ofReal (2/s)) 2 := by
  have he : Real.HolderTriple (2/(1-s)) (2/s) 2 := by
    refine ⟨?_,div_pos (by norm_num) (sub_pos.mpr hs.2),div_pos (by norm_num) hs.1⟩
    rw [inv_div,inv_div]
    ring
  simpa only [ENNReal.ofReal_ofNat] using he.ennrealOfReal

private theorem factor (h : 0 < t) (u : X → E) :
    eLpNorm (fun x => ‖u x‖^t) (ENNReal.ofReal (2/t)) volume = eLpNorm u 2 volume ^ t := by
  rw [eLpNorm_norm_rpow u h,← ENNReal.ofReal_mul (by positivity : 0 ≤ 2/t),
    div_mul_cancel₀ _ h.ne',ENNReal.ofReal_ofNat]

variable [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem interpolate (hs : s ∈ Ioo (0:ℝ) 1) (u : L2Class 2 E)
    (hu : MemLp (homogeneousWeight 1 u) 2) :
    MemLp (homogeneousWeight s u) 2 ∧
    eLpNorm (homogeneousWeight s u) 2 volume ≤
      ‖u‖ₑ ^ (1-s) * eLpNorm (homogeneousWeight 1 u) 2 volume ^ s := by
  letI := holder_pair hs
  have hs₀ := hs.1
  have hs₁ := sub_pos.mpr hs.2
  have h₀ : AEStronglyMeasurable (fun ξ => ‖u ξ‖^(1-s)) volume :=
    ((Lp.memLp u).1.norm.aemeasurable.pow_const _).aestronglyMeasurable
  have h₁ : AEStronglyMeasurable (fun ξ => ‖homogeneousWeight 1 u ξ‖^s) volume :=
    (hu.1.norm.aemeasurable.pow_const _).aestronglyMeasurable
  have hh := eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal (2/(1-s)))
    (q := ENNReal.ofReal (2/s)) (r := 2) h₁ h₀
  rw [factor hs₁,factor hs₀,← Lp.enorm_def] at hh
  have he : eLpNorm (homogeneousWeight s u) 2 volume ≤
      ‖u‖ₑ ^ (1-s) * eLpNorm (homogeneousWeight 1 u) 2 volume ^ s := by
    refine (eLpNorm_mono_ae_real (.of_forall fun ξ => ?_)).trans hh
    have hr := radius_nonneg ξ
    rw [homogeneousWeight,norm_smul,Real.norm_of_nonneg (by positivity),
      Pi.smul_apply',smul_eq_mul,homogeneousWeight,Real.rpow_one,norm_smul,
      Real.norm_of_nonneg hr,Real.mul_rpow hr (norm_nonneg _),mul_left_comm,
      ← Real.rpow_add_of_nonneg (norm_nonneg _) hs₁.le hs₀.le,sub_add_cancel,Real.rpow_one]
  exact ⟨⟨(continuous_radius.measurable.pow_const s).aestronglyMeasurable.smul (Lp.memLp u).1,
    he.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hs₁.le enorm_ne_top)
      (ENNReal.rpow_lt_top_of_nonneg hs₀.le hu.2.ne))⟩,he⟩

theorem first_moment (f : H 1 E) (g : L2Class 2 (Gradient 2 E))
    (hg : HasWeakGradient ⊤ (Hs.physical zero_le_one f) g) :
    let u := (𝓕 (Hs.physical zero_le_one f) : L2Class 2 E)
    MemLp (homogeneousWeight 1 u) 2 ∧ eLpNorm (homogeneousWeight 1 u) 2 volume = ‖g‖ₑ := by
  intro u
  have hh : ∀ᵐ ξ, ‖f.stored ξ‖^2 = ‖u ξ‖^2 + ‖homogeneousWeight 1 u ξ‖^2 := by
    filter_upwards [Hs.fourier_physical zero_le_one f] with ξ hξ
    change u ξ = _ at hξ
    have hr := radius_nonneg ξ
    rw [← f.recover ξ,← hξ,Real.rpow_one,homogeneousWeight,Real.rpow_one,
      norm_smul,norm_smul,Real.norm_of_nonneg hr,Real.norm_of_nonneg (Sobolev.weight_pos _).le,
      mul_pow,Sobolev.weight_sq,radius]
    ring
  have hm : MemLp (homogeneousWeight 1 u) 2 :=
    (Lp.memLp f.stored).mono
      ((continuous_radius.measurable.pow_const (1:ℝ)).aestronglyMeasurable.smul (Lp.memLp u).1)
      (hh.mono fun ξ h => le_of_sq_le_sq (by linarith [sq_nonneg ‖u ξ‖]) (norm_nonneg _))
  have hi := Sobolev.l2_sq_integrable u
  have hj := (memLp_two_iff_integrable_sq_norm hm.1).mp hm
  let v := hm.toLp _
  have he : ‖f‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    change ‖f.stored‖^2 = _
    rw [Sobolev.l2_norm_sq,integral_congr_ae hh,integral_add hi hj,
      ← Sobolev.l2_norm_sq,Sobolev.l2_norm_sq v]
    refine congrArg (_ + ·) (integral_congr_ae ?_)
    filter_upwards [hm.coeFn_toLp] with ξ hξ
    change v ξ = _ at hξ
    rw [hξ]
  have hnorm : ‖u‖ = ‖Hs.physical zero_le_one f‖ := Lp.norm_fourier_eq _
  rw [Hs.norm_one_sq hg,hnorm,add_right_inj] at he
  have hvg := (sq_eq_sq₀ (norm_nonneg g) (norm_nonneg v)).mp he
  refine ⟨hm,?_⟩
  rw [← Lp.enorm_toLp hm,← ofReal_norm,← ofReal_norm,← hvg]

theorem homogeneous (hs : s ∈ Ioo (0:ℝ) 1) (f : H 1 E) (g : L2Class 2 (Gradient 2 E))
    (hg : HasWeakGradient ⊤ (Hs.physical zero_le_one f) g) :
    eLpNorm ⇑(Hs.physical zero_le_one f) (ENNReal.ofReal (p s)) volume ≤
      ENNReal.ofReal (C s) * (‖Hs.physical zero_le_one f‖ₑ ^ (1-s) * ‖g‖ₑ ^ s) := by
  let u := (𝓕 (Hs.physical zero_le_one f) : L2Class 2 E)
  obtain ⟨h₁,he⟩ := first_moment f g hg
  obtain ⟨hu,hh⟩ := interpolate hs u h₁
  have hn : ‖u‖ₑ = ‖Hs.physical zero_le_one f‖ₑ := by
    rw [← ofReal_norm,← ofReal_norm,Lp.norm_fourier_eq]
  rw [hn,he] at hh
  have hb := (embedding_moment hs u hu).trans (mul_le_mul_right hh _)
  rw [fourierInv_fourier_eq] at hb
  exact hb

end Curvature.Sharp.PlaneSobolev
