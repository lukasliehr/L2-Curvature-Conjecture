import Curvature.ProductSlab.Atoms.Partition
import Curvature.ProductSlab.Atoms.Product

/-!
# Band bounds on a framed normal product

Definition `st:fm163-1:bands`. The annular integrals `S_σf_p` are smooth up to the time faces. The
band bounds with constant K are the four `L⁴(dℳ)` bounds of `dS_σf_p` and `d²S_σf_p` and the mixed
bound of `dS_σf_p` for negative p. They hold for all classes with `λ²f ∈ L²(dξ)`, the arrays belong
to the spaces, and every measurable restriction in time satisfies the same bounds.
-/

open Filter MeasureTheory Set Manifold
open scoped ContDiff ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open Optical.NormalizedPhase.Interval (incl)
open Restart.Completed.Annular (LocallyExtends waveIntegral waveIntegral_congr waveIntegral_smooth
  smoothScalar_iff)
open Strichartz (Annular)
open Wave (Point)
open Wave.Normal

attribute [local instance] Time.Domain.charts Time.Domain.manifold

section Smooth

variable {S : ℝ} {u : Sphere → Point 3 → ℝ} {f : Space → ℂ}

theorem extends_contDiff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {v : Space → V}
    (hv : LocallyExtends 𝓘(ℝ,Space) ∞ v) : ContDiff ℝ ∞ v := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  obtain ⟨g,D,hD,hm,hg,he⟩ := hv x x (mem_extChartAt_source x)
  simp only [mfld_simps] at hm he
  refine (hg.contDiffAt (hD.mem_nhds hm)).congr_of_eventuallyEq ?_
  filter_upwards [hD.mem_nhds hm] with y hy using (he hy).symm

/-- The annular integrals are smooth on the closed slab. -/
theorem waveIntegral_strip (h₀ : 0 ≤ S) (hu : JointlySmooth S u) (hf : Annular f) :
    ContDiffOn ℝ ∞ (waveIntegral (fun q : Point 3 × Sphere => u q.2 q.1) f) (strip 0 S) := by
  obtain ⟨r₁,r₂,-,-,hA⟩ := hf.support
  rcases h₀.eq_or_lt with h | h
  · subst h
    have hs := extends_contDiff (waveIntegral_smooth (hu.2 rfl) hf.memLp hA)
    refine (hs.comp contDiff_snd).contDiffOn.congr fun p hp => ?_
    have hp' : p = ((0:ℝ),p.2) := Prod.ext (le_antisymm hp.1.2 hp.1.1) rfl
    rw [hp']
    rfl
  · let W : Window S := ⟨0,S,h,Subset.rfl⟩
    have he : LocallyExtends Optical.NormalizedPhase.Interval.model ∞
        (waveIntegral (fun q : (W.J × Space) × Sphere => u q.2 (incl q.1)) f) :=
      waveIntegral_smooth (hu.1 h) hf.memLp hA
    have hr := strip_smooth W (F := fun p => Complex.reCLM (waveIntegral
      (fun q : Point 3 × Sphere => u q.2 q.1) f p))
      (smoothScalar_iff.mpr (Impulse.extends_clm he Complex.reCLM)) fun _ => rfl
    have hi := strip_smooth W (F := fun p => Complex.imCLM (waveIntegral
      (fun q : Point 3 × Sphere => u q.2 q.1) f p))
      (smoothScalar_iff.mpr (Impulse.extends_clm he Complex.imCLM)) fun _ => rfl
    exact ((Complex.ofRealCLM.contDiff.comp_contDiffOn hr).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn hi).mul contDiffOn_const)).congr fun p _ =>
        (Complex.re_add_im _).symm

end Smooth

namespace Product

variable {S : ℝ} (P : Product S)

/-- The annular integral `S_σf = ∫ e^{iλu_{σ,ξ/λ}}f(ξ) dξ`, with integrand zero at the origin. -/
def wave (σ : Sign) (f : Space → ℂ) : Point 3 → ℂ :=
  waveIntegral (fun q : Point 3 × Sphere => P.u σ q.2 q.1) f

theorem wave_smooth (σ : Sign) {f : Space → ℂ} (hf : Annular f) :
    ContDiffOn ℝ ∞ (P.wave σ f) (strip 0 S) := waveIntegral_strip P.nonneg (P.smooth_u σ) hf

theorem wave_congr (σ : Sign) {f f' : Space → ℂ} (h : f =ᵐ[volume] f') :
    P.wave σ f = P.wave σ f' := waveIntegral_congr h _

/-- The band bounds with constant K. -/
structure Bands (ψ : Partition) (K : ℝ) : Prop where
  one_le : 1 ≤ K
  first_high : ∀ (σ : Sign) (p : ℤ) (f : Space → ℂ), Measurable f → MemLp (weighted f) 2 volume →
    0 ≤ p → eLpNorm (P.grad (P.wave σ (ψ.piece f p))) 4 P.vol ≤
      ENNReal.ofReal (K * 2 ^ (-(p:ℝ) / 2)) * ψ.mass f p
  second_high : ∀ (σ : Sign) (p : ℤ) (f : Space → ℂ), Measurable f → MemLp (weighted f) 2 volume →
    0 ≤ p → eLpNorm (P.grad₂ (P.wave σ (ψ.piece f p))) 4 P.vol ≤
      ENNReal.ofReal (K * 2 ^ ((p:ℝ) / 2)) * ψ.mass f p
  first_low : ∀ (σ : Sign) (p : ℤ) (f : Space → ℂ), Measurable f → MemLp (weighted f) 2 volume →
    p < 0 → eLpNorm (P.grad (P.wave σ (ψ.piece f p))) 4 P.vol ≤
      ENNReal.ofReal (K * 2 ^ (-(p:ℝ) / 4)) * ψ.mass f p
  second_low : ∀ (σ : Sign) (p : ℤ) (f : Space → ℂ), Measurable f → MemLp (weighted f) 2 volume →
    p < 0 → eLpNorm (P.grad₂ (P.wave σ (ψ.piece f p))) 4 P.vol ≤
      ENNReal.ofReal (K * 2 ^ ((p:ℝ) / 4)) * ψ.mass f p
  mixed_low : ∀ (σ : Sign) (p : ℤ) (f : Space → ℂ), Measurable f → MemLp (weighted f) 2 volume →
    p < 0 → P.mixed 2 7 (P.grad (P.wave σ (ψ.piece f p))) ≤
      ENNReal.ofReal (K * 2 ^ ((p:ℝ) / 14)) * ψ.mass f p

variable {P} {ψ : Partition} {K : ℝ} {f : Space → ℂ} (h : MemLp (weighted f) 2 volume) (σ : Sign)
    (p : ℤ)

include h

/-- A Borel representative of an amplitude has the same bands and waves. -/
theorem exists_borel : ∃ f', Measurable f' ∧ MemLp (weighted f') 2 volume ∧
    (∀ p, ψ.mass f' p = ψ.mass f p) ∧ ∀ σ p, P.wave σ (ψ.piece f' p) = P.wave σ (ψ.piece f p) := by
  have hm := measurable_of_weighted h.1
  have he : hm.mk f =ᵐ[volume] f := hm.ae_eq_mk.symm
  have hw {f₁ f₂ : Space → ℂ} (h : f₁ =ᵐ[volume] f₂) : weighted f₁ =ᵐ[volume] weighted f₂ := by
    filter_upwards [h] with ξ hξ
    rw [weighted,weighted,hξ]
  exact ⟨hm.mk f,hm.stronglyMeasurable_mk.measurable,h.ae_eq (hw he).symm,
    fun p => eLpNorm_congr_ae (hw (ψ.piece_congr he)),fun σ p => P.wave_congr σ (ψ.piece_congr he)⟩

theorem band_smooth : ContDiffOn ℝ ∞ (P.wave σ (ψ.piece f p)) (strip 0 S) :=
  P.wave_smooth σ (ψ.annular h)

namespace Bands

variable (hb : P.Bands ψ K)
include hb

/-- The factor of the first derivatives. -/
theorem first : eLpNorm (P.grad (P.wave σ (ψ.piece f p))) 4 P.vol ≤
    ENNReal.ofReal (K * if 0 ≤ p then 2 ^ (-(p:ℝ) / 2) else 2 ^ (-(p:ℝ) / 4)) * ψ.mass f p := by
  obtain ⟨f',hf,hm,h₁,h₂⟩ := exists_borel (P := P) (ψ := ψ) h
  rw [← h₁,← h₂]
  split_ifs with hp
  · exact hb.first_high σ p f' hf hm hp
  · exact hb.first_low σ p f' hf hm (not_le.mp hp)

/-- The factor of the second derivatives. -/
theorem second : eLpNorm (P.grad₂ (P.wave σ (ψ.piece f p))) 4 P.vol ≤
    ENNReal.ofReal (K * if 0 ≤ p then 2 ^ ((p:ℝ) / 2) else 2 ^ ((p:ℝ) / 4)) * ψ.mass f p := by
  obtain ⟨f',hf,hm,h₁,h₂⟩ := exists_borel (P := P) (ψ := ψ) h
  rw [← h₁,← h₂]
  split_ifs with hp
  · exact hb.second_high σ p f' hf hm hp
  · exact hb.second_low σ p f' hf hm (not_le.mp hp)

theorem mixed (hp : p < 0) : P.mixed 2 7 (P.grad (P.wave σ (ψ.piece f p))) ≤
    ENNReal.ofReal (K * 2 ^ ((p:ℝ) / 14)) * ψ.mass f p := by
  obtain ⟨f',hf,hm,h₁,h₂⟩ := exists_borel (P := P) (ψ := ψ) h
  rw [← h₁,← h₂]
  exact hb.mixed_low σ p f' hf hm hp

/-- The arrays belong to `L⁴(dℳ)`. -/
theorem memLp : MemLp (P.grad (P.wave σ (ψ.piece f p))) 4 P.vol ∧
    MemLp (P.grad₂ (P.wave σ (ψ.piece f p))) 4 P.vol :=
  ⟨⟨P.measurable_on (P.grad_smooth (band_smooth h σ p)).continuousOn Subset.rfl,
      (hb.first h σ p).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ψ.mass_lt h))⟩,
    ⟨P.measurable_on (P.grad₂_smooth (band_smooth h σ p)).continuousOn Subset.rfl,
      (hb.second h σ p).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ψ.mass_lt h))⟩⟩

/-- For negative p the array `dS_σf_p` belongs to `L²_tL⁷`. -/
theorem memMixed (hp : p < 0) :
    AEMeasurable (P.sliceNorm 7 (P.grad (P.wave σ (ψ.piece f p)))) (volume.restrict (Icc 0 S)) ∧
      P.mixed 2 7 (P.grad (P.wave σ (ψ.piece f p))) < ⊤ :=
  ⟨P.sliceNorm_measurable ((P.grad_smooth (band_smooth h σ p)).continuousOn.aestronglyMeasurable
      (strip_measurable S)) (by norm_num) (by norm_num),
    (hb.mixed h σ p hp).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ψ.mass_lt h))⟩

/-- Restriction to a measurable set of times preserves the band bounds. -/
theorem restrict (J : Set ℝ) :
    eLpNorm (P.grad (P.wave σ (ψ.piece f p))) 4 (P.vol.restrict (J ×ˢ univ)) ≤
      ENNReal.ofReal (K * if 0 ≤ p then 2 ^ (-(p:ℝ) / 2) else 2 ^ (-(p:ℝ) / 4)) * ψ.mass f p ∧
    eLpNorm (P.grad₂ (P.wave σ (ψ.piece f p))) 4 (P.vol.restrict (J ×ˢ univ)) ≤
      ENNReal.ofReal (K * if 0 ≤ p then 2 ^ ((p:ℝ) / 2) else 2 ^ ((p:ℝ) / 4)) * ψ.mass f p ∧
    (p < 0 → P.mixedOn J 2 7 (P.grad (P.wave σ (ψ.piece f p))) ≤
      ENNReal.ofReal (K * 2 ^ ((p:ℝ) / 14)) * ψ.mass f p) :=
  ⟨(eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hb.first h σ p),
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hb.second h σ p),
    fun hp => (P.mixedOn_le J 2 7 _).trans (hb.mixed h σ p hp)⟩

omit h in
/-- The band bounds persist for larger constants. -/
theorem mono {K' : ℝ} (hK : K ≤ K') : P.Bands ψ K' := by
  have hc (r : ℝ) (b : ℝ≥0∞) :
      ENNReal.ofReal (K * 2 ^ r) * b ≤ ENNReal.ofReal (K' * 2 ^ r) * b :=
    mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg zero_le_two r))) b
  exact ⟨hb.one_le.trans hK,fun σ p f h₁ h₂ h₃ => (hb.first_high σ p f h₁ h₂ h₃).trans (hc _ _),
    fun σ p f h₁ h₂ h₃ => (hb.second_high σ p f h₁ h₂ h₃).trans (hc _ _),
    fun σ p f h₁ h₂ h₃ => (hb.first_low σ p f h₁ h₂ h₃).trans (hc _ _),
    fun σ p f h₁ h₂ h₃ => (hb.second_low σ p f h₁ h₂ h₃).trans (hc _ _),
    fun σ p f h₁ h₂ h₃ => (hb.mixed_low σ p f h₁ h₂ h₃).trans (hc _ _)⟩

end Bands

end Product

end Curvature.ProductSlab.FixedPhase
