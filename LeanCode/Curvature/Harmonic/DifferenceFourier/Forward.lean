import Curvature.Harmonic.DifferenceFourier.Symbol
import Curvature.Sobolev.Homogeneous
import Curvature.Sobolev.RealSobolev
import Curvature.Sobolev.Embedding

/-!
# Forward Sobolev estimates for differences

For `sc:harmonic:ricci-flat-smooth`, steps 1 and 3, the loss per difference
is one derivative with constant one in the whole-space Fourier norm.
The estimates apply to the actual measurable representatives used in
the products, including at the endpoints L² and L∞.
-/

open Filter MeasureTheory
open scoped ENNReal Real
noncomputable section

namespace Curvature.RicciCoordinates.Difference
open Sobolev

variable {n j k : ℕ} {f g : Scalar}

theorem Regular.weighted (hf : Regular n f) :
    MemLp (weightedTransform n (embedL2 (hf.mem.toLp _))) 2 volume :=
  (real_hasL2Partials_iff _ _).mp hf.partials

/-- The order-`n` Fourier norm of the real representative. -/
def Regular.fourierNorm (hf : Regular n f) : ℝ := ‖hf.weighted.toLp _‖

theorem Regular.fourierNorm_nonneg (hf : Regular n f) : 0 ≤ hf.fourierNorm :=
  norm_nonneg _

theorem Regular.realSpace (hf : Regular n f) :
    ∃ u : Hs.realSpace (n : ℝ) 3 ℝ,
      Hs.realPhysical (Nat.cast_nonneg n) u = hf.mem.toLp f ∧ ‖u‖ = hf.fourierNorm := by
  obtain ⟨u,hu⟩ := (Hs.mem_real_integer_iff n _).mpr hf.partials
  refine ⟨u,hu,?_⟩
  have he := Hs.physical_weighted n u.val
  rw [← Hs.embedL2_realPhysical, hu] at he
  have he' : hf.weighted.toLp _ = u.val.stored :=
    Lp.ext (hf.weighted.coeFn_toLp.trans he)
  rw [fourierNorm, he']
  rfl

private theorem Regular.compare (hf : Regular n f) (hg : MemLp g 2 volume)
    (hj : j + k ≤ n)
    (hb : ∀ᵐ ξ ∂volume,
      ‖scalarFourier hg ξ‖ ≤ weight ξ ^ j * ‖scalarFourier hf.mem ξ‖) :
    ∃ h : Regular k g, h.fourierNorm ≤ hf.fourierNorm := by
  have he : ∀ᵐ ξ ∂volume, ‖weightedTransform k (embedL2 (hg.toLp _)) ξ‖ ≤
      ‖weightedTransform n (embedL2 (hf.mem.toLp _)) ξ‖ := by
    filter_upwards [hb] with ξ hξ
    have hw := (weight_pos ξ).le
    change ‖weight ξ ^ k • scalarFourier hg ξ‖ ≤ ‖weight ξ ^ n • scalarFourier hf.mem ξ‖
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hw _),
      Real.norm_of_nonneg (pow_nonneg hw _)]
    refine (mul_le_mul_of_nonneg_left hξ (pow_nonneg hw _)).trans ?_
    rw [← mul_assoc, ← pow_add, add_comm k j]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_weight ξ) hj) (norm_nonneg _)
  have hc : Continuous (fun ξ : X 3 => weight ξ ^ k) := continuous_weight.pow _
  have hm := hf.weighted.of_le (hc.aestronglyMeasurable.smul
    (Lp.aestronglyMeasurable (scalarFourier hg))) he
  let hg' : Regular k g := ⟨hg,(real_hasL2Partials_iff _ _).mpr hm⟩
  refine ⟨hg', Lp.norm_le_norm_of_ae_le ?_⟩
  filter_upwards [hg'.weighted.coeFn_toLp, hf.weighted.coeFn_toLp, he] with ξ hx hy h
  rwa [hx, hy]

/-- Every weak partial of order j costs j derivatives, with no change of
constant even when the remaining order is zero. -/
theorem Regular.partial_bound (hf : Regular n f) {α : MultiIndex 3}
    (hd : HasWeakPartial ⊤ α f g)
    (hj : (∑ e, α e) + k ≤ n) :
    ∃ h : Regular k g, h.fourierNorm ≤ hf.fourierNorm := by
  obtain ⟨u,hu⟩ := hf.partials α (mem_indices.mpr (by omega))
  have he := (HasWeakDeriv.congr hu (ae_restrict_of_ae hf.mem.coeFn_toLp)
    EventuallyEq.rfl).unique hd
  rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at he
  have hg := (Lp.memLp u).ae_eq he
  apply hf.compare hg hj
  have hw := (real_weakPartial_fourier α (hf.mem.toLp _) (hg.toLp _)).mp
    (HasWeakDeriv.congr hd (ae_restrict_of_ae hf.mem.coeFn_toLp.symm)
      (ae_restrict_of_ae hg.coeFn_toLp.symm))
  filter_upwards [hw] with ξ hξ
  rw [scalarFourier, hξ, norm_smul]
  exact mul_le_mul_of_nonneg_right (norm_multiSymbol_le (mem_indices.mpr le_rfl) ξ)
    (norm_nonneg _)

/-- The Fourier norm estimate is valid for each individual step size. -/
theorem Regular.delta_bound (hf : Regular n f) (e : Fin 3) (h : ℝ) (hj : j + k ≤ n) :
    ∃ h' : Regular k (delta e h j f), h'.fourierNorm ≤ hf.fourierNorm := by
  apply hf.compare (memLp_delta hf.mem e h j) hj
  filter_upwards [scalarFourier_delta hf.mem e h j] with ξ hξ
  rw [hξ, norm_smul, norm_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_diffSymbol_le _ _ _).trans (norm_derivSymbol_le _ _)) j) (norm_nonneg _)

theorem Regular.delta_partial_bound (hf : Regular n f) {α : MultiIndex 3}
    (hd : HasWeakPartial ⊤ α f g)
    (e : Fin 3) (h : ℝ) (hj : (∑ a, α a) + (j + k) ≤ n) :
    ∃ h' : Regular k (delta e h j g), h'.fourierNorm ≤ hf.fourierNorm := by
  obtain ⟨hg',hb⟩ := hf.partial_bound hd hj
  obtain ⟨hd',hb'⟩ := hg'.delta_bound e h (j := j) (k := k) le_rfl
  exact ⟨hd',hb'.trans hb⟩

theorem Regular.two_le (hf : Regular n f) : (eLpNorm f 2 volume).toReal ≤ hf.fourierNorm := by
  obtain ⟨u,hu,hu'⟩ := hf.realSpace
  rw [← Lp.norm_toLp f hf.mem, ← hu, Hs.realPhysical_norm, ← hu']
  exact Hs.physical_norm_le _ _

theorem Regular.six_le (hf : Regular 1 f) :
    MemLp f 6 volume ∧ (eLpNorm f 6 volume).toReal ≤ S₃ * hf.fourierNorm := by
  have he (s : ℝ) (hs : 0 ≤ s) (hs' : s = ↑(1:ℕ)) :
      ∃ u : Hs.realSpace s 3 ℝ, Hs.realPhysical hs u = hf.mem.toLp f ∧
        ‖u‖ = hf.fourierNorm := by
    subst s
    exact hf.realSpace
  obtain ⟨u,hu,hu'⟩ := he 1 zero_le_one Nat.cast_one.symm
  obtain ⟨G,hG⟩ := Hs.real_exists_gradient u
  have hG' : ‖G‖ ≤ ‖u‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Hs.real_norm_one_sq hG]
    exact le_add_of_nonneg_left (sq_nonneg _)
  obtain ⟨hm,hb,_⟩ := Homogeneous.h1_l6 ℝ (G := ⇑G) (Lp.memLp _) hG.2
    (fun a => (Lp.memLp G).eval_piLp a)
  rw [hu] at hm hb
  refine ⟨hm.ae_eq hf.mem.coeFn_toLp,?_⟩
  rw [eLpNorm_congr_ae hf.mem.coeFn_toLp, ← Lp.enorm_def] at hb
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (enorm_ne_top (x := G))) hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal S₃_pos.le, toReal_enorm] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hG'.trans_eq hu') S₃_pos.le)

theorem Regular.top_le (hf : Regular 2 f) :
    MemLp f ⊤ volume ∧
      (eLpNorm f ⊤ volume).toReal ≤ (embeddingConstant 3 2).toReal * hf.fourierNorm := by
  obtain ⟨u,hu,hu'⟩ := hf.realSpace
  have hs : (↑(3:ℕ) : ℝ) / 2 < ↑(2:ℕ) := by norm_num
  have he := Hs.realRepresentative_ae hs u (Nat.cast_nonneg _)
  rw [hu] at he
  have hb : ∀ᵐ x ∂volume,
      ‖f x‖ ≤ (embeddingConstant 3 2).toReal * hf.fourierNorm := by
    filter_upwards [he.trans hf.mem.coeFn_toLp] with x hx
    rw [← hx, ← hu']
    simpa using Hs.realRepresentative_bound hs u x
  refine ⟨memLp_top_of_bound hf.mem.1 _ hb,?_⟩
  rw [eLpNorm_exponent_top]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg ENNReal.toReal_nonneg
    hf.fourierNorm_nonneg) (eLpNormEssSup_le_of_ae_bound hb)

theorem Regular.uniform_two (hf : Regular n f) (e : Fin 3) (hj : j ≤ n) :
    Uniform volume 2 (fun h => delta e h j f) := by
  refine ⟨hf.fourierNorm,hf.fourierNorm_nonneg,.of_forall fun h => ?_⟩
  obtain ⟨hd,hb⟩ := hf.delta_bound e h (k := 0) (j := j) hj
  rw [mul_one]
  exact ⟨hd.mem,hd.two_le.trans hb⟩

theorem Regular.uniform_six (hf : Regular n f) (e : Fin 3) (hj : j+1 ≤ n) :
    Uniform volume 6 (fun h => delta e h j f) := by
  refine ⟨S₃ * hf.fourierNorm, mul_nonneg S₃_pos.le hf.fourierNorm_nonneg,
    .of_forall fun h => ?_⟩
  obtain ⟨hd,hb⟩ := hf.delta_bound e h hj
  rw [mul_one]
  exact ⟨hd.six_le.1,hd.six_le.2.trans (mul_le_mul_of_nonneg_left hb S₃_pos.le)⟩

theorem Regular.uniform_top (hf : Regular n f) (e : Fin 3) (hj : j+2 ≤ n) :
    Uniform volume ⊤ (fun h => delta e h j f) := by
  refine ⟨(embeddingConstant 3 2).toReal * hf.fourierNorm,
    mul_nonneg ENNReal.toReal_nonneg hf.fourierNorm_nonneg, .of_forall fun h => ?_⟩
  obtain ⟨hd,hb⟩ := hf.delta_bound e h hj
  rw [mul_one]
  exact ⟨hd.top_le.1,hd.top_le.2.trans (mul_le_mul_of_nonneg_left hb ENNReal.toReal_nonneg)⟩

end Curvature.RicciCoordinates.Difference
