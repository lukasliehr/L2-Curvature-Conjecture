import Curvature.Extension.Radial.Absolute
import Curvature.Extension.Radial.ShellLocal
import Curvature.Sobolev.HomogeneousConvolution.Separated

/-!
# Weighted derivative bounds for the homogeneous convolution

Top derivatives are controlled in ordinary L² by Fourier analysis.
On separated shells the derivative is represented by the classical
differentiated kernel, even at the top order. The shell estimates then
give a common argument for convergence of all derivatives on compact sets.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Radial

open Sobolev
open Curvature.Extension.Classical (p)

variable {d : ℕ} {K f : X → ℂ} {γ : MultiIndex 3}

theorem top_shell (hK : Homogeneous ((d : ℤ)-3) K)
    (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x) (hγ : (∑ j, γ j) = d)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {f : X → ℂ}, MemLp (fun x => p x • f x) 2 →
      ∀ {j : ℕ} {g : X → ℂ}, HasWeakPartial ⊤ γ (convolve K (piece f j)) g →
      eLpNorm g 2 volume ≤ ENNReal.ofReal C * eLpNorm (piece f j) 2 volume →
      ∀ i, eLpNorm (fun x => gainWeight 0 x • g x) 2 (volume.restrict (shell i)) ≤
        ENNReal.ofReal (B * shellWeight i j * pieceSize f j) := by
  let J := lowerKernel γ K
  have hh : Homogeneous ((0 : ℕ) - (3 : ℤ)) J := by
    simpa only [hγ, Nat.sub_self] using lowerKernel_gain hK hc γ hγ.le
  obtain ⟨A,hA,hfar⟩ := convolve_far (show 0 ≤ 2 by omega) hh (lowerKernel_zero _ _)
    (fun z hz => (lowerKernel_smooth hc γ z hz).continuousAt.continuousWithinAt)
  refine ⟨max (96 * C) A, by positivity, fun {f} hf {j g} h hg i => ?_⟩
  have hs := pieceSize_nonneg f j
  have hw := shellWeight_nonneg i j
  rcases le_or_gt (Nat.dist i j) 3 with hn|hn
  · have hb : eLpNorm g 2 (volume.restrict (shell i)) ≤
        ENNReal.ofReal (C * shellScale i ^ 0) * eLpNorm (piece f j) 2 volume := by
      simpa only [pow_zero, mul_one] using
        (eLpNorm_mono_measure g Measure.restrict_le_self).trans hg
    exact (gain_near_of_le hC hn hf hb).trans (ENNReal.ofReal_le_ofReal (by
      gcongr; exact le_max_left _ _))
  obtain ⟨U,hu,hU⟩ := shell_far hn
  have hM : 0 < max (shellScale i) (shellScale j) :=
    (shellScale_pos i).trans_le (le_max_left _ _)
  have he := separated_derivative_of_weak hc h (piece_L2 hf j).1 (piece_bounded f j)
    (U := U) hM (fun x hx => Eventually.of_forall fun y hy => hU x hx y (piece_mem hy))
  have he' : (fun x => gainWeight 0 x • g x) =ᵐ[volume.restrict (shell i)]
      (fun x => gainWeight 0 x • convolve J (piece f j) x) := by
    filter_upwards [ae_mono (Measure.restrict_mono_set volume hu) he] with x hx
    rw [hx]
  rw [eLpNorm_congr_ae he']
  exact (hfar hf hn).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_right _ _))

theorem convolution_series (hd : d=1 ∨ d=2) (hK : Homogeneous ((d : ℤ)-3) K)
    (h0 : K 0 = 0) (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : X → ℂ}, MemLp (fun x => p x • f x) 2 →
      let G := fun j => convolve K (piece f j)
      MemLp (fun x => gainWeight d x • ∑' j, G j x) 2 ∧
      eLpNorm (fun x => gainWeight d x • ∑' j, G j x) 2 volume ≤
        ENNReal.ofReal C * eLpNorm (fun x => p x • f x) 2 volume ∧
      TendstoLocalL2 ⊤ (fun N x => ∑ j ∈ Finset.range N, G j x) atTop
        (fun x => ∑' j, G j x) := by
  obtain ⟨A,hA,h⟩ := convolve_shell (show d ≤ 2 by omega) hK h0
    (fun x hx => (hc x hx).continuousAt.continuousWithinAt)
    (homogeneous_integrableOn_ball hd hK h0 hc)
  refine ⟨A * rowBound, mul_nonneg hA rowBound_pos.le, fun {f} hf => ?_⟩
  exact (shell_local hf hA d (fun j => convolve_aestronglyMeasurable
    (measurable_off_zero hc) (piece_L2 hf j).1.1) (h hf)).2

theorem weak_sum (hd : d=1 ∨ d=2) (hK : Homogeneous ((d : ℤ)-3) K)
    (h0 : K 0 = 0) (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x)
    (hf : MemLp (fun x => p x • f x) 2) {g : ℕ → X → ℂ}
    (hg : ∀ j, HasWeakPartial ⊤ γ (convolve K (piece f j)) (g j))
    (ht : TendstoLocalL2 ⊤ (fun N x => ∑ j ∈ Finset.range N, g j x) atTop
      (fun x => ∑' j, g j x)) :
    HasWeakPartial ⊤ γ (convolve K f) (fun x => ∑' j, g j x) := by
  obtain ⟨_,_,h⟩ := convolution_series hd hK h0 hc
  let F := fun j => convolve K (piece f j)
  have hw (N : ℕ) : HasWeakPartial ⊤ γ (fun x => ∑ j ∈ Finset.range N, F j x)
      (fun x => ∑ j ∈ Finset.range N, g j x) := by
    exact HasWeakDeriv.finset_sum (Finset.range N) fun j _ => hg j
  have he := (absolute_convolution hd hK h0 hc hf).2
  exact HasWeakDeriv.congr (HasWeakDeriv.closed hw (h hf).2.2 ht)
    (ae_restrict_of_ae he) EventuallyEq.rfl

theorem weighted_derivative (hd : d=1 ∨ d=2) (hK : Homogeneous ((d : ℤ)-3) K)
    (h0 : K 0 = 0) (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x)
    (hγ : (∑ j, γ j) ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : X → ℂ}, MemLp (fun x => p x • f x) 2 →
      ∃ g : X → ℂ, HasWeakPartial ⊤ γ (convolve K f) g ∧
      MemLp (fun x => gainWeight (d - ∑ j, γ j) x • g x) 2 ∧
      eLpNorm (fun x => gainWeight (d - ∑ j, γ j) x • g x) 2 volume ≤
        ENNReal.ofReal C * eLpNorm (fun x => p x • f x) 2 volume ∧
      ((∑ j, γ j) < d → (∀ᵐ x, Integrable (fun y => lowerKernel γ K (x-y) * f y)) ∧
        g =ᵐ[volume] convolve (lowerKernel γ K) f) ∧
      ((∑ j, γ j) = d → eLpNorm g 2 volume ≤ ENNReal.ofReal C * eLpNorm f 2 volume) := by
  rcases lt_or_eq_of_le hγ with hl|ht
  · have he : d - ∑ j, γ j = 1 ∨ d - ∑ j, γ j = 2 := by omega
    have hh := lowerKernel_gain hK hc γ hγ
    have hs := lowerKernel_smooth hc γ
    have hz := lowerKernel_zero γ K
    obtain ⟨C,hC,h⟩ := convolution_series he hh hz hs
    refine ⟨C,hC,fun {f} hf => ?_⟩
    let G := fun j => convolve (lowerKernel γ K) (piece f j)
    have hw (j) : HasWeakPartial ⊤ γ (convolve K (piece f j)) (G j) :=
      (homogeneous_lower_derivatives hd hK h0 hc γ hl (piece_L2 hf j).1 (piece_bounded f j)).1
    obtain ⟨hm,hb,hlim⟩ := h hf
    exact ⟨_, weak_sum hd hK h0 hc hf hw hlim, hm, hb,
      fun _ => absolute_convolution he hh hz hs hf, fun ha => (hl.ne ha).elim⟩
  · obtain ⟨C,hC,h⟩ := homogeneous_top_derivatives hd hK h0 hc
    obtain ⟨A,hA,ha⟩ := top_shell hK hc ht hC
    refine ⟨max (A * rowBound) C, hC.trans (le_max_right _ _), fun {f} hf => ?_⟩
    choose g hw hm hb using fun j => h γ ht _ (piece_L2 hf j).1 (piece_bounded f j)
    obtain ⟨hs,hg,hb',hlim⟩ := shell_local hf hA 0 (fun j => (hm j).1)
      (fun i j => ha hf (hw j) (hb j) i)
    have htop := summed_top_bound hd hK h0 hc (h γ ht) hf hw hm
      (hs.mono fun _ hx => hx.of_norm)
    rw [ht, Nat.sub_self]
    refine ⟨_, weak_sum hd hK h0 hc hf hw hlim, hg, ?_, fun h' => (lt_irrefl _ h').elim,
      fun _ => ?_⟩
    · exact hb'.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
    · exact htop.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)

end Curvature.Extension.Radial
