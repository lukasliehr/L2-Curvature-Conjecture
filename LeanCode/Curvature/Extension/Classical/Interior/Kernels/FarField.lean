import Curvature.Extension.Classical.Interior.Kernels.Integral
import Curvature.Extension.Classical.Interior.Representatives

/-!
# A globally smooth replacement for separated sources

At points of separation the rescaled regularizations agree exactly with
the two original convolutions. Globally, the high and low kernels have
disjoint output slots. We retain their distinct orders through projection.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Interior

namespace Kernels

attribute [local instance] kernelENorm

def farField (c b : ℝ) (w : Radial.Dir → X → SourceValue) :=
  family 1 c b high w + family 2 c b low w

variable {c b : ℝ} {w : Radial.Dir → X → SourceValue} {S : Set X} {μ : X → ℝ}

theorem farField_smooth (hc : 0 < c) (hb : 0 < b)
    (hw : ∀ a, Continuous (w a)) (hi : ∀ a, Integrable (w a)) :
    ContDiff ℝ ∞ (farField c b w) :=
  (family_smooth (q := 1) hc hb high_smooth high_homogeneous hw hi).add
    (family_smooth (q := 2) hc hb low_smooth low_homogeneous hw hi)

theorem farField_eq (hc : 0 < c) (hb : 0 < b)
    (hw : ∀ a, Continuous (w a)) (hi : ∀ a, Integrable (w a)) (x : X)
    (hs : ∀ a y, w a y ≠ 0 → c*b/2 ≤ ‖x-y‖) :
    farField c b w x = shellConvolve w x := by
  rw [farField, Pi.add_apply, family, family, shellConvolve, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hi₁ := convolution_integrable (regular_smooth hc (high_smooth a) 1 b)
    (regular_bounded hc hb high_smooth high_homogeneous a) (hw a) (hi a) x
  have hi₂ := convolution_integrable (regular_smooth hc (low_smooth a) 2 b)
    (regular_bounded hc hb low_smooth low_homogeneous a) (hw a) (hi a) x
  rw [convolution, convolution, ← integral_add hi₁ hi₂]
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : w a y = 0
  · simp [h]
  rw [regular_eq hc hb (q := 1) (high_homogeneous a) (hs a y h),
    regular_eq hc hb (q := 2) (low_homogeneous a) (hs a y h), Kernels.split]
  rfl

theorem farField_germ (hc : 0 < c) (hb : 0 < b)
    (hw : ∀ a, Continuous (w a)) (hi : ∀ a, Integrable (w a))
    (hp : ∀ᶠ x in 𝓝ˢ S, μ x = 1)
    (hs : ∀ x ∈ tsupport μ, ∀ a y, w a y ≠ 0 → c*b ≤ ‖x-y‖) :
    farField c b w =ᶠ[𝓝ˢ S] shellConvolve w := by
  filter_upwards [hp] with x hx
  have hx' : x ∈ tsupport μ := subset_tsupport μ (show μ x ≠ 0 from hx.symm ▸ one_ne_zero)
  exact farField_eq hc hb hw hi x fun a y h =>
    (half_le_self (mul_nonneg hc.le hb.le)).trans (hs _ hx' a y h)

private theorem projected_zero {q : ℕ} {K : Radial.Dir → X → KernelValue}
    (hc : 0 < c) (hb : 0 < b)
    (hw : ∀ a, Continuous (w a)) (hi : ∀ a, Integrable (w a))
    (hs : ∀ a z, z ≠ 0 → ContDiffAt ℝ ∞ (K a) z)
    (hh : ∀ a, Radial.Homogeneous (-(q : ℤ)) (K a))
    (L : CorrectionValue →L[ℝ] Sym) (hz : ∀ a z u, L (K a z u) = 0) (x : X) :
    L (family q c b K w x) = 0 := by
  rw [family, map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  have hi' := convolution_integrable (regular_smooth hc (hs a) q b)
    (regular_bounded hc hb hs hh a) (hw a) (hi a) x
  rw [convolution, ← L.integral_comp_comm hi']
  simp only [regular, removed, smul_apply, map_smul, hz, smul_zero, integral_zero]

theorem farField_first (hc : 0 < c) (hb : 0 < b)
    (hw : ∀ a, Continuous (w a)) (hi : ∀ a, Integrable (w a)) :
    firstL ∘ farField c b w = firstL ∘ family 1 c b high w := by
  have hz (a z u) : firstL (low a z u) = 0 :=
    Subtype.ext (entries.injective ((low_first a z u).trans (map_zero entries).symm))
  funext x
  rw [Function.comp_apply, farField, Pi.add_apply, map_add,
    projected_zero (q := 2) hc hb hw hi low_smooth low_homogeneous firstL hz, add_zero]
  rfl

theorem farField_second (hc : 0 < c) (hb : 0 < b)
    (hw : ∀ a, Continuous (w a)) (hi : ∀ a, Integrable (w a)) :
    secondL ∘ farField c b w = secondL ∘ family 2 c b low w := by
  have hz (a z u) : secondL (high a z u) = 0 :=
    Subtype.ext (entries.injective ((high_second a z u).trans (map_zero entries).symm))
  funext x
  rw [Function.comp_apply, farField, Pi.add_apply, map_add,
    projected_zero (q := 1) hc hb hw hi high_smooth high_homogeneous secondL hz, zero_add]
  rfl

end Kernels
open Kernels

theorem kernel_far_smooth (w : Radial.Dir → X → SourceValue) (μ : X → ℝ) (S : Set X)
    {c b : ℝ} (hc : 0 < c) (hb : 0 < b) (hw : ∀ a, ContDiff ℝ ∞ (w a))
    (hi : ∀ a, Integrable (w a)) (_hμ : ContDiff ℝ ∞ μ)
    (hp : ∀ᶠ x in 𝓝ˢ S, μ x = 1)
    (hs : ∀ x ∈ tsupport μ, ∀ a y, w a y ≠ 0 → c*b ≤ ‖x-y‖) :
    ∀ x ∈ S, ContDiffAt ℝ ∞ (shellConvolve w) x := by
  intro x hx
  have h := farField_germ hc hb (fun a => (hw a).continuous) hi hp hs
  exact (farField_smooth hc hb (fun a => (hw a).continuous) hi).contDiffAt.congr_of_eventuallyEq
    (h.symm.filter_mono (nhds_le_nhdsSet hx))

end Curvature.Extension.Classical.Interior
