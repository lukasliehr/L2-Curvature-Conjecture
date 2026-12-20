import Curvature.Sobolev.HomogeneousConvolution
import Curvature.Weighted.WeakCalculus.Classical

/-!
# Differentiation for separated supports

A compactly supported smooth kernel agrees with the original on an open
annulus containing all relevant differences. Local uniqueness of weak
derivatives then identifies the top derivative with the convolution by
the classical kernel derivative there.
-/

noncomputable section

open MeasureTheory Filter Set Metric
open scoped ENNReal ContDiff Topology Distributions

namespace Curvature.Extension.Radial

open Sobolev Dyadic

variable {K f : X → ℂ} {M : ℝ} {U : Weighted.Region}

private theorem separated_packet (hM : 0 < M) {x : X}
    (hx : 3*M/4 ≤ ‖x‖ ∧ ‖x‖ ≤ 3*M) :
    packet K (4*M) (M/4) =ᶠ[𝓝 x] K := by
  have ha : 2 * (M/4) < ‖x‖ := by linarith [hx.1]
  have hb : ‖x‖ < 4*M := by linarith [hx.2]
  filter_upwards [continuous_norm.continuousAt.eventually (Ioo_mem_nhds ha hb)] with y hy
  have h₁ := cutoff_scaled_one (by positivity : 0 < 4*M) (show ‖y‖ ≤ 4*M from hy.2.le)
  have h₂ : cutoff ((M/4)⁻¹ • y) = 0 := cutoffR_zero (by positivity) hy.1.le
  rw [packet, h₁, h₂, sub_zero, one_smul]

private theorem separated_convolve {J K : X → ℂ}
    (hU : ∀ x ∈ U, ∀ᵐ y, f y ≠ 0 → 3*M/4 ≤ ‖x-y‖ ∧ ‖x-y‖ ≤ 3*M)
    (he : ∀ z, 3*M/4 ≤ ‖z‖ ∧ ‖z‖ ≤ 3*M → J z = K z) :
    convolve J f =ᵐ[Weighted.vol U] convolve K f := by
  filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
  apply integral_congr_ae
  filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae (hU x hx)]
    with z hz
  by_cases h : f (x-z) = 0
  · rw [h, mul_zero, mul_zero]
  · have hh := hz h
    rw [sub_sub_cancel] at hh
    rw [he z hh]

theorem separated_derivative_of_weak (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x)
    {γ : MultiIndex 3} {g : X → ℂ} (h : HasWeakPartial ⊤ γ (convolve K f) g)
    (hf : MemLp f 2) (hs : ∃ L : ℝ, ∀ᵐ x, L ≤ ‖x‖ → f x = 0)
    (hM : 0 < M) (hU : ∀ x ∈ U, ∀ᵐ y, f y ≠ 0 → 3*M/4 ≤ ‖x-y‖ ∧ ‖x-y‖ ≤ 3*M) :
    g =ᵐ[Weighted.vol U] convolve (lowerKernel γ K) f := by
  let H := packet K (4*M) (M/4)
  have hc' : ContDiff ℝ ∞ H := packet_smooth hc (by positivity) (by positivity)
  have hk : HasCompactSupport H := packet_compact K (by positivity) (by positivity)
  let φ : 𝓓((⊤ : TopologicalSpace.Opens X), ℂ) := ⟨H,hc',hk,subset_univ _⟩
  let ψ := testD (coordinateDirections γ) φ
  have hd : HasWeakPartial ⊤ γ H ψ := by
    unfold ψ
    rw [← directional_testD]
    exact (classical_weak (hc'.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)).contDiffOn γ le_rfl).1
  obtain ⟨L,hL⟩ := hs
  have hh := convolve_weakPartial hd
    (hc'.continuous.integrable_of_hasCompactSupport hk)
    (hc'.continuous.memLp_of_hasCompactSupport hk)
    (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport)
    (ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport)
    (bounded_input_integrable hf hL) hf
  have he : convolve H f =ᵐ[Weighted.vol U] convolve K f :=
    separated_convolve hU fun _ hx ↦ (separated_packet hM hx).eq_of_nhds
  have he' : convolve (⇑ψ) f =ᵐ[Weighted.vol U] convolve (lowerKernel γ K) f := by
    apply separated_convolve hU
    intro z hz
    have hz' : z ≠ 0 := norm_pos_iff.mp (by linarith [hz.1])
    have he : H =ᶠ[𝓝 z] K := separated_packet hM hz
    let vs := coordinateDirections γ
    have he' := directional_eq_iteratedFDeriv isOpen_univ
      (hc'.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl vs.length)).contDiffOn
      le_rfl vs.get (mem_univ z)
    rw [List.ofFn_get] at he'
    unfold ψ
    rw [← directional_testD, lowerKernel_iterated hc γ hz']
    exact he'.trans (congrArg (fun D ↦ D vs.get) (he.iteratedFDeriv ℝ vs.length).eq_of_nhds)
  have h₁ := HasWeakDeriv.restrict h (show U ≤ ⊤ from le_top)
  have h₂ := HasWeakDeriv.restrict hh (show U ≤ ⊤ from le_top)
  exact h₁.unique (h₂.congr he he')

theorem separated_derivative {d : ℕ} (hd : d=1 ∨ d=2) (hK : Homogeneous ((d:ℤ)-3) K)
    (h0 : K 0 = 0) (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x)
    (γ : MultiIndex 3) (hγ : (∑ j, γ j) = d)
    {f : X → ℂ} (hf : MemLp f 2) (hs : ∃ L : ℝ, ∀ᵐ x, L ≤ ‖x‖ → f x = 0)
    (hM : 0 < M) (hU : ∀ x ∈ U, ∀ᵐ y, f y ≠ 0 → 3*M/4 ≤ ‖x-y‖ ∧ ‖x-y‖ ≤ 3*M) :
    Weighted.derivative ⊤ γ (convolve K f) =ᵐ[Weighted.vol U]
      convolve (lowerKernel γ K) f := by
  obtain ⟨_,_,ht⟩ := homogeneous_top_derivatives hd hK h0 hc
  obtain ⟨_,hw,_,_⟩ := ht γ hγ f hf hs
  exact separated_derivative_of_weak hc (Weighted.derivative_spec hw) hf hs hM hU

end Curvature.Extension.Radial
