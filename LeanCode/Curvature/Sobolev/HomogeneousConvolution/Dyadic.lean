import Curvature.Extension.Radial.Homogeneous
import Curvature.Extension.Radial.Convolution
import Curvature.Sobolev.IntegerOrder

/-!
# Dyadic truncations of a homogeneous kernel

These are the physical-space differences of cutoffs in
`sc:ce-radial:first-order`. The finite sums telescope at every point.
-/

noncomputable section

open MeasureTheory Filter Set Metric FourierTransform
open scoped ENNReal Real SchwartzMap Topology ContDiff

namespace Curvature.Extension.Radial.Dyadic

open Sobolev

def scales (N : ℕ) : Finset ℤ :=
  (Finset.range (2 * N + 1)).image fun j : ℕ ↦ (j : ℤ) - N

theorem mem_scales {n : ℤ} {N : ℕ} : n ∈ scales N ↔ -(N : ℤ) ≤ n ∧ n ≤ N := by
  simp only [scales, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    omega
  · intro hn
    exact ⟨(n + N).toNat, by omega, by omega⟩

theorem scales_tendsto : Tendsto scales atTop atTop := by
  refine tendsto_atTop_finset_of_monotone ?_ fun n ↦ ⟨n.natAbs, mem_scales.mpr (by omega)⟩
  intro i j hij n hn
  rw [mem_scales] at *
  omega

theorem telescope {A : Type*} [AddCommGroup A] (g : ℤ → A) (N : ℕ) :
    ∑ n ∈ scales N, (g n - g (n - 1)) = g N - g (-(N : ℤ) - 1) := by
  unfold scales
  have hi : Set.InjOn (fun i : ℕ ↦ (i : ℤ) - N) ↑(Finset.range (2 * N + 1)) := by
    intro i _ j _ he
    change (i : ℤ) - N = (j : ℤ) - N at he
    omega
  rw [Finset.sum_image hi]
  have he (i : ℕ) : g ((↑(i+1) : ℤ) - N - 1) = g ((i : ℤ) - N) := by congr 1; omega
  have hh := Finset.sum_range_sub (fun i ↦ g ((i : ℤ) - N - 1)) (2 * N + 1)
  simp_rw [he] at hh
  rw [hh]
  congr 2 <;> omega

def scale (n : ℤ) : ℝ := (2 : ℝ) ^ n

theorem scale_pos (n : ℤ) : 0 < scale n := by unfold scale; positivity

theorem scale_succ (n : ℤ) : scale (n+1) = 2 * scale n := by
  rw [scale, scale, zpow_add₀ (by norm_num), zpow_one, mul_comm]

theorem scale_prev (n : ℤ) : (scale (n-1))⁻¹ = 2 * (scale n)⁻¹ := by
  rw [scale, scale, zpow_sub₀ (by norm_num), zpow_one, inv_div, div_eq_mul_inv]

def packet (K : X → ℂ) (t s : ℝ) (x : X) :=
  (cutoff (t⁻¹ • x) - cutoff (s⁻¹ • x)) • K x

def shell (K : X → ℂ) := packet K 1 (1 / 2)

def piece (K : X → ℂ) (n : ℤ) := packet K (scale n) (scale (n-1))

def trunc (K : X → ℂ) (N : ℕ) := packet K (scale N) (scale (-(N : ℤ)-1))

variable {K : X → ℂ} {s t : ℝ}

theorem packet_smooth (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x)
    (ht : 0 < t) (hs : 0 < s) : ContDiff ℝ ∞ (packet K t s) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have hz : packet K t s =ᶠ[𝓝 0] fun _ ↦ 0 := by
      filter_upwards [ball_mem_nhds (0 : X) (lt_min ht hs)] with y hy
      have hy' : ‖y‖ < min t s := by simpa [mem_ball] using hy
      rw [packet, cutoff_scaled_one ht (hy'.le.trans (min_le_left _ _)),
        cutoff_scaled_one hs (hy'.le.trans (min_le_right _ _)), sub_self, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq hz
  · have h (r : ℝ) : ContDiff ℝ ∞ (fun x : X ↦ cutoff (r⁻¹ • x)) :=
      cutoff_smooth.comp (f := fun x ↦ r⁻¹ • x) (by fun_prop)
    exact ((h t).contDiffAt.sub (h s).contDiffAt).smul (hc _ hx)

theorem packet_compact (K : X → ℂ) (ht : 0 < t) (hs : 0 < s) :
    HasCompactSupport (packet K t s) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : X) (2 * max t s)) ?_
  refine Function.support_subset_iff'.mpr fun x hx ↦ ?_
  have h : 2 * max t s < ‖x‖ := by simpa [mem_closedBall] using hx
  have he (r : ℝ) (hr : 0 < r) (hr' : r ≤ max t s) : cutoff (r⁻¹ • x) = 0 := by
    apply cutoff_zero
    rw [norm_smul, Real.norm_of_nonneg (by positivity), le_inv_mul_iff₀ hr]
    linarith
  rw [packet, he t ht (le_max_left _ _), he s hs (le_max_right _ _), sub_self, zero_smul]

theorem packet_bound (K : X → ℂ) (t s : ℝ) (x : X) : ‖packet K t s x‖ ≤ ‖K x‖ := by
  rw [packet, norm_smul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [cutoff_nonneg (t⁻¹ • x), cutoff_le_one (t⁻¹ • x),
    cutoff_nonneg (s⁻¹ • x), cutoff_le_one (s⁻¹ • x)]

theorem trunc_sum (K : X → ℂ) (N : ℕ) (x : X) :
    trunc K N x = ∑ n ∈ scales N, piece K n x := by
  unfold trunc piece packet
  simp_rw [sub_smul]
  exact (telescope (fun n ↦ cutoff ((scale n)⁻¹ • x) • K x) N).symm

theorem piece_eq {d : ℕ} (hK : Homogeneous ((d : ℤ) - 3) K) (h0 : K 0 = 0)
    (n : ℤ) (x : X) :
    piece K n x = scale n ^ ((d : ℤ) - 3) • shell K ((scale n)⁻¹ • x) := by
  by_cases hx : x = 0
  · simp [piece, packet, shell, hx, h0]
  have hs := scale_pos n
  have he := hK (scale n) hs ((scale n)⁻¹ • x) (smul_ne_zero (inv_ne_zero hs.ne') hx)
  rw [smul_inv_smul₀ hs.ne'] at he
  rw [piece, packet, scale_prev, shell, packet, smul_comm (scale n ^ ((d : ℤ) - 3)) _ _,
    ← he, mul_smul]
  norm_num

theorem trunc_eventually (h0 : K 0 = 0) (x : X) :
    (fun N ↦ trunc K N x) =ᶠ[atTop] fun _ ↦ K x := by
  by_cases hx : x = 0
  · exact Eventually.of_forall fun _ ↦ by simp [hx, trunc, packet, h0]
  have hp := norm_pos_iff.mpr hx
  have ht : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [ht.eventually (eventually_ge_atTop ‖x‖),
    ht.eventually (eventually_ge_atTop ‖x‖⁻¹)] with n hn hn'
  have he : ‖x‖ ≤ scale n := by simpa [scale] using hn
  have hz : cutoff ((scale (-(n : ℤ) - 1))⁻¹ • x) = 0 := by
    apply cutoff_zero
    rw [scale_prev, scale, zpow_neg, zpow_natCast, inv_inv, norm_smul,
      Real.norm_of_nonneg (by positivity), mul_assoc]
    have h : 1 ≤ (2 : ℝ) ^ n * ‖x‖ := by
      exact (inv_le_iff_one_le_mul₀ hp).mp hn'
    linarith
  rw [trunc, packet, cutoff_scaled_one (scale_pos _) he, hz, sub_zero, one_smul]

theorem trunc_integrable (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x) (N : ℕ) :
    Integrable (trunc K N) :=
  (packet_smooth hc (scale_pos _) (scale_pos _)).continuous.integrable_of_hasCompactSupport
    (packet_compact K (scale_pos _) (scale_pos _))

theorem piece_integrable (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x) (n : ℤ) :
    Integrable (piece K n) :=
  (packet_smooth hc (scale_pos _) (scale_pos _)).continuous.integrable_of_hasCompactSupport
    (packet_compact K (scale_pos _) (scale_pos _))

end Curvature.Extension.Radial.Dyadic
