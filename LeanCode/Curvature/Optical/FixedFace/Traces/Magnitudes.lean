import Curvature.Optical.FixedFace.Traces.First
import Curvature.Optical.FixedFace.Traces.Sizes

/-!
# Magnitudes on a normalized face

First part of Theorem `st:a19-ordinary-incoming:estimates`. The sum of the lengths of the seven
fields `χ, ζ, k_P, κ, κ̄, d, ν` dominates the lengths of `d_P b`, `Lb`, `k`, `a`, `χ+k_P` and
`∇_V V`, the rate of the null lapse and, after squaring, the source `F_b` of the corrected
transport. All bounds hold on the closed cylinder.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.FixedFace.Traces.Face

open Sharp (X)
open Sharp.Frame (SlabField Smooth)
open RaySup (Base strip dt)
open ClosedData (times includeInterior)
open NormalFoliation (Data)
open scoped Curvature.NormalFoliation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {K S : ℝ}
    {a : Data (E := E) (times 0 S) M} (H : Face K S a) {z : ℝ × X}

/-- The list `𝓛 = (χ, ζ, k_P, κ, κ̄, d, ν)` with the ranks of its fields. -/
def ordinary : Fin 7 → Σ r, SlabField 0 r
  | 0 => ⟨2,bilinear (H.read₂ H.optical.chi)⟩
  | 1 => ⟨1,covector (H.read₁ H.optical.zeta)⟩
  | 2 => ⟨2,bilinear (H.read₂ H.optical.kP)⟩
  | 3 => ⟨1,covector (H.read₁ H.optical.kappa)⟩
  | 4 => ⟨1,covector (H.read₁ H.optical.kappaBar)⟩
  | 5 => ⟨0,scalar (H.read H.optical.d)⟩
  | 6 => ⟨0,scalar (H.read H.optical.nu)⟩

/-- The magnitudes of `(Bb, d_P b, Lb, k, a, χ+k_P, ∇_V V)`, with full slice lengths for `k`, `a`
and `∇_V V`. -/
def further : Fin 7 → Base → ℝ
  | 0 => H.read (act H.optical.B H.optical.b)
  | 1 => H.plane.length (covector (H.read₁ (H.optical.screen.dP H.optical.b)))
  | 2 => H.read (act H.optical.L H.optical.b)
  | 3 => H.kSize
  | 4 => H.aSize
  | 5 => H.plane.length (bilinear fun z => H.read₂ H.optical.chi z + H.read₂ H.optical.kP z)
  | 6 => H.vSize

/-- The sum of the lengths of the seven fields. -/
def total (z : Base) : ℝ := ∑ i, H.plane.length (H.ordinary i).2 z

theorem ordinary_smooth : ∀ i, Smooth S (H.ordinary i).2
  | 0 => bilinear_smooth H.chi_smooth
  | 1 => covector_smooth H.zeta_smooth
  | 2 => bilinear_smooth H.kP_smooth
  | 3 => covector_smooth H.kappa_smooth
  | 4 => covector_smooth H.kappaBar_smooth
  | 5 => scalar_smooth H.d_smooth
  | 6 => scalar_smooth H.nu_smooth

theorem ordinary_cont (i : Fin 7) :
    ContinuousOn (H.plane.length (H.ordinary i).2) (strip S) :=
  (control H.plane (H.ordinary_smooth i)).continuous

theorem total_cont : ContinuousOn H.total (strip S) :=
  continuousOn_finsetSum _ fun i _ => H.ordinary_cont i

theorem total_nonneg (z : Base) : 0 ≤ H.total z :=
  Finset.sum_nonneg fun _ _ => H.length_nonneg _ _

theorem le_total (i : Fin 7) (z : Base) : H.plane.length (H.ordinary i).2 z ≤ H.total z :=
  Finset.single_le_sum (f := fun i => H.plane.length (H.ordinary i).2 z)
    (fun _ _ => H.length_nonneg _ _) (Finset.mem_univ i)

theorem total_eq (hz : z ∈ strip S) : H.total z =
    H.plane.length (bilinear (H.read₂ H.optical.chi)) z +
      H.plane.length (covector (H.read₁ H.optical.zeta)) z +
      H.plane.length (bilinear (H.read₂ H.optical.kP)) z +
      H.plane.length (covector (H.read₁ H.optical.kappa)) z +
      H.plane.length (covector (H.read₁ H.optical.kappaBar)) z +
      |H.read H.optical.d z| + |H.read H.optical.nu z| := by
  rw [← H.length_zero (H.read H.optical.d) hz,← H.length_zero (H.read H.optical.nu) hz]
  exact Fin.sum_univ_seven _

private theorem parts (z : Base) : 0 ≤ H.plane.length (bilinear (H.read₂ H.optical.chi)) z ∧
    0 ≤ H.plane.length (covector (H.read₁ H.optical.zeta)) z ∧
    0 ≤ H.plane.length (bilinear (H.read₂ H.optical.kP)) z ∧
    0 ≤ H.plane.length (covector (H.read₁ H.optical.kappa)) z ∧
    0 ≤ H.plane.length (covector (H.read₁ H.optical.kappaBar)) z ∧
    0 ≤ |H.read H.optical.d z| ∧ 0 ≤ |H.read H.optical.nu z| :=
  ⟨H.length_nonneg _ _,H.length_nonneg _ _,H.length_nonneg _ _,H.length_nonneg _ _,
    H.length_nonneg _ _,abs_nonneg _,abs_nonneg _⟩

theorem d_le (hz : z ∈ strip S) : |H.read H.optical.d z| ≤ H.total z := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := H.parts z
  rw [H.total_eq hz]
  linarith

theorem nu_le (hz : z ∈ strip S) : |H.read H.optical.nu z| ≤ H.total z := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := H.parts z
  rw [H.total_eq hz]
  linarith

private theorem b_mul (hz : z ∈ strip S) {x : ℝ} (hx : |x| ≤ H.total z) :
    |H.read H.optical.b z * x| ≤ K * H.total z := by
  have hb := H.b_range hz
  rw [abs_mul,abs_of_pos hb.1]
  exact mul_le_mul hb.2 hx (abs_nonneg _) (zero_le_one.trans H.bound)

theorem bnu_le (hz : z ∈ strip S) :
    |H.read H.optical.b z * H.read H.optical.nu z| ≤ K * H.total z := H.b_mul hz (H.nu_le hz)

theorem Lb_le (hz : z ∈ strip S) :
    |H.read (act H.optical.L H.optical.b) z| ≤ K * H.total z := by
  have h := H.Lb_read hz
  simp only [neg_mul] at h
  rw [h,abs_neg]
  exact H.b_mul hz (H.d_le hz)

theorem rate_le (hz : z ∈ strip S) : |dt S (H.read H.optical.b) z| ≤ K * H.total z := by
  have hn : H.n z ∈ Icc (1/2:ℝ) 1 := H.lapse z hz
  rw [dt_eq H.time.1 H.b_smooth hz,H.b_time hz,abs_neg,mul_assoc,abs_mul,
    abs_of_nonneg (by linarith [hn.1])]
  exact (mul_le_of_le_one_left (abs_nonneg _) hn.2).trans (H.b_mul hz (H.d_le hz))

private theorem difference (A B : ℝ × X → X →L[ℝ] ℝ) (hz : z ∈ strip S) :
    H.plane.length (covector fun z => A z - B z) z ≤
      H.plane.length (covector A) z + H.plane.length (covector B) z := by
  have h := H.length_comb (c := 1) (d := -1) hz (covector_comb (C := fun z => A z - B z)
    (A := A) (B := B) (z := z) (ContinuousLinearMap.ext fun v => by
      change A z v - B z v = 1 * A z v + -1 * B z v
      ring))
  rwa [abs_neg,abs_one,one_mul,one_mul] at h

theorem dPb_le (hz : z ∈ strip S) :
    H.plane.length (covector (H.read₁ (H.optical.screen.dP H.optical.b))) z ≤
      K * H.total z := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := H.parts z
  have hb := H.b_range hz
  have h := H.length_comb (c := H.read H.optical.b z) (d := -H.read H.optical.b z) hz
    (covector_comb (C := H.read₁ (H.optical.screen.dP H.optical.b)) (A := H.read₁ H.optical.zeta)
      (B := H.read₁ H.optical.kappa) (z := z) ((H.dPb_eq hz).trans
        (ContinuousLinearMap.ext fun v => by
          change _ * (H.read₁ H.optical.zeta z v - H.read₁ H.optical.kappa z v) =
            _ * H.read₁ H.optical.zeta z v + -_ * H.read₁ H.optical.kappa z v
          ring)))
  rw [abs_neg,abs_of_pos hb.1,← mul_add] at h
  refine h.trans (mul_le_mul hb.2 ?_ (add_nonneg h₂ h₄) (zero_le_one.trans H.bound))
  rw [H.total_eq hz]
  linarith

theorem sum_le (hz : z ∈ strip S) : H.plane.length
    (bilinear fun z => H.read₂ H.optical.chi z + H.read₂ H.optical.kP z) z ≤ H.total z := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := H.parts z
  have h := H.length_comb (c := 1) (d := 1) hz (bilinear_comb
    (C := fun z => H.read₂ H.optical.chi z + H.read₂ H.optical.kP z)
    (A := H.read₂ H.optical.chi) (B := H.read₂ H.optical.kP) (z := z)
    (by simp only [one_smul]))
  rw [abs_one,one_mul,one_mul] at h
  rw [H.total_eq hz]
  linarith

theorem v_le (hz : z ∈ strip S) : H.vSize z ≤ H.total z := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := H.parts z
  refine (H.vSize_eq hz).trans_le ((H.difference _ _ hz).trans ?_)
  rw [H.total_eq hz]
  linarith

private theorem halves (hz : z ∈ strip S) :
    |H.read H.optical.delta z| ≤ (|H.read H.optical.d z| + |H.read H.optical.nu z|)/2 ∧
      |H.read H.optical.q z| ≤ (|H.read H.optical.d z| + |H.read H.optical.nu z|)/2 := by
  have hd : H.read H.optical.d z = H.read H.optical.delta z - H.read H.optical.q z := H.d_read hz
  have hn : H.read H.optical.nu z = H.read H.optical.delta z + H.read H.optical.q z :=
    H.nu_read hz
  have e₁ : H.read H.optical.delta z = (H.read H.optical.d z + H.read H.optical.nu z)/2 := by
    linarith
  have e₂ : H.read H.optical.q z = (H.read H.optical.nu z - H.read H.optical.d z)/2 := by
    linarith
  have a₁ := abs_add_le (H.read H.optical.d z) (H.read H.optical.nu z)
  have a₂ := abs_sub (H.read H.optical.nu z) (H.read H.optical.d z)
  constructor
  · rw [e₁,abs_div,abs_two]
    linarith
  · rw [e₂,abs_div,abs_two]
    linarith

theorem k_le (hz : z ∈ strip S) : H.kSize z ≤ 2 * H.total z := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := H.parts z
  have hd := (H.halves hz).1
  have h₀ := H.total_nonneg z
  refine (H.kSize_eq hz).trans_le (Real.sqrt_le_iff.mpr ⟨mul_nonneg zero_le_two h₀,?_⟩)
  have hs : H.plane.length (bilinear (H.read₂ H.optical.kP)) z +
      2 * H.plane.length (covector (H.read₁ H.optical.kappa)) z + |H.read H.optical.delta z| ≤
        2 * H.total z := by
    rw [H.total_eq hz]
    linarith
  refine le_trans ?_ (pow_le_pow_left₀
    (add_nonneg (add_nonneg h₃ (mul_nonneg zero_le_two h₄)) (abs_nonneg _)) hs 2)
  have h₈ := abs_nonneg (H.read H.optical.delta z)
  rw [← sq_abs (H.read H.optical.delta z)]
  have e₁ := mul_nonneg h₃ h₄
  have e₂ := mul_nonneg h₃ h₈
  have e₃ := mul_nonneg h₄ h₈
  have e₄ := mul_nonneg h₄ h₄
  generalize H.plane.length (bilinear (H.read₂ H.optical.kP)) z = u at *
  generalize H.plane.length (covector (H.read₁ H.optical.kappa)) z = v at *
  generalize |H.read H.optical.delta z| = w at *
  nlinarith

theorem a_le (hz : z ∈ strip S) : H.aSize z ≤ H.total z := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := H.parts z
  have hq := (H.halves hz).2
  have hl := H.difference (H.read₁ H.optical.kappa) (H.read₁ H.optical.kappaBar) hz
  have h₀ := H.total_nonneg z
  have h₉ := H.length_nonneg (covector fun z => H.read₁ H.optical.kappa z -
    H.read₁ H.optical.kappaBar z) z
  refine (H.aSize_eq hz).trans_le (Real.sqrt_le_iff.mpr ⟨h₀,?_⟩)
  have hs : H.plane.length (covector fun z => H.read₁ H.optical.kappa z -
      H.read₁ H.optical.kappaBar z) z + |H.read H.optical.q z| ≤ H.total z := by
    rw [H.total_eq hz]
    linarith
  refine le_trans ?_ (pow_le_pow_left₀ (add_nonneg h₉ (abs_nonneg _)) hs 2)
  have h₈ := abs_nonneg (H.read H.optical.q z)
  rw [← sq_abs (H.read H.optical.q z)]
  nlinarith [mul_nonneg h₉ h₈]

/-- Every magnitude except that of `Bb` is bounded by the total length. -/
theorem further_le : ∀ i : Fin 7, i ≠ 0 → ∀ z ∈ strip S,
    |H.further i z| ≤ 2*K*|H.total z| := by
  have hK := H.bound
  have hs (z : ℝ × X) (x : ℝ) (hx : |x| ≤ K * H.total z ∨ |x| ≤ 2 * H.total z) :
      |x| ≤ 2*K*|H.total z| := by
    have h₀ := H.total_nonneg z
    rw [abs_of_nonneg h₀]
    have h₁ := mul_nonneg (sub_nonneg.mpr hK) h₀
    rcases hx with hx | hx <;> nlinarith
  have hone (z : ℝ × X) (x : ℝ) (h₀ : 0 ≤ x) (hx : x ≤ H.total z) : |x| ≤ 2 * H.total z := by
    rw [abs_of_nonneg h₀]
    linarith [H.total_nonneg z]
  intro i hi z hz
  match i with
  | 0 => exact absurd rfl hi
  | 1 => exact hs z _ (.inl ((abs_of_nonneg (H.length_nonneg _ _)).trans_le (H.dPb_le hz)))
  | 2 => exact hs z _ (.inl (H.Lb_le hz))
  | 3 =>
    refine hs z _ (.inr ((abs_of_nonneg ?_).trans_le (H.k_le hz)))
    exact (Real.sqrt_nonneg _).trans_eq (H.kSize_eq hz).symm
  | 4 =>
    exact hs z _ (.inr (hone z _ ((Real.sqrt_nonneg _).trans_eq (H.aSize_eq hz).symm)
      (H.a_le hz)))
  | 5 => exact hs z _ (.inr (hone z _ (H.length_nonneg _ _) (H.sum_le hz)))
  | 6 =>
    exact hs z _ (.inr (hone z _ ((H.length_nonneg _ _).trans_eq (H.vSize_eq hz).symm)
      (H.v_le hz)))

/-- The source of the corrected transport is quadratic in the total length. -/
theorem Fb_le (hz : z ∈ strip S) : |H.Fb z| ≤ 2*K*H.total z^2 := by
  obtain ⟨b,hb⟩ := H.ortho hz
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := H.parts z
  have hζ := H.length_one (H.read₁ H.optical.zeta) hz hb
  have hκ := H.length_one (H.read₁ H.optical.kappaBar) hz hb
  have ht := H.total_eq hz
  set x := H.plane.length (covector (H.read₁ H.optical.zeta)) z
  set y := H.plane.length (covector (H.read₁ H.optical.kappaBar)) z
  have hc : |∑ i, H.read₁ H.optical.zeta z (b i) * H.read₁ H.optical.kappaBar z (b i)| ≤ x*y := by
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg h₂ h₅)
    rw [mul_pow,hζ,hκ]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hd : H.dual z (H.read₁ H.optical.zeta z)
      (H.read₁ H.optical.zeta z + (2:ℝ) • H.read₁ H.optical.kappaBar z) =
        x^2 + 2*∑ i, H.read₁ H.optical.zeta z (b i) * H.read₁ H.optical.kappaBar z (b i) := by
    rw [H.dual_sum hz hb,hζ,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
    ring
  have hxy : x + y ≤ H.total z := by linarith
  have hD : |H.dual z (H.read₁ H.optical.zeta z)
      (H.read₁ H.optical.zeta z + (2:ℝ) • H.read₁ H.optical.kappaBar z)| ≤ H.total z^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (add_nonneg h₂ h₅) hxy 2)
    rw [hd]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg x),abs_mul,abs_two]
    nlinarith [sq_nonneg y]
  have hn : H.n z ∈ Icc (1/2:ℝ) 1 := H.lapse z hz
  have hβ := H.b_range hz
  have hnb : |-2 * H.n z * H.read H.optical.b z| ≤ 2*K := by
    have h := mul_le_mul hn.2 hβ.2 hβ.1.le zero_le_one
    have h' := mul_nonneg (by linarith [hn.1] : 0 ≤ H.n z) hβ.1.le
    rw [abs_le]
    constructor <;> linarith
  rw [Fb,abs_mul]
  exact mul_le_mul hnb hD (abs_nonneg _) (by linarith [H.bound])

end Curvature.Optical.FixedFace.Traces.Face
