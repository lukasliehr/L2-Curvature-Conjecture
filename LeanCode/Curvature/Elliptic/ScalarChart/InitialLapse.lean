import Curvature.Calculus.LapseEnergy
import Curvature.Coulomb.Exhaustion
import Curvature.Elliptic.ReferenceChart
import Curvature.Elliptic.ReferenceChart.Interpolation
import Curvature.Elliptic.Space
import Curvature.Elliptic.ScalarChart.Inverse
import Curvature.Elliptic.ScalarChart.LeafHessian
import Curvature.Elliptic.ScalarChart.TensorSquare
import Curvature.Geometry.GlobalChart.Leaf

/-!
# The lapse and the acceleration on a small initial slice

Part 7, Lemma `st:fd038-2:lapse-initial`. The potential `|k|_g²` is quadratic in `k`, so
the energy of the lapse on the leaf is bounded by `s²`. The second derivative estimate for
a chart metric near the identity controls `D²n` and `Dn` in `L⁶`, and the supremum bound for
the elliptic space gives `n ≥ 1/2`. The leaf Hessian differs by the Christoffel array.
-/

open Filter MeasureTheory Set Matrix Manifold IsManifold
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace Manifold
noncomputable section

namespace Curvature.Elliptic.ScalarChart.InitialLapse

open Harmonic (volumeMeasure)
open Initial.Local (ambient)
open Inverse (Small estimate hess C₀ C₀_pos triple_iff)
open ReferenceChart (Orthonormal classicalD leafMeasure)
open Sobolev (classicalGradient)

local notation "I" => 𝓘(ℝ,Point)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

variable {g k : Field Mat} {n : Field ℝ} {s : ℝ}

/-- Interpolation in extended norms between the exponents `2` and `6`. -/
theorem between {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Field E} {p : ℝ≥0∞}
    (hp : p ∈ Icc (2:ℝ≥0∞) 6) (hm : AEStronglyMeasurable f volume) {A : ℝ}
    (h₂ : eLpNorm f 2 volume ≤ ENNReal.ofReal A) (h₆ : eLpNorm f 6 volume ≤ ENNReal.ofReal A) :
    eLpNorm f p volume ≤ ENNReal.ofReal A := by
  have m₂ : MemLp f 2 volume := ⟨hm, h₂.trans_lt ENNReal.ofReal_lt_top⟩
  have m₆ : MemLp f 6 volume := ⟨hm, h₆.trans_lt ENNReal.ofReal_lt_top⟩
  obtain ⟨h,hb⟩ := ReferenceChart.interpolate hp m₂ m₆
  rw [Lp.norm_toLp, Lp.norm_toLp, Lp.norm_toLp,
    ← ENNReal.toReal_max m₂.2.ne m₆.2.ne] at hb
  exact ((ENNReal.toReal_le_toReal h.2.ne (max_lt m₂.2 m₆.2).ne).mp hb).trans (max_le h₂ h₆)

/-- The square of an array in the norm with half the exponent. -/
theorem square_norm {E : Type*} [NormedAddCommGroup E] {f : Field E} {p r : ℝ≥0∞}
    [ENNReal.HolderTriple p p r] (hm : AEStronglyMeasurable f volume) :
    eLpNorm (fun x => ‖f x‖ ^ 2) r volume ≤ eLpNorm f p volume ^ 2 := by
  have h := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := p) (r := r) hm.norm hm.norm
  simp only [eLpNorm_norm] at h
  rw [sq]
  refine le_trans (le_of_eq (congrArg (fun F => eLpNorm F r volume) (funext fun x => ?_))) h
  exact sq _

/-- The hypotheses on the metric, the tensor and the lapse. -/
structure Data (hg : Metric g) (k : Field Mat) (n : Field ℝ) (s : ℝ) : Prop where
  small : Small g
  second : ContDiff ℝ ∞ k
  lapse : ContDiff ℝ ∞ n
  equation : ∀ x, Harmonic.laplacian hg.riemannian n x = n x * tensorSquare hg k x
  limit : Tendsto n (cocompact Point) (𝓝 1)
  size : eLpNorm (classicalGradient g) 3 volume + eLpNorm k 2 volume + eLpNorm k 6 volume ≤
    ENNReal.ofReal s

/-- The Sobolev constant of the leaf. -/
def S₁ : ℝ := 4 / √3 * (2:ℝ) ^ (3/2:ℝ)

theorem S₁_pos : 0 < S₁ := by unfold S₁; positivity

/-- The common constant for the first and second derivatives. -/
def M : ℝ := 48 * S₁ + 4 * C₀

theorem M_pos : 0 < M := by have := S₁_pos; have := C₀_pos; unfold M; positivity

theorem leaf_norm {E : Type*} [NormedAddCommGroup E] (hg : Metric g) (F : Field E) {p : ℝ≥0∞}
    (hp : 1 ≤ p) : eLpNorm F p (volumeMeasure hg.riemannian) ≤
      ENNReal.ofReal 3 * eLpNorm F p volume := by
  rw [hg.volume_eq]
  refine ((hg.array_norms F p).1.1).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  have h := factor_le 0 hp
  rw [zero_add, zero_add] at h
  refine h.trans (le_of_sq_le_sq ?_ (by norm_num))
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

namespace Data

variable {hg : Metric g} (D : Data hg k n s)
include D

local notation "V" => tensorSquare hg k
local notation "ν" => volumeMeasure hg.riemannian
local notation "dn" => hg.riemannian.differentialNorm n

theorem second_norm {p : ℝ≥0∞} (hp : p ∈ Icc (2:ℝ≥0∞) 6) :
    eLpNorm k p volume ≤ ENNReal.ofReal s :=
  between hp D.second.continuous.aestronglyMeasurable
    ((le_add_self.trans le_self_add).trans D.size) (le_add_self.trans D.size)

theorem potential_norm {p r : ℝ≥0∞} [ENNReal.HolderTriple p p r] (hp : p ∈ Icc (2:ℝ≥0∞) 6)
    (hs : 0 ≤ s) : eLpNorm V r volume ≤ ENNReal.ofReal (4 * s ^ 2) := by
  have h : eLpNorm V r volume ≤ ENNReal.ofReal 4 * eLpNorm (fun x => ‖k x‖ ^ 2) r volume :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => by
      rw [Real.norm_of_nonneg (tensorSquare_nonneg hg k x), Real.norm_of_nonneg (by positivity)]
      exact (tensorSquare_bounds hg k x).2) r
  refine h.trans ?_
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow hs]
  exact mul_le_mul_right ((square_norm (p := p) D.second.continuous.aestronglyMeasurable).trans
    (pow_le_pow_left₀ zero_le (D.second_norm hp) 2)) _

theorem potential_continuous : Continuous V := tensorSquare_continuous hg D.second.continuous

theorem energy (hs : 0 ≤ s) :
    Green.LapseEnergy.Bounds (Coulomb.sobolev hg.riemannian one_le_two hg.comparable) n V := by
  haveI : ENNReal.HolderTriple 2 2 1 := inferInstance
  refine Green.classical_lapse_energy _ (contMDiff_iff_contDiff.mpr D.lapse)
    (tensorSquare_nonneg hg k) ?_ (fun x => (D.equation x).trans (mul_comm _ _)) D.limit
  rw [← memLp_one_iff_integrable]
  refine ⟨D.potential_continuous.aestronglyMeasurable, (leaf_norm hg V le_rfl).trans_lt ?_⟩
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((D.potential_norm (p := 2) ⟨le_rfl, by norm_num⟩ hs).trans_lt ENNReal.ofReal_lt_top)

theorem source_le (hs : 0 ≤ s) (x : Point) : ‖n x * V x‖ ≤ 1 * ‖V x‖ := by
  have h := (D.energy hs).range x
  rw [norm_mul, Real.norm_of_nonneg h.1]
  exact mul_le_mul_of_nonneg_right h.2 (norm_nonneg _)

theorem source_norm {p r : ℝ≥0∞} [ENNReal.HolderTriple p p r] (hp : p ∈ Icc (2:ℝ≥0∞) 6)
    (hs : 0 ≤ s) : eLpNorm (fun x => n x * V x) r volume ≤ ENNReal.ofReal (4 * s ^ 2) := by
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := volume) (.of_forall (D.source_le hs)) r
  rw [ENNReal.ofReal_one, one_mul] at h
  exact h.trans (D.potential_norm hp hs)

/-- The energy of the lapse is quadratic in the size of the data. -/
theorem differential_two (hs : 0 ≤ s) :
    (eLpNorm dn 2 ν).toReal ≤ 12 * S₁ * s ^ 2 := by
  have E := D.energy hs
  have hS := S₁_pos
  have hi₁ : ((12/5 : ℝ≥0∞))⁻¹ ≠ ⊤ := by simp
  have hi₂ : ((6/5 : ℝ≥0∞))⁻¹ ≠ ⊤ := by simp
  haveI h₁ : ENNReal.HolderTriple (12/5) (12/5) (6/5) := (triple_iff hi₁ hi₁ hi₂).mpr (by norm_num)
  haveI h₂ : ENNReal.HolderTriple (6/5) 6 1 :=
    (triple_iff hi₂ (by simp) (by simp)).mpr (by norm_num)
  set a := (eLpNorm dn 2 ν).toReal with ha
  have h₀ : 0 ≤ a := ENNReal.toReal_nonneg
  have hw : (eLpNorm (Green.LapseEnergy.w n) 6 ν).toReal ≤ S₁ * a := E.sobolev
  have hf : eLpNorm (fun x => n x * V x) (6/5) ν ≤ ENNReal.ofReal (12 * s ^ 2) := by
    refine (leaf_norm hg _ ?_).trans ?_
    · rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
      norm_num
    · refine (mul_le_mul_right (D.source_norm (p := 12/5) ⟨?_, ?_⟩ hs) _).trans_eq ?_
      · rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
        norm_num
      · rw [ENNReal.div_le_iff (by simp) (by simp)]
        norm_num
      · rw [← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
  have hm : AEStronglyMeasurable (fun x => n x * V x) ν :=
    (D.lapse.continuous.mul D.potential_continuous).aestronglyMeasurable
  have hh := eLpNorm_smul_le_mul_eLpNorm (p := 6/5) (q := 6) (r := 1) E.value.1 hm
  have hb : eLpNorm (fun x => (n x * V x) • Green.LapseEnergy.w n x) 1 ν ≤
      ENNReal.ofReal (12 * s ^ 2) * ENNReal.ofReal (S₁ * a) := by
    refine hh.trans (mul_le_mul' hf ?_)
    rw [← ENNReal.ofReal_toReal E.value.2.ne]
    exact ENNReal.ofReal_le_ofReal hw
  rw [← ENNReal.ofReal_mul (by positivity)] at hb
  have hi : a ^ 2 ≤ 12 * s ^ 2 * (S₁ * a) := by
    rw [ha, E.energy, ← ha]
    have he : (fun x => V x * n x * Green.LapseEnergy.w n x) =
        fun x => (n x * V x) • Green.LapseEnergy.w n x := by
      funext x
      rw [smul_eq_mul, mul_comm (V x)]
    rw [he]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_lintegral_norm _).trans ?_
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    refine le_trans (le_of_eq ?_) hb
    rw [eLpNorm_one_eq_lintegral_enorm]
    exact lintegral_congr fun x => ofReal_norm _
  rcases h₀.eq_or_lt with h | h
  · rw [← h]
    positivity
  · refine le_of_mul_le_mul_right ?_ h
    calc
      a * a = a ^ 2 := (sq a).symm
      _ ≤ _ := hi
      _ = _ := by ring

theorem gradient_two (hs : 0 ≤ s) :
    eLpNorm (classicalGradient n) 2 volume ≤ ENNReal.ofReal (M * s ^ 2) := by
  have E := D.energy hs
  have hS := S₁_pos
  have hC := C₀_pos
  have h := CoordinateDensity.gradient_eLpNorm_le hg.riemannian Coulomb.chart
    (EuclideanSpace.basisFun (Fin 3) ℝ) one_le_two (Coulomb.comparable_chart hg.comparable)
    ((contMDiff_iff_contDiff.mpr D.lapse : ContMDiff I ℝ₀ ∞ n).mdifferentiable (by simp)) 2
  rw [show CoordinateDensity.differentialLength (ambient g) n = dn from
    funext (GlobalChart.differentialLength_eq hg.riemannian n)] at h
  refine h.trans ?_
  have ht : (2:ℝ) ^ (1/2 + ((3:ℕ):ℝ)/(2 * (2:ℝ≥0∞).toReal)) ≤ 4 := by
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two (y := 1/2 + ((3:ℕ):ℝ)/(2*(2:ℝ≥0∞).toReal))
      (z := 2) ?_).trans ?_ <;> norm_num
  have hd : eLpNorm dn 2 ν ≤ ENNReal.ofReal (12 * S₁ * s ^ 2) :=
    (ENNReal.le_ofReal_iff_toReal_le E.derivative.2.ne (by positivity)).mpr (D.differential_two hs)
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal ht) hd).trans ?_
  rw [← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 0 ≤ C₀ * s ^ 2 := by positivity
  unfold M
  nlinarith

omit D in
theorem gradient_sub (n : Field ℝ) :
    classicalGradient (fun x => n x - 1) = classicalGradient n := by
  funext x
  ext i
  exact congrArg (fun L : Point →L[ℝ] ℝ => L _) (fderiv_sub_const (f := n) (1:ℝ))

theorem smooth_sub : ContDiff ℝ ∞ fun x => n x - 1 := D.lapse.sub contDiff_const

theorem value_six (hs : 0 ≤ s) : MemLp (fun x => n x - 1) 6 volume := by
  have h := (D.energy hs).value
  rw [hg.volume_eq] at h
  refine ((hg.array_norms _ 6).2.mp h).neg.congr_norm
    D.smooth_sub.continuous.aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Pi.neg_apply, Green.LapseEnergy.w, neg_sub]

theorem gradient_memLp (hs : 0 ≤ s) : MemLp (classicalGradient n) 2 volume :=
  ⟨(Inverse.gradient_smooth D.lapse).continuous.aestronglyMeasurable,
    (D.gradient_two hs).trans_lt ENNReal.ofReal_lt_top⟩

/-- The equation for `n - 1` in divergence form. -/
theorem weak : Weak g (fun x => n x - 1) (fun x => n x * V x) := by
  have h := hg.classical_weak D.smooth_sub
  have he : classical g (fun x => n x - 1) = fun x => n x * V x := by
    funext x
    rw [classical, gradient_sub, ← D.equation x, (laplace_tests hg D.lapse).2.1 x]
    rfl
  rwa [he] at h

/-- The second derivatives and the gradient in `L⁶`. -/
theorem second_order (hs : 0 ≤ s) :
    eLpNorm (hess n) 2 volume ≤ ENNReal.ofReal (M * s ^ 2) ∧
    eLpNorm (classicalGradient n) 6 volume ≤ ENNReal.ofReal (M * s ^ 2) := by
  have hC := C₀_pos
  have hS := S₁_pos
  haveI : ENNReal.HolderTriple 4 4 2 := (triple_iff (by simp) (by simp) (by simp)).mpr (by norm_num)
  have hf := D.source_norm (p := 4) (r := 2) ⟨by norm_num, by norm_num⟩ hs
  have h := estimate hg D.small D.smooth_sub (D.value_six hs)
    (by rw [gradient_sub]; exact D.gradient_memLp hs) (.inr ⟨rfl,rfl⟩)
    ⟨(D.lapse.continuous.mul D.potential_continuous).aestronglyMeasurable,
      hf.trans_lt ENNReal.ofReal_lt_top⟩ D.weak
  have hh : hess (fun x => n x - 1) = hess n := by rw [hess, gradient_sub]
  rw [gradient_sub, hh] at h
  have hb := h.trans (mul_le_mul_right hf _)
  rw [← ENNReal.ofReal_mul hC.le] at hb
  have hm : ENNReal.ofReal (C₀ * (4 * s ^ 2)) ≤ ENNReal.ofReal (M * s ^ 2) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ S₁ * s ^ 2 := by positivity
    unfold M
    nlinarith
  exact ⟨(le_self_add.trans hb).trans hm, (le_add_self.trans hb).trans hm⟩

theorem gradient_norm {p : ℝ≥0∞} (hp : p ∈ Icc (2:ℝ≥0∞) 6) (hs : 0 ≤ s) :
    eLpNorm (classicalGradient n) p volume ≤ ENNReal.ofReal (M * s ^ 2) :=
  between hp (Inverse.gradient_smooth D.lapse).continuous.aestronglyMeasurable
    (D.gradient_two hs) (D.second_order hs).2

/-- The supremum of `n - 1` from the elliptic space `X`. -/
theorem supremum (hs : 0 ≤ s) (x : Point) : ‖n x - 1‖ ≤ C_X * (M * s ^ 2) := by
  have hM := M_pos
  have hA : 0 ≤ M * s ^ 2 := by positivity
  have hG : MemLp (classicalGradient fun x => n x - 1) 2 volume := by
    rw [gradient_sub]; exact D.gradient_memLp hs
  have hH : MemLp (classicalGradient (classicalGradient fun x => n x - 1)) 2 volume := by
    rw [gradient_sub]
    exact ⟨(Inverse.hess_smooth D.lapse).continuous.aestronglyMeasurable,
      (D.second_order hs).1.trans_lt ENNReal.ofReal_lt_top⟩
  obtain ⟨u,hu,hg',hh⟩ := X.exists_of_weak ℝ (D.value_six hs) hG hH
    (smooth_gradient D.smooth_sub) (smooth_hessian D.smooth_sub)
  have hr := u.representative_unique D.smooth_sub.continuous hu.symm
  have h₁ : ‖u.gradient‖ ≤ M * s ^ 2 := by
    rw [Lp.norm_def, eLpNorm_congr_ae hg', gradient_sub]
    exact ENNReal.toReal_le_of_le_ofReal hA (D.gradient_two hs)
  have h₂ : ‖u.hessian‖ ≤ M * s ^ 2 := by
    rw [Lp.norm_def, eLpNorm_congr_ae hh, gradient_sub]
    exact ENNReal.toReal_le_of_le_ofReal hA (D.second_order hs).1
  calc
    ‖n x - 1‖ = ‖u.representative x‖ := congrArg norm (congrFun hr x)
    _ ≤ ‖X.representativeL ℝ ℝ u‖ := by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact (X.representativeL ℝ ℝ u).toBCF.norm_coe_le_norm x
    _ ≤ C_X * √(M * s ^ 2) * √(M * s ^ 2) := u.product_bound.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h₁) C_X_pos.le) (Real.sqrt_le_sqrt h₂)
      (Real.sqrt_nonneg _) (mul_nonneg C_X_pos.le (Real.sqrt_nonneg _)))
    _ = _ := by rw [mul_assoc, Real.mul_self_sqrt hA]

/-- The leaf Hessian, with the Christoffel term in `L³ · L⁶`. -/
theorem leaf_second (hs : 0 ≤ s) (h₁ : s ≤ 1) :
    eLpNorm (leafHessian hg n) 2 volume ≤ ENNReal.ofReal (82 * (M * s ^ 2)) := by
  have hM := M_pos
  have hA : 0 ≤ M * s ^ 2 := by positivity
  haveI : ENNReal.HolderTriple 3 6 2 := (triple_iff (by simp) (by simp) (by simp)).mpr (by norm_num)
  have hG : AEStronglyMeasurable (classicalGradient g) volume :=
    (Sobolev.classicalGradient_continuous (hg.smooth.of_le (by simp))).aestronglyMeasurable
  have hN := (Inverse.gradient_smooth D.lapse).continuous.aestronglyMeasurable (μ := volume)
  have hP : eLpNorm (fun x => ‖classicalGradient g x‖ * ‖classicalGradient n x‖) 2 volume ≤
      ENNReal.ofReal (M * s ^ 2) := by
    have h := eLpNorm_smul_le_mul_eLpNorm (p := 3) (q := 6) (r := 2) hN.norm hG.norm
    simp only [eLpNorm_norm] at h
    refine (h.trans (mul_le_mul' ((le_self_add.trans le_self_add).trans D.size)
      (D.second_order hs).2)).trans ?_
    rw [← ENNReal.ofReal_mul hs]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hA h₁)
  have hb : eLpNorm (leafHessian hg n) 2 volume ≤
      eLpNorm (fun x => ‖hess n x‖ + 81 * (‖classicalGradient g x‖ * ‖classicalGradient n x‖))
        2 volume := eLpNorm_mono_real fun x => hg.leafHessian_le D.lapse x
  refine hb.trans ((eLpNorm_add_le
    (Inverse.hess_smooth D.lapse).continuous.aestronglyMeasurable.norm ((hG.norm.mul hN.norm).const_mul 81) one_le_two).trans ?_)
  rw [eLpNorm_norm, show (82:ℝ) * (M * s ^ 2) = M * s ^ 2 + 81 * (M * s ^ 2) by ring,
    ENNReal.ofReal_add hA (by positivity)]
  refine add_le_add (D.second_order hs).1 ?_
  have hc := eLpNorm_const_smul_le (c := (81:ℝ)) (p := 2) (μ := volume)
    (f := fun x => ‖classicalGradient g x‖ * ‖classicalGradient n x‖)
  refine (hc.trans (mul_le_mul_right hP _)).trans_eq ?_
  rw [Real.enorm_eq_ofReal (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]

/-- The acceleration `a_i = e_i (log n)` once `n ≥ 1/2`. -/
theorem acceleration (hs : 0 ≤ s) (hn : ∀ x, 1/2 ≤ n x) {e : Field Mat} (he : Orthonormal g e)
    {p : ℝ≥0∞} (hp : p ∈ Icc (2:ℝ≥0∞) 6) :
    eLpNorm (classicalD e fun x => Real.log (n x)) p volume ≤
      ENNReal.ofReal (3 * (M * s ^ 2)) := by
  have hb (x : Point) : ‖classicalD e (fun x => Real.log (n x)) x‖ ≤
      3 * ‖classicalGradient n x‖ := by
    have hx : 0 < n x := (by norm_num : (0:ℝ) < 1/2).trans_le (hn x)
    have hd : classicalGradient (fun x => Real.log (n x)) x = (n x)⁻¹ • classicalGradient n x := by
      ext i
      have h := (D.lapse.differentiable (by simp) x).hasFDerivAt.log hx.ne'
      change fderiv ℝ (fun x => Real.log (n x)) x _ = _
      rw [h.fderiv]
      rfl
    have hr := (hg.read_bounds he (classicalGradient fun x => Real.log (n x)) x).2
    rw [ReferenceChart.read_classical, hd, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hx).le] at hr
    have hi : (n x)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hx (by norm_num)]
      simpa using hn x
    have h2 : √2 * 2 ≤ 3 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    calc
      _ ≤ √2 * ((n x)⁻¹ * ‖classicalGradient n x‖) := hr
      _ ≤ √2 * (2 * ‖classicalGradient n x‖) := by gcongr
      _ = √2 * 2 * ‖classicalGradient n x‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall hb) p).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num)]
  exact mul_le_mul_right (D.gradient_norm hp hs) _

end Data

/-- The final constant. -/
def Cₙ : ℝ := max 1 ((C_X + 89) * M)

/-- The threshold for the size of the data. -/
def δₙ : ℝ := min 1 (2 * C_X * M)⁻¹

theorem δₙ_pos : 0 < δₙ := by
  have := C_X_pos
  have := M_pos
  unfold δₙ
  positivity

/-- **Lemma `st:fd038-2:lapse-initial`.** The constants depend on nothing. -/
theorem initial_lapse : ∃ C δ : ℝ, 1 ≤ C ∧ 0 < δ ∧
    ∀ (g k : Field Mat) (n : Field ℝ) (s : ℝ) (hg : Metric g), Small g →
      ContDiff ℝ ∞ k → ContDiff ℝ ∞ n →
      (∀ x, Harmonic.laplacian hg.riemannian n x = n x * tensorSquare hg k x) →
      Tendsto n (cocompact Point) (𝓝 1) → s ∈ Icc 0 δ →
      eLpNorm (classicalGradient g) 3 volume + eLpNorm k 2 volume + eLpNorm k 6 volume ≤
        ENNReal.ofReal s →
      (∀ x, n x ∈ Icc (1/2:ℝ) 1) ∧ ∀ e : Field Mat, ContDiff ℝ ∞ e → Orthonormal g e →
        (⨆ x, ‖n x - 1‖ₑ) + eLpNorm (classicalGradient n) 2 volume +
          eLpNorm (classicalGradient n) 3 volume + eLpNorm (classicalGradient n) 6 volume +
          eLpNorm (classicalGradient (classicalGradient n)) 2 volume +
          eLpNorm (leafHessian hg n) 2 volume +
          (⨆ p ∈ Icc (2:ℝ≥0∞) 6, eLpNorm (classicalD e fun x => Real.log (n x)) p volume) ≤
        ENNReal.ofReal (C * s ^ 2) := by
  have hX := C_X_pos
  have hM := M_pos
  refine ⟨Cₙ,δₙ,le_max_left _ _,δₙ_pos,fun g k n s hg h₁ h₂ h₃ h₄ h₅ hs h₆ => ?_⟩
  have D : Data hg k n s := ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  have h₀ := hs.1
  have hs₁ : s ≤ 1 := hs.2.trans (min_le_left _ _)
  have hA : 0 ≤ M * s ^ 2 := by positivity
  have hr (x : Point) : n x ∈ Icc (1/2:ℝ) 1 := by
    have hb := D.supremum h₀ x
    have hq : C_X * (M * s ^ 2) ≤ 1/2 := by
      have hq₁ : s ^ 2 ≤ (2 * C_X * M)⁻¹ := by
        have := hs.2.trans (min_le_right _ _)
        nlinarith
      calc
        C_X * (M * s ^ 2) = C_X * M * s ^ 2 := by ring
        _ ≤ C_X * M * (2 * C_X * M)⁻¹ := by gcongr
        _ = 1/2 := by field_simp
    rw [Real.norm_eq_abs] at hb
    exact ⟨by linarith [(abs_le.mp (hb.trans hq)).1], ((D.energy h₀).range x).2⟩
  refine ⟨hr,fun e _ he => ?_⟩
  have b₁ : (⨆ x, ‖n x - 1‖ₑ) ≤ ENNReal.ofReal (C_X * (M * s ^ 2)) := iSup_le fun x => by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (D.supremum h₀ x)
  have b₂ := D.gradient_norm (p := 2) ⟨le_rfl, by norm_num⟩ h₀
  have b₃ := D.gradient_norm (p := 3) ⟨by norm_num, by norm_num⟩ h₀
  have b₄ := D.gradient_norm (p := 6) ⟨by norm_num, le_rfl⟩ h₀
  have b₅ := (D.second_order h₀).1
  have b₆ := D.leaf_second h₀ hs₁
  have b₇ : (⨆ p ∈ Icc (2:ℝ≥0∞) 6, eLpNorm (classicalD e fun x => Real.log (n x)) p volume) ≤
      ENNReal.ofReal (3 * (M * s ^ 2)) :=
    iSup₂_le fun p hp => D.acceleration h₀ (fun x => (hr x).1) he hp
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add b₁ b₂) b₃) b₄)
    b₅) b₆) b₇).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) hA, ← ENNReal.ofReal_add (by positivity) hA,
    ← ENNReal.ofReal_add (by positivity) hA, ← ENNReal.ofReal_add (by positivity) hA,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc
    _ = (C_X + 89) * M * s ^ 2 := by ring
    _ ≤ Cₙ * s ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

end Curvature.Elliptic.ScalarChart.InitialLapse
