import Curvature.Registration.BoostImprovement.Vertical

/-!
# Fourth norms of the two graph derivatives

For Lemma 32.27 (`st:fd034-2:boost-improvement`), use one common
majorant for the spatial and normal derivatives of the boost. These
estimates apply on any ball in the physical slice, with radius at
most the working radius.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real

noncomputable section

namespace Curvature.Registration.BoostImprovement

open Harmonic (X)

variable {r : ℝ} (p : CapParameters)

def size := p.A₄ * (p.κ+p.η)

theorem size_nonneg : 0 ≤ size p := mul_nonneg p.A₄_pos.le (add_nonneg p.kappa_nonneg p.eta_nonneg)

private theorem compare :
    2 * ((p.κ+p.M*p.η)*Threshold.ballFactor p.R + p.G^(3/8:ℝ)*p.κ + p.K₄*p.η)
      ≤ p.G^(3/8:ℝ)*size p := by
  have hm := zero_lt_one.trans_le p.one_le
  have hη := p.eta_nonneg
  have hκ := p.kappa_nonneg
  have hV := Threshold.ballFactor_pos p.R_pos
  have hK := p.K₄_pos
  have hg : 1 ≤ p.G^(3/8:ℝ) := Real.one_le_rpow p.G_ge (by norm_num)
  have hc : p.κ + p.M*p.η ≤ (1+p.M)*(p.κ+p.η) := by
    linarith [mul_nonneg hm.le hκ]
  have hx : p.κ + p.M*p.η ≤ p.G^(3/8:ℝ)*((1+p.M)*(p.κ+p.η)) :=
    hc.trans (le_mul_of_one_le_left (by positivity) hg)
  have hy : p.K₄*p.η ≤ p.G^(3/8:ℝ)*(p.K₄*(p.κ+p.η)) :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hκ) hK.le).trans
      (le_mul_of_one_le_left (by positivity) hg)
  have hz : p.G^(3/8:ℝ)*p.κ ≤ p.G^(3/8:ℝ)*(p.κ+p.η) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hη) (by linarith)
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_right hx hV.le) hz) hy) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold size CapParameters.A₄ Threshold.A₄
  ring

def majorant (k q : X → ℝ) (x : X) :=
  2 * (p.κ + p.M*p.η + k x + q x)

local notation "μ" => volume.restrict (ball (0:X) r)

theorem majorant_bound (hr : r ≤ p.R) {k q : X → ℝ}
    (hk : MemLp k 4 μ) (hk' : lpNorm k 4 μ ≤ p.G^(3/8:ℝ)*p.κ)
    (hq : MemLp q 4 μ) (hq' : lpNorm q 4 μ ≤ p.K₄*p.η) :
    MemLp (majorant p k q) 4 μ ∧ lpNorm (majorant p k q) 4 μ ≤ p.G^(3/8:ℝ)*size p := by
  let c := p.κ+p.M*p.η
  let v : X → ℝ := fun _ => c
  have hc : 0 ≤ c :=
    add_nonneg p.kappa_nonneg (mul_nonneg (zero_le_one.trans p.one_le) p.eta_nonneg)
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (measure_ball_lt_top.ne)
  have hv : MemLp v 4 μ := memLp_const c
  have hx : lpNorm v 4 μ ≤ c * Threshold.ballFactor p.R := by
    rw [lpNorm_const' (by norm_num) (by norm_num),Real.norm_of_nonneg hc,
      show (4:ℝ≥0∞).toReal⁻¹ = 1/4 by norm_num,Measure.real,Measure.restrict_apply_univ]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ENNReal.toReal_nonneg
      (ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (ball_subset_ball hr)))
      (by norm_num : (0:ℝ) ≤ 1/4)) hc
  change MemLp ((2:ℝ) • (v+k+q)) 4 μ ∧ lpNorm ((2:ℝ) • (v+k+q)) 4 μ ≤ _
  refine ⟨((hv.add hk).add hq).const_smul _,?_⟩
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact (mul_le_mul_of_nonneg_left ((lpNorm_add_le (hv.add hk) (by norm_num)).trans
    (add_le_add ((lpNorm_add_le hv (by norm_num)).trans (add_le_add hx hk')) hq'))
    (by norm_num : (0:ℝ) ≤ 2)).trans (compare p)

theorem derivative_bound {Y : Type*} [NormedAddCommGroup Y] {D : X → Y} {V : X → ℝ}
    {L : ℝ} (hL : 0 ≤ L) (hD : AEStronglyMeasurable D μ)
    (hV : MemLp V 4 μ) (hV' : lpNorm V 4 μ ≤ p.G^(3/8:ℝ)*size p)
    (hd : ∀ x ∈ ball (0:X) r, ‖D x‖ ≤ L*V x) :
    MemLp D 4 μ ∧ lpNorm D 4 μ ≤ L*(p.G^(3/8:ℝ)*size p) := by
  have h : ∀ᵐ x ∂μ, ‖D x‖ ≤ (L • V) x := (ae_restrict_mem measurableSet_ball).mono hd
  have hm := hV.const_smul L
  refine ⟨hm.mono' hD h,?_⟩
  have he : lpNorm D 4 μ ≤ lpNorm (L • V) 4 μ := by
    rw [← toReal_eLpNorm hD,← toReal_eLpNorm hm.1]
    exact ENNReal.toReal_mono hm.2.ne (eLpNorm_mono_ae_real h)
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hL] at he
  exact he.trans (mul_le_mul_of_nonneg_left hV' hL)

end Curvature.Registration.BoostImprovement
