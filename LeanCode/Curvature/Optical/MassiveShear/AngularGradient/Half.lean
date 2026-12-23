import Curvature.Optical.CutTrace.Products
import Curvature.Optical.Massive.Flat.Derivative
import Curvature.Optical.Massive.Graph
import Curvature.Sharp.Sobolev.FirstOrder
import Curvature.Sobolev.Interpolation

/-!
# The shifted block between the orders `-1/2` and `1/2`

For `st:fd116-2:angular-gradient`. A smooth square integrable section whose image under `D + i` has
components bounded in `H^{-1/2}` is bounded in `H^{1/2}`. Interpolation with its norm in `H¹` and
the plane embedding of order `2/3` give the bound in `L⁶`.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.MassiveShear.AngularGradient

open CutTrace (Weak)
open Massive (Small)
open Massive.Graph (Models Conclusion)
open Sharp (X)
open Sobolev (Hs blend)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply L1Loc Test)

attribute [local instance] InnerProductSpace.complexToReal

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Multiples of a fixed vector. -/
def ray (b : W) : ℂ →L[ℂ] W := (ContinuousLinearMap.id ℂ ℂ).smulRight b

theorem ray_norm (b : W) : ‖ray b‖ ≤ ‖b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg b) fun z => ?_
  change ‖z • b‖ ≤ _
  rw [norm_smul,mul_comm]

variable [CompleteSpace W]

/-- A section with bounded coefficients of order `-1/2` in fixed vectors. -/
theorem vector_class {ι : Type*} [Fintype ι] {r : ι → X → ℝ} {c : ι → W} {B : ι → ℝ}
    (hr : ∀ k, Weak (-(1/2)) (r k) (B k)) {l : X → W} (hl : Continuous l)
    (he : ∀ y, l y = ∑ k, (r k y : ℂ) • c k) : ∃ f : Hs (-(1/2)) 2 W,
      ‖f‖ ≤ ∑ k, ‖c k‖ * B k ∧ complexInjection (-(1/2)) f =
        L1Loc.injection (L1Loc.ofFunction ℂ hl.locallyIntegrable) := by
  choose u hu hn using fun k => (hr k).represents
  refine ⟨∑ k, Massive.Flat.matrix (-(1/2)) (ray (c k)) (u k),
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_),
      Subtype.ext (funext fun φ => ?_)⟩
  · exact (Massive.Flat.matrix_bound _ _).trans (mul_le_mul (ray_norm _) (hn k) (norm_nonneg _)
      (norm_nonneg _))
  · rw [map_sum,Submodule.coe_sum,Finset.sum_apply,L1Loc.injection_ofFunction]
    have h₁ (k : ι) : Integrable fun x => φ x • ((r k x : ℂ) • c k) := by
      have h : Continuous fun x => (r k x : ℂ) • c k :=
        (Complex.continuous_ofReal.comp (hr k).continuous).smul continuous_const
      exact h.locallyIntegrable.integrable_smul_left_of_hasCompactSupport φ.continuous
        φ.hasCompactSupport
    simp only [he,Finset.smul_sum]
    rw [integral_finsetSum _ fun k _ => h₁ k]
    refine Finset.sum_congr rfl fun k _ => ?_
    obtain ⟨hi,hk⟩ := hu k
    rw [Massive.Flat.matrix_test,hk,L1Loc.injection_ofFunction]
    change (∫ x, φ x • (r k x : ℂ)) • c k = _
    rw [← integral_smul_const]
    exact integral_congr_ae (.of_forall fun x => smul_assoc _ _ _)

variable [FiniteDimensional ℂ W] {C₀ h η C : ℝ} {D : Massive.Block W} {P : Small C₀ h η}
    {M : Models D P C} {hd : D.Clifford}

/-- The half-order bound of a smooth solution of the shifted equation. -/
theorem half_solution (hM : Conclusion M hd) {ι : Type*} [Fintype ι] {r : ι → X → ℝ}
    {c : ι → W} {B : ι → ℝ} (hr : ∀ k, Weak (-(1/2)) (r k) (B k)) {Z : X → W}
    (hZ : ContDiff ℝ ∞ Z) (h₂ : MemLp Z 2 volume)
    (he : ∀ y, D.expr P.toPlane Z y + Complex.I • Z y = ∑ k, (r k y : ℂ) • c k) :
    ∃ u : Hs (1/2) 2 W, ⇑(Hs.physical (by norm_num : (0:ℝ) ≤ 1/2) u) =ᵐ[volume] Z ∧
      ‖u‖ ≤ 2 * ∑ k, ‖c k‖ * B k := by
  have hc : Continuous fun y => D.expr P.toPlane Z y + Complex.I • Z y :=
    (D.expr_smooth P.toPlane hZ).continuous.add (hZ.continuous.const_smul Complex.I)
  obtain ⟨f,hf,hf'⟩ := vector_class hr hc he
  have h₃ : D.weakExpr P.toPlane (L1Loc.ofFunction ℂ hZ.continuous.locallyIntegrable) +
      Complex.I • L1Loc.injection (L1Loc.ofFunction ℂ hZ.continuous.locallyIntegrable) =
        complexInjection (-(1/2)) f := by
    rw [hf',D.weakExpr_smooth P.toPlane hZ,← map_smul,← map_add]
    refine congrArg L1Loc.injection (L1Loc.ext ?_)
    refine (L1Loc.repr_add _ _).trans (EventuallyEq.trans ?_ (L1Loc.repr_ofFunction ℂ _).symm)
    have hi := (D.expr_smooth P.toPlane hZ).continuous.locallyIntegrable (μ := volume)
    filter_upwards [L1Loc.repr_ofFunction ℂ hi,L1Loc.repr_smul Complex.I (L1Loc.ofFunction ℂ
      hZ.continuous.locallyIntegrable),L1Loc.repr_ofFunction ℂ
        hZ.continuous.locallyIntegrable] with y e₁ e₂ e₃
    rw [Pi.add_apply,e₁,e₂,Pi.smul_apply,e₃]
  have h₄ := hM.unique M.halfPlus (.inl rfl) f
    (L1Loc.ofFunction ℂ hZ.continuous.locallyIntegrable)
      (h₂.ae_eq (L1Loc.repr_ofFunction ℂ _).symm) h₃
  refine ⟨M.halfPlus.e.symm f,?_,?_⟩
  · have h₅ := (L1Loc.repr_ofFunction ℂ hZ.continuous.locallyIntegrable).symm
    rw [h₄] at h₅
    exact (h₅.trans (L1Loc.repr_ofFunction ℂ _)).symm
  · have h₅ : ‖M.halfPlus.e.symm f‖ ≤ 2 * ‖f‖ :=
      M.halfPlus.e.symm.toContinuousLinearMap.le_of_opNorm_le M.halfPlus.inverse f
    exact h₅.trans (mul_le_mul_of_nonneg_left hf two_pos.le)

omit [FiniteDimensional ℂ W] in
theorem physical_lowered {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (u : Hs b 2 W) :
    Hs.physical ha (Hs.lower hab u) = Hs.physical (ha.trans hab) u :=
  congrArg (fun w => (Lp.fourierTransformₗᵢ X W).symm (Hs.store 0 2 W w)) (Hs.lower_trans ha hab u)

/-- The constant of the plane embedding into `L⁶`. -/
def sixCost : ℝ := Sharp.PlaneSobolev.C (blend (1/2) 1 (1/3))

theorem six_order : blend (1/2) 1 (1/3) ∈ Ioo (0:ℝ) 1 := by
  constructor <;> norm_num [blend]

theorem sixCost_pos : 0 < sixCost := Sharp.PlaneSobolev.C_pos six_order

omit [FiniteDimensional ℂ W] in
/-- Interpolation between the orders `1/2` and `1` and the plane embedding of order `2/3`. -/
theorem six_bound {Z : X → W} {u : Hs (1/2) 2 W} {U : Hs 1 2 W}
    (hu : ⇑(Hs.physical (by norm_num : (0:ℝ) ≤ 1/2) u) =ᵐ[volume] Z)
    (hU : ⇑(Hs.physical zero_le_one U) =ᵐ[volume] Z) :
    eLpNorm Z 6 volume ^ 6 ≤ ENNReal.ofReal (sixCost^6 * (‖u‖^4 * ‖U‖^2)) := by
  have hm : max (1/2:ℝ) 1 ≤ 1 := max_le (by norm_num) le_rfl
  let V : Hs (max (1/2) 1) 2 W := Hs.lower hm U
  have h₁ := Hs.interpolation (s₀ := 1/2) (s₁ := 1) (θ := 1/3) (by norm_num) (by norm_num) V
  have h₂ : Hs.lower (le_max_left (1/2) 1) V = u := by
    refine Hs.physical_injective (by norm_num : (0:ℝ) ≤ 1/2) (Lp.ext ?_)
    rw [physical_lowered,physical_lowered]
    exact hU.trans hu.symm
  have h₃ : Hs.lower (le_max_right (1/2) 1) V = U := by
    refine Hs.physical_injective zero_le_one ?_
    rw [physical_lowered,physical_lowered]
  rw [h₂,h₃] at h₁
  have h₄ := Sharp.PlaneSobolev.embedding six_order
    (Hs.lower (Sobolev.blend_le_max (by norm_num) (by norm_num)) V)
  have h₅ : ENNReal.ofReal (Sharp.PlaneSobolev.p (blend (1/2) 1 (1/3))) = 6 := by
    rw [Sharp.PlaneSobolev.p,blend]
    norm_num
  rw [physical_lowered,physical_lowered,h₅,eLpNorm_congr_ae hU,← ofReal_norm] at h₄
  have h₆ : eLpNorm Z 6 volume ≤
      ENNReal.ofReal (sixCost * (‖u‖^(1-1/3:ℝ) * ‖U‖^(1/3:ℝ))) :=
    (h₄.trans_eq (ENNReal.ofReal_mul sixCost_pos.le).symm).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h₁ sixCost_pos.le))
  have hu₀ := norm_nonneg u
  have hU₀ := norm_nonneg U
  refine (pow_le_pow_left₀ zero_le h₆ 6).trans_eq ?_
  rw [← ENNReal.ofReal_pow (mul_nonneg sixCost_pos.le (by positivity)),mul_pow,mul_pow,
    ← Real.rpow_natCast (‖u‖^(1-1/3:ℝ)),← Real.rpow_natCast (‖U‖^(1/3:ℝ)),← Real.rpow_mul hu₀,
    ← Real.rpow_mul hU₀]
  have e₁ : (1-1/3:ℝ) * ((6:ℕ):ℝ) = ((4:ℕ):ℝ) := by norm_num
  have e₂ : (1/3:ℝ) * ((6:ℕ):ℝ) = ((2:ℕ):ℝ) := by norm_num
  rw [e₁,e₂,Real.rpow_natCast,Real.rpow_natCast]

end Curvature.Optical.MassiveShear.AngularGradient
