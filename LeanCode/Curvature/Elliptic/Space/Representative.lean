import Curvature.Elliptic.Space.Pointwise
import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Canonical continuous representatives tending to zero at infinity

Extend the identity on compactly supported tests into C₀ by the linear
bound. The sharper product bound passes to the limit by continuity.
-/

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Real Topology ContDiff

namespace Curvature.Elliptic.X

open Sobolev Homogeneous

variable (𝕜 : Type*) [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [InnerProductSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V]

def testContinuous : Homogeneous.Test V →ₗ[𝕜] ZeroAtInftyContinuousMap Point V where
  toFun φ := ⟨⟨φ,φ.continuous⟩,by
    apply EventuallyEq.tendsto
    have hc : IsCompact (tsupport φ) := φ.hasCompactSupport
    filter_upwards [hc.compl_mem_cocompact] with x hx using image_eq_zero_of_notMem_tsupport hx⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

variable [FiniteDimensional ℝ V]

theorem test_product (φ : Homogeneous.Test V) :
    ‖testContinuous 𝕜 φ‖ ≤ C_X * √(‖(test 𝕜 φ).gradient‖) * √(‖(test 𝕜 φ).hessian‖) := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
    BoundedContinuousFunction.norm_le_of_nonempty]
  intro x
  change ‖φ x‖ ≤ C_X * √(‖(ofTest 𝕜 φ).gradient‖) * √(‖(ofTest 𝕜 φ).hessian‖)
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (ofTest_gradient _ _),
    eLpNorm_congr_ae (ofTest_hessian _ _)]
  exact Frequency.test_bound φ x

private theorem product_le (u : X 𝕜 V) :
    C_X * √(‖u.gradient‖) * √(‖u.hessian‖) ≤ C_X * ‖u‖ := by
  rw [mul_assoc, ← Real.sqrt_mul (norm_nonneg _),norm_eq]
  apply mul_le_mul_of_nonneg_left _ C_X_pos.le
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by
    nlinarith [norm_nonneg u.gradient,norm_nonneg u.hessian,
      mul_nonneg (norm_nonneg u.gradient) (norm_nonneg u.hessian)]⟩

theorem test_linear (φ : Homogeneous.Test V) :
    ‖testContinuous 𝕜 φ‖ ≤ C_X * ‖test 𝕜 φ‖ :=
  (test_product 𝕜 φ).trans (product_le 𝕜 _)

def representativeL (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [InnerProductSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V] [FiniteDimensional ℝ V] :
    X 𝕜 V →L[𝕜] ZeroAtInftyContinuousMap Point V :=
  (testContinuous 𝕜).extendOfNorm (test 𝕜)

theorem representativeL_test (φ : Homogeneous.Test V) :
    representativeL 𝕜 V (test 𝕜 φ) = testContinuous 𝕜 φ :=
  LinearMap.extendOfNorm_eq (f := testContinuous 𝕜 (V := V)) (e := test 𝕜 (V := V))
    test_dense ⟨C_X, test_linear 𝕜⟩ φ

variable {𝕜}

def representative (u : X 𝕜 V) : Field V := ⇑(representativeL 𝕜 V u)

theorem continuous_representative (u : X 𝕜 V) : Continuous u.representative :=
  map_continuous (representativeL 𝕜 V u)

theorem representative_decay (u : X 𝕜 V) :
    Tendsto u.representative (cocompact Point) (𝓝 0) := zero_at_infty _

theorem representative_test (φ : Homogeneous.Test V) : (test 𝕜 φ).representative = ⇑φ := by
  rw [representative, representativeL_test]
  rfl

theorem tendsto_representative {ι : Type*} {l : Filter ι} {u : X 𝕜 V} {v : ι → X 𝕜 V}
    (ht : Tendsto v l (𝓝 u)) :
    TendstoUniformly (fun i ↦ (v i).representative) u.representative l :=
  ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mp
    (((representativeL 𝕜 V).continuous.tendsto u).comp ht)

theorem tendsto_value {ι : Type*} {l : Filter ι} {u : X 𝕜 V} {v : ι → X 𝕜 V}
    (ht : Tendsto v l (𝓝 u)) :
    Tendsto (fun i ↦ (v i).value) l (𝓝 u.value) :=
  ((valueL 𝕜 V).continuous.tendsto u).comp ht

theorem representative_ae (u : X 𝕜 V) : u.representative =ᵐ[volume] ⇑u.value := by
  obtain ⟨φ,hφ⟩ := u.approximate
  have hh := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp (tendsto_value hφ)
  obtain ⟨k,hk,hk'⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
    (fun n ↦ Lp.aestronglyMeasurable (test 𝕜 (φ n)).value)
    (Lp.aestronglyMeasurable u.value) hh).exists_seq_tendsto_ae
  have he (n) : (test 𝕜 (φ n)).representative =ᵐ[volume] ⇑(test 𝕜 (φ n)).value := by
    rw [representative_test]
    exact (ofTest_ae 𝕜 _).symm
  filter_upwards [hk',ae_all_iff.mpr he] with x hx h'
  apply tendsto_nhds_unique _ hx
  exact (((tendsto_representative hφ).tendsto_at x).comp hk.tendsto_atTop).congr
    fun n ↦ h' (k n)

theorem representative_unique (u : X 𝕜 V) {v : Field V} (hv : Continuous v)
    (he : v =ᵐ[volume] ⇑u.value) : v = u.representative :=
  (hv.ae_eq_iff_eq volume u.continuous_representative).mp (he.trans u.representative_ae.symm)

theorem product_bound (u : X 𝕜 V) :
    ‖representativeL 𝕜 V u‖ ≤ C_X * √(‖u.gradient‖) * √(‖u.hessian‖) := by
  refine (test_dense (𝕜 := 𝕜) (V := V)).induction_on u ?_ ?_
  · exact isClosed_le (representativeL 𝕜 V).continuous.norm
      ((continuous_const.mul (gradientL 𝕜 V).continuous.norm.sqrt).mul
        (hessianL 𝕜 V).continuous.norm.sqrt)
  · intro φ
    rw [representativeL_test]
    exact test_product 𝕜 φ

theorem sup_bound (u : X 𝕜 V) :
    (⨆ x, ‖u.representative x‖) ≤ C_X * √(‖u.gradient‖) * √(‖u.hessian‖) ∧
    (⨆ x, ‖u.representative x‖) ≤ C_X * ‖u‖ := by
  have he : (⨆ x, ‖u.representative x‖) = ‖representativeL 𝕜 V u‖ :=
    (representativeL 𝕜 V u).toBCF.norm_eq_iSup_norm.symm
  rw [he]
  exact ⟨u.product_bound,u.product_bound.trans (product_le 𝕜 _)⟩

end Curvature.Elliptic.X
