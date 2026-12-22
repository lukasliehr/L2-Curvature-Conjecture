import Curvature.Optical.Cylinder.Regular
import Curvature.Sobolev.IntegralPlancherel

/-!
# Compact tests for the cylinder cap graph

Reduce uniqueness of the closed gradient to integration by parts on
the actual smooth core. The graph norm uses a sum, while both factors
have real Hilbert pairings for the area measure.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.Cylinder.Data

open Sharp (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t u : M → ℝ} {s u₀ : ℝ} (A : Data I g t u s u₀)

private theorem test_ext {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {m : Measure X} [IsLocallyFiniteMeasure m]
    {w z : Lp V 2 m} (h : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ v : V,
      (∫ x, ⟪φ x • v,w x⟫ ∂m) = ∫ x, ⟪φ x • v,z x⟫ ∂m) : w = z := by
  apply Lp.ext
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp w).locallyIntegrable (by norm_num))
    ((Lp.memLp z).locallyIntegrable (by norm_num))
  intro φ hd hc
  have hφ : MemLp φ 2 m := hd.continuous.memLp_of_hasCompactSupport hc
  have hi (a : Lp V 2 m) : Integrable (fun x => φ x • a x) m :=
    memLp_one_iff_integrable.mp ((Lp.memLp a).smul hφ)
  apply ext_inner_left ℝ
  intro v
  rw [← integral_inner (hi w),← integral_inner (hi z)]
  simpa only [real_inner_smul_left,real_inner_smul_right] using h φ hd hc v

theorem area_finite {r : ℝ} (hr : r ∈ Icc 0 s) : IsLocallyFiniteMeasure (A.area r) :=
  IsLocallyFiniteMeasure.withDensity_ofReal (A.J_section hr).continuous

local notation "μ" => A.area 0

/-- A scalar compact test times any constant list checks all the
ordered slots of the gradient. The adjoint test only needs to be L². -/
theorem cap_test {φ : X → ℝ} (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (v : DerivativeList) {U : X → PairList} (hu : MemLp U 2 μ)
    (hp : ∀ F : X → PairList, ContDiff ℝ ∞ F → HasCompactSupport F →
      (∫ x, ⟪φ x • v,A.capGradient F x⟫ ∂μ) = ∫ x, ⟪U x,F x⟫ ∂μ)
    {w : A.GraphPair} (hw : w ∈ A.capGraph) :
    (∫ x, ⟪φ x • v,w.ofLp.2 x⟫ ∂μ) = ⟪hu.toLp U,w.ofLp.1⟫ := by
  letI := A.area_finite (left_mem_Icc.mpr A.time.1.le)
  let V := fun x => φ x • v
  have hv : MemLp V 2 μ :=
    (hd.continuous.smul continuous_const).memLp_of_hasCompactSupport (hc.smul_right)
  have he : ∀ w ∈ A.core, ⟪hv.toLp V,w.ofLp.2⟫ = ⟪hu.toLp U,w.ofLp.1⟫ := by
    rintro w ⟨F,hF,hcF,h₁,h₂⟩
    rw [L2.inner_def,L2.inner_def]
    refine Eq.trans ?_ ((hp F hF hcF).trans ?_)
    · apply integral_congr_ae
      filter_upwards [hv.coeFn_toLp,h₂] with x hx hy
      rw [hx,hy]
    · apply integral_congr_ae
      filter_upwards [hu.coeFn_toLp,h₁] with x hx hy
      rw [hx,hy]
  have hclosed : IsClosed {w : A.GraphPair | ⟪hv.toLp V,w.ofLp.2⟫ = ⟪hu.toLp U,w.ofLp.1⟫} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have h : ⟪hv.toLp V,w.ofLp.2⟫ = ⟪hu.toLp U,w.ofLp.1⟫ := closure_minimal
    (fun x hx => he x hx) hclosed hw
  rw [← h,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp] with x hx
  rw [hx]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 450000 in
theorem cap_injective_of_parts
    (hp : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ v : DerivativeList,
      ∃ U : X → PairList, MemLp U 2 μ ∧ ∀ F : X → PairList, ContDiff ℝ ∞ F →
        HasCompactSupport F → (∫ x, ⟪φ x • v,A.capGradient F x⟫ ∂μ) = ∫ x, ⟪U x,F x⟫ ∂μ) :
    InjOn (fun w : A.GraphPair => w.ofLp.1) A.capGraph := by
  letI := A.area_finite (left_mem_Icc.mpr A.time.1.le)
  intro w hw z hz he
  change w.ofLp.1 = z.ofLp.1 at he
  apply (WithLp.equiv 1 _).injective
  refine Prod.ext he ?_
  apply test_ext
  intro φ hd hc v
  obtain ⟨U,hu,hp'⟩ := hp φ hd hc v
  exact (A.cap_test hd hc v hu hp' hw).trans ((congrArg (fun t => ⟪hu.toLp U,t⟫) he).trans
    (A.cap_test hd hc v hu hp' hz).symm)

end Curvature.Optical.Cylinder.Data
