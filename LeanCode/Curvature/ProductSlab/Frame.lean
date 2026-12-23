import Curvature.ProductSlab.Basic
import Curvature.ProductSlab.Screen

/-!
# The normal of the product in its coordinates

For `st:fd156-1:product`. The block form of the metric gives `T = n⁻¹∂_t` on every window. A
Lorentzian metric `-N²dt² + g(t)` with `N > 0` has timelike clock and lapse N, so that the
product condition holds as soon as the metric has this form. The length `|df|` of the frame
derivatives is the length of the spatial gradient.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open Atoms (arraySq)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock cut_clock)
open Optical.ReferenceCut

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "S₃" => 𝓘(ℝ,Space)

section Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}

/-- The length of the spatial gradient is the square-sum length of the frame derivatives. -/
theorem slope_frame (C : Connection.Setting I g t) (f : M → ℝ) (p : M) :
    Coarea.slope I g t f p = √(arraySq (C.d f p)) := by
  have hZ : g p (C.e 0 p) (Atoms.spatialGradient I g t f p) = 0 := by
    rw [C.e_zero]
    exact Atoms.spatial_time C.metric.toSmoothMetric f p (C.timelike p)
  refine congrArg Real.sqrt ((frame_square C hZ).trans (Finset.sum_congr rfl fun i _ => ?_))
  refine congrArg (· ^ 2) (Atoms.spatial_pair C.metric.toSmoothMetric f p _ ?_)
  rw [← C.e_zero,C.gram,if_neg (Fin.succ_ne_zero i).symm]

end Setting

section Form

variable {J : Time.Domain} {G : BilinearField A (J × Space)} {N : J × Space → ℝ}

/-- A metric of the form `-N²dt² + g(t)` with `N > 0` has timelike clock and lapse N. -/
theorem lapse_of_form (hG : SmoothMetric A G) {q : J × Space} (hN : 0 < N q)
    (h : ∀ u v : TangentSpace A q, G q u v = -(N q) ^ 2 * (dι q u).1 * (dι q v).1 +
      inducedField S₃ A (slice q.1) G q.2 (dι q u).2 (dι q v).2) :
    clockSquare A G (cutClock J) q < 0 ∧ lapse A G (cutClock J) q = N q := by
  have hg : gradient A G (cutClock J) q = coordinate (-((N q) ^ 2)⁻¹,0) q := by
    apply hG.nondegenerate
    refine ContinuousLinearMap.ext fun v => ?_
    rw [hG.gradient_pairing,clock_deriv,h,dι_coordinate]
    change _ = _ + inducedField S₃ A (slice q.1) G q.2 0 _
    rw [map_zero,zero_apply,add_zero]
    field_simp
  have hc : clockSquare A G (cutClock J) q = -((N q)⁻¹) ^ 2 := by
    rw [clockSquare,hG.gradient_pairing,hg,clock_deriv,dι_coordinate,inv_pow]
  have hp : 0 < (N q)⁻¹ := inv_pos.mpr hN
  refine ⟨?_,?_⟩
  · rw [hc]
    exact neg_neg_of_pos (pow_pos hp 2)
  · rw [lapse,hc,neg_neg,Real.sqrt_sq hp.le,inv_inv]

end Form

namespace Framed

variable {S : ℝ} (D : Framed S) (W : Window S)

theorem n_pos (q : W.J × Space) : 0 < D.n W q := lapse_pos ((D.setting W).timelike q)

theorem n_smooth : SmoothScalar A (D.n W) :=
  (D.setting W).metric.toSmoothMetric.smooth_lapse (D.setting W).clock (D.setting W).timelike

/-- The lapse of a window is the lapse of the product. -/
theorem n_into (q : W.J × Space) : D.n W q = lapse A D.G (cutClock D.J) (D.into W q) :=
  (D.etale W).lapse D.frame.metric.toSmoothMetric D.frame.clock q

/-- The metric is `-n²dt² + g(t)` on every window. -/
theorem metric_form (q : W.J × Space) (u v : TangentSpace A q) :
    D.metric W q u v = -(D.n W q) ^ 2 * (dι q u).1 * (dι q v).1 +
      D.g (D.time W q.1) q.2 (dι q u).2 (dι q v).2 := by
  rw [inducedField_apply,D.product,D.n_into W,cut_deriv,cut_deriv]
  rfl

/-- The future normal is `T = n⁻¹∂_t`. -/
theorem normal_eq (q : W.J × Space) :
    dι q (normal A (D.metric W) (cutClock W.J) q) = ((D.n W q)⁻¹,0) := by
  have hm := (D.setting W).metric.toSmoothMetric
  have ht := (D.setting W).timelike q
  have h₁ : (dι q (normal A (D.metric W) (cutClock W.J) q)).1 = (D.n W q)⁻¹ := by
    have h := hm.normalVelocity_clock ht
    rw [normalVelocity,map_smul,smul_eq_mul,clock_deriv] at h
    exact eq_inv_of_mul_eq_one_right h
  refine Prod.ext h₁ ((D.riemannian (D.time W q.1)).nondegenerate q.2 ?_)
  refine ContinuousLinearMap.ext fun w => ?_
  have hw : mvfderiv A (cutClock W.J) q (coordinate (0,w) q) = 0 := by
    rw [clock_deriv,dι_coordinate]
  have h := hm.normal_orthogonal hw
  rw [D.metric_form W,dι_coordinate,mul_zero,zero_add] at h
  change _ = D.g (D.time W q.1) q.2 0 w
  rw [map_zero,zero_apply]
  exact h

/-- The scalar derivative `T f = n⁻¹∂_t f`. -/
theorem T_eq (f : W.J × Space → ℝ) (q : W.J × Space) :
    (D.setting W).T f q = (D.n W q)⁻¹ * mvfderiv A f q (coordinate (1,0) q) := by
  have h : normal A (D.metric W) (cutClock W.J) q = (D.n W q)⁻¹ • coordinate (1,0) q := by
    apply (incl_invertible q).injective
    refine (D.normal_eq W q).trans ?_
    rw [map_smul]
    refine Eq.trans ?_ (congrArg ((D.n W q)⁻¹ • ·) (dι_coordinate (1,0) q).symm)
    exact Prod.ext (mul_one _).symm (smul_zero _).symm
  change mvfderiv A f q ((D.setting W).e 0 q) = _
  rw [(D.setting W).e_zero,h,map_smul,smul_eq_mul]

end Framed

namespace Data

variable {S : ℝ} (D : Data S) (W : Window S) (σ : Sign) (θ : Sphere)

/-- The signed equation `T u_σ = -σ |du_σ|` in the frame of a window. -/
theorem equation (q : W.J × Space) : (D.setting W).T (D.phi W σ θ) q =
    -σ.val * √(arraySq ((D.setting W).d (D.phi W σ θ) q)) := by
  rw [← slope_frame]
  change mvfderiv A (D.phi W σ θ) q ((D.setting W).e 0 q) = _
  rw [(D.setting W).e_zero]
  exact (D.phase W σ θ).signed q

theorem gradient_pos (q : W.J × Space) :
    0 < √(arraySq ((D.setting W).d (D.phi W σ θ) q)) := by
  rw [← slope_frame]
  exact (D.phase W σ θ).slope_pos q

end Data
end Curvature.ProductSlab
