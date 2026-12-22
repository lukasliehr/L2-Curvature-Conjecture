import Curvature.Optical.Cylinder.Basic
import Curvature.Geometry.ClockTransport

/-!
# Cylinder isometry

For `st:first-optical:cylinder-def`, send the transported generator
to the unit slice normal and keep the two screen directions fixed.
The label derivatives are computed within the closed domain, including
both time caps.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.Cylinder.Data

open Sharp (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t u : M → ℝ} {s u₀ : ℝ} (A : Data I g t u s u₀)
    {z : Base}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

theorem push_time (hz : z ∈ domain s) (Y : Base) :
    mvfderiv I t (A.Φ z) (A.push z Y) = Y.1 := by
  have hd : UniqueDiffWithinAt ℝ (domain s) z := ClosedData.unique A.time.1 _ hz
  have he : EqOn (t ∘ A.Φ) Prod.fst (domain s) := fun _ h => A.over_time _ h
  have hh := mfderiv_comp_mfderivWithin z (A.clock.mdifferentiable _)
    ((A.smooth z hz).mdifferentiableWithinAt (by simp)) hd.uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin,fderivWithin_congr he (he hz),
    hasFDerivAt_fst.hasFDerivWithinAt.fderivWithin hd] at hh
  exact (DFunLike.congr_fun hh Y).symm

theorem push_phase (hz : z ∈ domain s) (Y : Base) :
    mvfderiv I u (A.Φ z) (A.push z Y) = 0 := by
  have hd : UniqueDiffWithinAt ℝ (domain s) z := ClosedData.unique A.time.1 _ hz
  have he : EqOn (u ∘ A.Φ) (fun _ => u₀) (domain s) := fun _ h => (A.bijective.mapsTo h).1
  have hh := mfderiv_comp_mfderivWithin z (A.phase.mdifferentiable _)
    ((A.smooth z hz).mdifferentiableWithinAt (by simp)) hd.uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin,fderivWithin_congr he (he hz),fderivWithin_const_apply] at hh
  exact (DFunLike.congr_fun hh Y).symm

theorem T_unit (p : M) : g p (A.T p) (A.T p) = -1 := normal_unit (A.timelike _)

include A in
theorem b_pos (p : M) : 0 < b I g t u p := by
  have hp := A.positive p
  rw [A.optical p,inv_pos] at hp
  exact hp

include A in
theorem N_unit (p : M) : g p (N I g t u p) (N I g t u p) = 1 := by
  have hp := A.b_pos p
  have hq : 0 < g p (Coarea.sliceGradient I g t u p) (Coarea.sliceGradient I g t u p) := by
    simpa only [b,inv_pos,Real.sqrt_pos] using hp
  have he : g p (Coarea.sliceGradient I g t u p) (Coarea.sliceGradient I g t u p) =
      ((b I g t u p)⁻¹)^2 := by rw [b, inv_inv, Real.sq_sqrt hq.le]
  rw [N,map_smul (g p),smul_apply,map_smul,smul_eq_mul,smul_eq_mul,he]
  field_simp

theorem N_spatial (p : M) : g p (A.T p) (N I g t u p) = 0 := by
  have he : g p (A.T p) (Coarea.sliceGradient I g t u p) = 0 := by
    change g p (A.T p) (gradient I g u p + mvfderiv I u p (A.T p) • A.T p) = 0
    rw [map_add,map_smul,A.T_unit,smul_eq_mul,A.metric.symm,
      A.metric.toSmoothMetric.gradient_pairing,mul_neg_one,add_neg_cancel]
  rw [N,map_smul,he,smul_zero]

theorem T_lift (hz : z ∈ domain s) (x : X) :
    g (A.Φ z) (A.T (A.Φ z)) (A.lift z x) = 0 :=
  A.metric.toSmoothMetric.normal_orthogonal (A.push_time hz (0,x))

theorem N_lift (hz : z ∈ domain s) (x : X) :
    g (A.Φ z) (N I g t u (A.Φ z)) (A.lift z x) = 0 := by
  have hu : mvfderiv I u (A.Φ z) (A.lift z x) = 0 := A.push_phase hz (0,x)
  rw [N,map_smul,smul_apply,Coarea.sliceGradient,map_add,add_apply,
    A.metric.toSmoothMetric.gradient_pairing,hu,map_smul,smul_apply,
    A.T_lift hz,smul_zero,add_zero,smul_zero]

theorem lift_screen (hz : z ∈ domain s) (x : X) :
    A.lift z x ∈ (A.screen (A.Φ z)).plane := ⟨A.T_lift hz x,A.N_lift hz x⟩

theorem identify_spatial (hz : z ∈ domain s) (Y : Base) :
    g (A.Φ z) (A.T (A.Φ z)) (A.identify z Y) = 0 := by
  rw [identify,map_add,map_smul,A.N_spatial,A.T_lift hz,smul_zero,zero_add]

theorem identifyL_spatial : A.IsSpatialForm A.identifyL := fun Y _ hz => A.identify_spatial hz Y

theorem identify_isometry (hz : z ∈ domain s) (Y Z : Base) :
    g (A.Φ z) (A.identify z Y) (A.identify z Z) = A.h z Y Z := by
  have he : A.γ z Y.2 Z.2 = g (A.Φ z) (A.lift z Y.2) (A.lift z Z.2) := rfl
  rw [h_apply,he,identify,identify]
  simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,A.N_unit,
    A.metric.symm (A.Φ z) (A.lift z Y.2) (N I g t u (A.Φ z)),A.N_lift hz]
  ring

theorem push_generator (hz : z ∈ domain s) :
    A.push z (A.generator z) = L I g t u (A.Φ z) := by
  have he : A.generator z = (A.n z)⁻¹ • ((1,0) : Base) := by
    simp [generator,Prod.smul_mk]
  have hv : A.push z (1,0) = A.n z • L I g t u (A.Φ z) := A.velocity z hz
  rw [he,map_smul,hv,inv_smul_smul₀ (lapse_pos (A.timelike (A.Φ z))).ne']

theorem push_eq (hz : z ∈ domain s) (Y : Base) :
    A.push z Y = (A.n z * Y.1) • A.T (A.Φ z) + A.identify z Y := by
  have he : Y = Y.1 • ((1,0) : Base) + (0,Y.2) := by simp [Prod.smul_mk]
  have hv : A.push z (1,0) = A.n z • L I g t u (A.Φ z) := A.velocity z hz
  have hl : A.push z (0,Y.2) = A.lift z Y.2 := rfl
  conv_lhs => rw [he,map_add,map_smul,hv,hl,smul_smul,mul_comm,L,smul_add,add_assoc]
  rfl

theorem identify_eq_project (hz : z ∈ domain s) (Y : Base) :
    A.identify z Y = A.project (A.Φ z) (A.push z Y) := by
  rw [project,A.push_eq hz,A.metric.symm,map_add,map_smul,A.T_unit,
    A.identify_spatial hz,smul_eq_mul,mul_neg_one,add_zero,neg_smul]
  abel

end Curvature.Optical.Cylinder.Data
