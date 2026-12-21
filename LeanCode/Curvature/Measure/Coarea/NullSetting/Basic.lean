import Curvature.Measure.Coarea.NullSetting.Smooth
import Curvature.Measure.Coarea.Temporal.Basic
import Curvature.Geometry.Optical.Screen

/-!
# A phase with nonvanishing spatial gradient on a temporal slab

The fields of st:coarea:null-setting, including the non-eikonal case.
The gradient identities of st:coarea:spacetime-chart and the null frame
use full ambient vectors at every point.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t u : M → ℝ}

def sliceGradient (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (t u : M → ℝ)
    (p : M) : TangentSpace I p :=
  gradient I g u p + mvfderiv I u p (normal I g t p) • normal I g t p

/-- Conditions (O) on a temporal slab. The eikonal equality is separate. -/
structure NullSetting (I : ModelWithCorners ℝ E H) (g : BilinearField I M)
    (J : Time.Domain) (t : M → ℝ) (P : J → Type*) [∀ r, TopologicalSpace (P r)]
    [∀ r, ChartedSpace V (P r)] (j : ∀ r, P r → M) (u : M → ℝ) : Prop
    extends TemporalSlab (V := V) I g J t P j where
  smooth_t : SmoothScalar I t
  smooth_u : SmoothScalar I u
  regular : ∀ p, sliceGradient I g t u p ≠ 0

namespace NullSetting

variable {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : NullSetting (V := V) I g J t P j u)

local notation "Y" => NullSetting (V := V) I g J t P j u

abbrev T (_h : Y) := normal I g t
abbrev n (_h : Y) := lapse I g t
abbrev grad (_h : Y) := sliceGradient I g t u
def Tu (_h : Y) (p : M) : ℝ := mvfderiv I u p (normal I g t p)
def b (_h : Y) (p : M) : ℝ :=
  (Real.sqrt (g p (sliceGradient I g t u p) (sliceGradient I g t u p)))⁻¹
def N (p : M) : TangentSpace I p := -h.b p • h.grad p
def L (p : M) : TangentSpace I p := h.T p + h.N p
def Optical : Prop := ∀ p, h.Tu p = (h.b p)⁻¹

def level (_h : Y) (c : ℝ) : Set M := {p | u p = c}
def sectionSet (_h : Y) (r c : ℝ) : Set M := {p | t p = r ∧ u p = c}

theorem T_unit (p : M) : g p (h.T p) (h.T p) = -1 := h.toTemporalSlab.unit p
theorem n_pos (p : M) : 0 < h.n p := h.toTemporalSlab.lapse_pos p

variable [IsManifold I ∞ M]

theorem smooth_n : SmoothScalar I h.n :=
  smooth_inv_sqrt (smooth_neg_scalar (smooth_metric_scalar h.metric.toSmoothMetric
    (smooth_gradient h.metric.toSmoothMetric h.smooth_t)
    (smooth_gradient h.metric.toSmoothMetric h.smooth_t)))
    (fun p => neg_pos.mpr (h.timelike p))

theorem smooth_T : SmoothField I h.T :=
  h.metric.toSmoothMetric.smooth_normal h.smooth_t h.timelike

theorem smooth_Tu : SmoothScalar I h.Tu :=
  smooth_directional h.metric.toSmoothMetric h.smooth_u h.smooth_T

theorem smooth_grad : SmoothField I h.grad :=
  smooth_add_field (smooth_gradient h.metric.toSmoothMetric h.smooth_u)
    (smooth_smul_field h.smooth_Tu h.smooth_T)

theorem T_pair (p : M) (x : TangentSpace I p) :
    g p (h.T p) x = -h.n p * mvfderiv I t p x := by
  rw [T, normal, map_smul, smul_apply, smul_eq_mul, h.metric.toSmoothMetric.gradient_pairing]

theorem T_perp_iff (p : M) (x : TangentSpace I p) :
    g p (h.T p) x = 0 ↔ mvfderiv I t p x = 0 := by
  rw [h.T_pair]
  simp [(h.n_pos p).ne']

theorem T_time (p : M) : mvfderiv I t p (h.T p) = (h.n p)⁻¹ := by
  apply mul_left_cancel₀ (neg_ne_zero.mpr (h.n_pos p).ne')
  rw [← h.T_pair, h.T_unit, neg_mul, mul_inv_cancel₀ (h.n_pos p).ne']

theorem grad_perp (p : M) : g p (h.T p) (h.grad p) = 0 := by
  change g p (h.T p) (gradient I g u p + h.Tu p • h.T p) = _
  rw [map_add, map_smul, h.T_unit, smul_eq_mul, h.metric.symm,
    h.metric.toSmoothMetric.gradient_pairing, mul_neg_one]
  exact add_neg_cancel _

theorem grad_tangent (p : M) : mvfderiv I t p (h.grad p) = 0 :=
  (h.T_perp_iff p _).mp (h.grad_perp p)

theorem grad_pair {p : M} {v : TangentSpace I p} (hv : mvfderiv I t p v = 0) :
    g p (h.grad p) v = mvfderiv I u p v := by
  change g p (gradient I g u p + h.Tu p • h.T p) v = _
  rw [map_add, add_apply, map_smul, smul_apply, (h.T_perp_iff p v).mpr hv, smul_zero, add_zero,
    h.metric.toSmoothMetric.gradient_pairing]

theorem grad_pos (p : M) : 0 < g p (h.grad p) (h.grad p) :=
  h.toTemporalSlab.spatial_positive (h.grad_tangent p) (h.regular p)

theorem b_pos (p : M) : 0 < h.b p := inv_pos.mpr (Real.sqrt_pos.mpr (h.grad_pos p))

theorem grad_sq (p : M) : g p (h.grad p) (h.grad p) = ((h.b p)⁻¹)^2 := by
  rw [b, inv_inv, Real.sq_sqrt (h.grad_pos p).le]

theorem smooth_b : SmoothScalar I h.b :=
  smooth_inv_sqrt (smooth_metric_scalar h.metric.toSmoothMetric h.smooth_grad h.smooth_grad)
    h.grad_pos

theorem smooth_N : SmoothField I h.N := smooth_smul_field (smooth_neg_scalar h.smooth_b) h.smooth_grad

theorem smooth_L : SmoothField I h.L := smooth_add_field h.smooth_T h.smooth_N

theorem N_tangent (p : M) : mvfderiv I t p (h.N p) = 0 := by
  rw [N,map_smul,h.grad_tangent,smul_zero]

theorem N_perp (p : M) : g p (h.T p) (h.N p) = 0 :=
  (h.T_perp_iff p _).mpr (h.N_tangent p)

theorem N_unit (p : M) : g p (h.N p) (h.N p) = 1 := by
  rw [N, map_smul (g p), smul_apply, map_smul, smul_eq_mul, smul_eq_mul, h.grad_sq]
  have hp := h.b_pos p
  field_simp

theorem N_pair {p : M} {v : TangentSpace I p} (hv : mvfderiv I t p v = 0) :
    g p (h.N p) v = -h.b p * mvfderiv I u p v := by
  rw [N, map_smul, smul_apply, smul_eq_mul, h.grad_pair hv]

theorem N_label (p : M) : mvfderiv I u p (h.N p) = -(h.b p)⁻¹ := by
  apply mul_left_cancel₀ (neg_ne_zero.mpr (h.b_pos p).ne')
  rw [← h.N_pair (h.N_tangent p), h.N_unit, neg_mul_neg, mul_inv_cancel₀ (h.b_pos p).ne']

omit [IsManifold I ∞ M] in
theorem gradient_t (p : M) : gradient I g t p = -(h.n p)⁻¹ • h.T p := by
  rw [T, normal, neg_smul, neg_smul, smul_neg, neg_neg, inv_smul_smul₀ (h.n_pos p).ne']

omit [IsManifold I ∞ M] in
theorem gradient_u (p : M) : gradient I g u p = -h.Tu p • h.T p + h.grad p := by
  change _ = -h.Tu p • h.T p + (gradient I g u p + h.Tu p • h.T p)
  rw [neg_smul]
  abel

theorem gradientGram (p : M) :
    g p (gradient I g t p) (gradient I g t p) = -((h.n p)⁻¹)^2 ∧
    g p (gradient I g t p) (gradient I g u p) = -(h.n p)⁻¹ * h.Tu p ∧
    g p (gradient I g u p) (gradient I g u p) = -(h.Tu p)^2 + ((h.b p)⁻¹)^2 := by
  rw [h.gradient_t, h.gradient_u]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    h.metric.symm p (h.grad p) (h.T p), h.T_unit, h.grad_perp, h.grad_sq]
  constructor
  · ring
  constructor <;> ring

/-- A common frame-independent screen, valid before imposing the null
equation. -/
def screen (p : M) : Curvature.Optical.Screen (TangentSpace I p) :=
  ⟨h.metric.toSmoothMetric.flat p,h.T p,h.N p⟩

theorem screen_valid (p : M) : (h.screen p).Valid :=
  ⟨h.metric.symm p, h.T_unit p, h.N_unit p, h.N_perp p,
    fun x hx => h.toTemporalSlab.spatial_positive ((h.T_perp_iff p _).mp x.property.1)
      (fun he => hx (Subtype.ext he))⟩

theorem screen_iff (p : M) (v : TangentSpace I p) :
    v ∈ (h.screen p).plane ↔ mvfderiv I t p v = 0 ∧ mvfderiv I u p v = 0 := by
  change g p (h.T p) v = 0 ∧ g p (h.N p) v = 0 ↔ _
  rw [h.T_perp_iff]
  exact and_congr_right fun hv => by rw [h.N_pair hv]; simp [(h.b_pos p).ne']

include h in
theorem labels_surjective (p : M) :
    Function.Surjective (fun v : TangentSpace I p => (mvfderiv I t p v,mvfderiv I u p v)) := by
  rintro ⟨x,y⟩
  refine ⟨(x*h.n p) • h.T p + ((x*h.n p*h.Tu p-y)*h.b p) • h.N p, ?_⟩
  change (mvfderiv I t p _,mvfderiv I u p _) = _
  simp only [map_add,map_smul,smul_eq_mul,h.T_time,h.N_tangent,h.N_label,
    show mvfderiv I u p (h.T p) = h.Tu p from rfl, Prod.mk.injEq]
  have hn := h.n_pos p
  have hb := h.b_pos p
  constructor <;> field_simp <;> ring

end NullSetting
end Curvature.Coarea
