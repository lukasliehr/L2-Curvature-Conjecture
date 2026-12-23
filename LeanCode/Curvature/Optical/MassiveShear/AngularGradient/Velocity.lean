import Curvature.Optical.MassiveShear.AngularGradient.Product
import Curvature.Optical.MassiveShear.Residual.Statement

/-!
# The angular velocity of the normal along a cut

For `st:fd116-2:angular-gradient`. The components `m_a = g(A,e_a)` of the angular derivative
`A = d_ωN` in the parallel frame are at most `K`. By metric compatibility and the formula for
`D_XA` their differential is bounded in `L²` on every cut. So multiplication by `m_a` acts on the
functions of order `-1/2`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Manifold Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Angular (Sphere Space planeAt)
open Heat.Parameter (Time)
open Sharp (X)
open Sharp.Frame (Word)
open Slab (side)
open Transported (Along.At Along.cov Along.tangent)
open Transverse (Sized)

private theorem slope_algebra {x y z w a b c e K n : ℝ} (h₁ : |x| ≤ 2*n*a) (h₂ : |y| ≤ 2*n*b*K)
    (h₃ : |z| ≤ 2*n*K*c) (h₄ : |w| ≤ 2*K*e*n) :
    |x - y - z + w| ≤ (2*a + 2*K*(b+c) + 2*K*e)*n := by
  have e₁ := abs_add_le (x-y-z) w
  have e₂ := abs_sub (x-y) z
  have e₃ := abs_sub x y
  calc _ ≤ 2*n*a + 2*n*b*K + 2*n*K*c + 2*K*e*n := by linarith
    _ = _ := by ring

section Fields

variable {S : ℝ} (G : Geometry S) {θ : Sphere}

/-- The angular velocity of the normal is smooth on the slab. -/
theorem Geometry.velocity_smooth (ν : TangentSpace 𝓘(ℝ,X) θ) :
    ContDiffOn ℝ ∞ (fun p => G.phase.W p θ ν) (side (Icc 0 S) Space) := by
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  have h := (comp_W (P := G.phase) (IsManifold.chart_mem_maximalAtlas θ) (preferred_angle hθ)
    ν).regular (preferred_angle hθ) (chartAt Space (0 : Space))
      (IsManifold.chart_mem_maximalAtlas 0)
  rw [rep_space] at h
  exact h.mono fun p hp => ⟨hp,mem_univ _,mem_univ _⟩

/-- The metric of the slab is smooth in the coordinates of `ℝ³`. -/
theorem Geometry.slabMetric_smooth (θ : Sphere) :
    ContDiffOn ℝ ∞ G.slab.metric (ClosedData.cylinder 0 S Space) := fun p hp => by
  have hm : (G.closed θ).metricIn (chartAt Space (0 : Space)) = G.slab.metric :=
    G.slab.metricIn_space 0
  rw [← hm]
  exact ((G.closed θ).metricIn_ext (p := p) (IsManifold.chart_mem_maximalAtlas 0) hp
    (mem_univ _)).regular hp

/-- The angular velocity is tangent to the slices. -/
theorem Geometry.velocity_time (ν : TangentSpace 𝓘(ℝ,X) θ) {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) :
    (G.phase.W p θ ν).1 = 0 :=
  ((G.phase.plane_iff hp (mem_univ θ)).mp ((G.phase.plane_proj hp (mem_univ θ)).mpr
    (W_screen hp (mem_univ θ) ν))).1

theorem Geometry.speed_eq (ϑ : planeAt θ) {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) :
    G.speed ϑ p = √(G.slab.metric p (G.phase.W p θ (direction θ ϑ))
      (G.phase.W p θ (direction θ ϑ))) := by
  have h : G.slab.metric p (G.phase.W p θ (direction θ ϑ)) (G.phase.W p θ (direction θ ϑ)) =
      G.slab.slice p (G.phase.W p θ (direction θ ϑ)).2 (G.phase.W p θ (direction θ ϑ)).2 := by
    rw [PhaseSlab.metric_slice,G.velocity_time _ hp]
    ring
  rw [h]
  rfl

end Fields

namespace Sheet

variable {S : ℝ} {G : Geometry S} {t : ℝ} {θ : Sphere} (C : Sheet G t θ)
    (ν : TangentSpace 𝓘(ℝ,X) θ)

/-- The component `g(A,e_a)` of the angular velocity of the normal. -/
def velocity (a : Fin 2) (y : X) : ℝ :=
  G.slab.metric (C.Φ y) (G.phase.W (C.Φ y) θ ν) (C.E y a)

theorem velocity_vector : ContDiff ℝ ∞ fun y => G.phase.W (C.Φ y) θ ν :=
  contDiffOn_univ.mp ((G.velocity_smooth ν).comp C.Φ_smooth.contDiffOn fun _ _ =>
    ⟨C.time,mem_univ _⟩)

theorem velocity_regular (a : Fin 2) : ContDiff ℝ ∞ (C.velocity ν a) := by
  have h₁ : ContDiff ℝ ∞ fun y => G.slab.metric (C.Φ y) :=
    contDiffOn_univ.mp ((G.slabMetric_smooth θ).comp C.Φ_smooth.contDiffOn fun y _ => C.mem y)
  exact (h₁.clm_apply (C.velocity_vector ν)).clm_apply (C.E_smooth a)

variable (y : X)

theorem velocity_expand :
    G.phase.W (C.Φ y) θ ν = ∑ a, C.velocity ν a y • C.E y a :=
  (W_screen (P := G.phase) (p := C.Φ y) C.time (mem_univ θ) ν).symm.trans
    ((C.screenPair y).proj (p := C.Φ y) C.time (mem_univ θ) _)

theorem velocity_sq : ∑ a, C.velocity ν a y ^ 2 =
    G.slab.metric (C.Φ y) (G.phase.W (C.Φ y) θ ν) (G.phase.W (C.Φ y) θ ν) := by
  refine Eq.symm ((congrArg (G.slab.metric (C.Φ y) (G.phase.W (C.Φ y) θ ν))
    (C.velocity_expand ν y)).trans ?_)
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_smul,smul_eq_mul,sq,velocity]

theorem velocity_deriv (a : Fin 2) (v : X) : fderiv ℝ (C.velocity ν a) y v =
    G.slab.metric (C.Φ y) (G.slab.cov (C.Φ y) (fun p => G.phase.W p θ ν) (C.lift y v)) (C.E y a) +
      ∑ b, C.velocity ν b y * C.L.omega y v b a := by
  have hw := ((C.velocity_vector ν).differentiable (by simp) y).differentiableWithinAt
    (s := univ)
  have he := ((C.E_smooth a).differentiable (by simp) y).differentiableWithinAt (s := univ)
  have h := (C.along y).pairing v hw he
  rw [fderivWithin_univ] at h
  refine h.trans (congrArg₂ (· + ·) ?_ ?_)
  · refine congrArg (fun w => G.slab.metric (C.Φ y) w (C.E y a)) ?_
    have h₁ : HasFDerivAt (fun y => G.phase.W (C.Φ y) θ ν) ((fderivWithin ℝ
        (fun p => G.phase.W p θ ν) (side (Icc 0 S) Space) (C.Φ y)).comp (fderiv ℝ C.Φ y)) y :=
      (((G.velocity_smooth ν (C.Φ y) ⟨C.time,mem_univ _⟩).differentiableWithinAt
        (by simp)).hasFDerivWithinAt.comp_hasFDerivAt y
          ((C.Φ_smooth.differentiable (by simp)) y).hasFDerivAt
            (.of_forall fun _ => ⟨C.time,mem_univ _⟩))
    rw [Along.cov,Along.tangent,fderivWithin_univ,fderivWithin_univ,h₁.fderiv,
      ContinuousLinearMap.comp_apply,C.tangent,G.slab.cov_space,Geometry.conn,ΓIn,metricIn_space]
    rfl
  · refine (congrArg (fun w => G.slab.metric (C.Φ y) w (Along.cov univ C.Φ G.conn v
      (fun z => C.E z a) y)) (C.velocity_expand ν y)).trans ?_
    rw [map_sum,_root_.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul,_root_.smul_apply,smul_eq_mul]
    exact congrArg (_ * ·) (((G.phase.laws (p := C.Φ y) C.time (mem_univ θ)).symm _ _).trans
      (C.conn_frame y v a b))

/-- The covariant derivative of the angular velocity along the cut. -/
theorem velocity_cov (a : Fin 2) {Y : ℝ × Space} (hY : G.phase.proj (C.Φ y) θ Y = Y) :
    G.slab.metric (C.Φ y) (G.slab.cov (C.Φ y) (fun p => G.phase.W p θ ν) Y) (C.E y a) =
      G.phase.dchi (C.Φ y) θ ν Y (C.E y a) -
        (G.phase.jet (C.Φ y) θ).kappa Y * C.velocity ν a y -
          G.slab.metric (C.Φ y) Y (G.phase.W (C.Φ y) θ ν) *
            (G.phase.jet (C.Φ y) θ).zeta (C.E y a) := by
  have hp : (C.Φ y).1 ∈ Icc 0 S := C.time
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  have hl := G.phase.laws (p := C.Φ y) hp hθ
  have hT : G.slab.metric (C.Φ y) (G.slab.T (C.Φ y)) (C.E y a) = 0 := ((C.screenPair y).mem a).1
  have hN : G.slab.metric (C.Φ y) (G.phase.N (C.Φ y) θ) (C.E y a) = 0 :=
    ((C.screenPair y).mem a).2
  have hL : G.slab.metric (C.Φ y) (G.phase.L (C.Φ y) θ) (C.E y a) = 0 := by
    change G.slab.metric (C.Φ y) (G.slab.T (C.Φ y) + G.phase.N (C.Φ y) θ) (C.E y a) = 0
    rw [map_add,_root_.add_apply,hT,hN,add_zero]
  have hs (α : (ℝ × Space) →L[ℝ] ℝ) :
      G.slab.metric (C.Φ y) (G.slab.sharp (C.Φ y) α) (C.E y a) = α (C.E y a) := hl.sharp_pair α _
  rw [section_W (P := G.phase) (p := C.Φ y) hp hθ ν hY]
  simp only [map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,smul_eq_mul,hs,hN,hL,mul_zero,
    sub_zero]
  rfl

/-- The components of a tangent vector of the chart. -/
theorem lift_expand (hg : ∀ v, C.L.g y v v ≤ 2 * ‖v‖^2) (v : X) : ∃ c : Fin 2 → ℝ,
    C.lift y v = ∑ b, c b • C.E y b ∧ ∑ b, |c b| ≤ 2 * ‖v‖ := by
  have hp := C.mem_time y
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  have h₁ : G.phase.proj (C.Φ y) θ (C.lift y v) = C.lift y v :=
    (G.phase.plane_proj (p := C.Φ y) hp hθ).mp
      ((PositivePhase.plane_iff (p := C.Φ y) hp hθ).mpr ⟨rfl,C.level y v⟩)
  have h₂ : C.lift y v = ∑ a, G.slab.metric (C.Φ y) (C.lift y v) (C.E y a) • C.E y a :=
    h₁.symm.trans ((C.screenPair y).proj (p := C.Φ y) hp hθ (C.lift y v))
  refine ⟨_,h₂,?_⟩
  have h₃ : C.L.g y v v = ∑ a, G.slab.metric (C.Φ y) (C.lift y v) (C.E y a) ^ 2 := by
    refine (C.metric_lift y v v).symm.trans
      ((congrArg (G.slab.metric (C.Φ y) (C.lift y v)) h₂).trans ?_)
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul,smul_eq_mul,sq]
  have h₄ := hg v
  rw [h₃,Fin.sum_univ_two] at h₄
  rw [Fin.sum_univ_two]
  refine le_of_sq_le_sq ?_ (by positivity)
  have h₅ := sq_abs (G.slab.metric (C.Φ y) (C.lift y v) (C.E y 0))
  have h₆ := sq_abs (G.slab.metric (C.Φ y) (C.lift y v) (C.E y 1))
  nlinarith [sq_nonneg (|G.slab.metric (C.Φ y) (C.lift y v) (C.E y 0)| -
    |G.slab.metric (C.Φ y) (C.lift y v) (C.E y 1)|)]

/-- The connection form of the frame. -/
theorem omega_le (v : X) (a b : Fin 2) : |C.L.omega y v a b| ≤ ‖C.L.Γ y‖ * ‖v‖ := by
  have h₀ : |C.L.omega y v 1 0| ≤ ‖C.L.Γ y‖ * ‖v‖ := by
    have h : C.L.omega y v 1 0 = ⟪v,C.L.Γ y⟫_ℝ := C.L.rotation_inner y v
    rw [h,mul_comm]
    exact abs_real_inner_le_norm _ _
  have hn : 0 ≤ ‖C.L.Γ y‖ * ‖v‖ := by positivity
  have hd (a : Fin 2) : C.L.omega y v a a = 0 := by linarith [C.L.omega_skew y v a a]
  obtain rfl | rfl := index_cases a <;> obtain rfl | rfl := index_cases b
  · rwa [hd,abs_zero]
  · rwa [C.L.omega_skew,abs_neg]
  · exact h₀
  · rwa [hd,abs_zero]

/-- A linear function on a tangent vector of the chart. -/
theorem lift_le (hg : ∀ v, C.L.g y v v ≤ 2 * ‖v‖^2) (f : (ℝ × Space) →L[ℝ] ℝ) {B : ℝ}
    (hB : ∀ b, |f (C.E y b)| ≤ B) (v : X) : |f (C.lift y v)| ≤ 2 * ‖v‖ * B := by
  obtain ⟨c,hc,hs⟩ := C.lift_expand y hg v
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  rw [hc,map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun b => |c b| * B) fun b _ => ?_).trans ?_
  · rw [map_smul,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (hB b) (abs_nonneg _)
  · rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hs hB₀

/-- The connection term of the differential of the angular velocity. -/
theorem velocity_connection {K : ℝ} (hK : ∀ a, |C.velocity ν a y| ≤ K) (a : Fin 2) (v : X) :
    |∑ b, C.velocity ν b y * C.L.omega y v b a| ≤ 2 * K * ‖C.L.Γ y‖ * ‖v‖ := by
  have h (b : Fin 2) : |C.velocity ν b y * C.L.omega y v b a| ≤ K * (‖C.L.Γ y‖ * ‖v‖) := by
    rw [abs_mul]
    exact mul_le_mul (hK b) (C.omega_le y v b a) (abs_nonneg _) ((abs_nonneg _).trans (hK 0))
  rw [Fin.sum_univ_two]
  refine (abs_add_le _ _).trans ((add_le_add (h 0) (h 1)).trans_eq ?_)
  ring

/-- A bilinear form on a tangent vector of the chart. -/
theorem lift_form (hg : ∀ v, C.L.g y v v ≤ 2 * ‖v‖^2) (f : Curvature.Chart.Form (ℝ × Space))
    (Y : ℝ × Space) {B : ℝ} (hB : ∀ b, |f (C.E y b) Y| ≤ B) (v : X) :
    |f (C.lift y v) Y| ≤ 2 * ‖v‖ * B := by
  have h := C.lift_le y hg (f.flip Y) (B := B) (fun b => by
    rw [ContinuousLinearMap.flip_apply]
    exact hB b) v
  rwa [ContinuousLinearMap.flip_apply] at h

private theorem product_le {x z a b : ℝ} (hx : |x| ≤ a) (hz : |z| ≤ b) : |x*z| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul hx hz (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem velocity_symm (b : Fin 2) :
    G.slab.metric (C.Φ y) (C.E y b) (G.phase.W (C.Φ y) θ ν) = C.velocity ν b y :=
  (G.phase.laws (p := C.Φ y) C.time (mem_univ θ)).symm _ _

/-- The differential of the components of the angular velocity. -/
theorem velocity_slope (hg : ∀ v, C.L.g y v v ≤ 2 * ‖v‖^2) {K : ℝ}
    (hK : ∀ a, |C.velocity ν a y| ≤ K) (a : Fin 2) : ‖fderiv ℝ (C.velocity ν a) y‖ ≤
      2 * G.phase.size (C.Φ y) θ (two (G.phase.dchi (C.Φ y) θ ν)) +
        2 * K * (G.phase.size (C.Φ y) θ (one (G.phase.jet (C.Φ y) θ).kappa) +
          G.phase.size (C.Φ y) θ (one (G.phase.jet (C.Φ y) θ).zeta)) + 2 * K * ‖C.L.Γ y‖ := by
  have hK₀ : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have s₁ := G.phase.size_nonneg (p := C.Φ y) (θ := θ) (two (G.phase.dchi (C.Φ y) θ ν))
  have s₂ := G.phase.size_nonneg (p := C.Φ y) (θ := θ) (one (G.phase.jet (C.Φ y) θ).kappa)
  have s₃ := G.phase.size_nonneg (p := C.Φ y) (θ := θ) (one (G.phase.jet (C.Φ y) θ).zeta)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hY : G.phase.proj (C.Φ y) θ (C.lift y v) = C.lift y v :=
    (G.phase.plane_proj (p := C.Φ y) C.time (mem_univ θ)).mp
      ((PositivePhase.plane_iff (p := C.Φ y) C.time (mem_univ θ)).mpr ⟨rfl,C.level y v⟩)
  have h₁ := C.lift_form y hg (G.phase.dchi (C.Φ y) θ ν) (C.E y a)
    (fun b => C.component_two y _ b a) v
  have h₂ := product_le (C.lift_le y hg (G.phase.jet (C.Φ y) θ).kappa
    (fun b => C.component_one y _ b) v) (hK a)
  have h₃ := product_le (C.lift_form y hg (G.slab.metric (C.Φ y)) (G.phase.W (C.Φ y) θ ν)
    (B := K) (fun b => by
      rw [C.velocity_symm]
      exact hK b) v) (C.component_one y (G.phase.jet (C.Φ y) θ).zeta a)
  have h₄ := C.velocity_connection ν y hK a v
  rw [Real.norm_eq_abs,C.velocity_deriv,C.velocity_cov ν y a hY]
  exact slope_algebra h₁ h₂ h₃ h₄

end Sheet

end Curvature.Optical.MassiveShear
