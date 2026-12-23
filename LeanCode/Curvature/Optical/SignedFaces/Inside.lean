import Curvature.Optical.Negative.Evolution.Algebra
import Curvature.Optical.SignedFaces.Fields

/-!
# Interior values of the closed optical fields

On the open product the closed fields of a signed face are the screen forms of the normal optical
function `U = σu_σ(·,ω)`. The slice lengths of `k` and of the acceleration split along `V` and the
screen.
-/

open Module Set Manifold IsManifold
open scoped Curvature.NormalFoliation ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical

open Angular (Space Sphere)
open ClosedData (times includeInterior)
open Lapse (UniformProduct)
open NormalData (Event)
open NormalizedPhase.Interval
open NormalizedPhase.Product (cutClock cut_clock)
open Strategy (Sign)
open Tensor (oneFormEquiv)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model
local notation "A₀" => 𝓘(ℝ,Event)

variable {S Λ : ℝ}

namespace Lapse.UniformProduct

variable (D : UniformProduct S Λ) (p : times 0 S × Space)

/-- The inclusion of the open product commutes with the Levi-Civita connections. -/
theorem push_nabla {Y : ∀ p : D.times × Space, TangentSpace A p}
    {Z : ∀ p : times 0 S × Space, TangentSpace A₀ p} (hY : SmoothField A Y)
    (hZ : ∀ p, D.push p (Z p) = Y (D.inner p)) (v : TangentSpace A₀ p) :
    D.push p (D.base.smooth.vectorDerivative Z p v) = D.nabla Y (D.inner p) (D.push p v) :=
  D.base.smooth.vectorDerivative_map D.setting.metric.toSmoothMetric D.inner_etale.mdiff
    D.inner_etale.extensions D.inner_etale.dim (fun p u v => D.push_pair p u v)
    (D.inner_etale.field hY hZ) hY hZ p v

theorem push_second (u v : TangentSpace A₀ p) :
    D.second (D.inner p) (D.push p u) (D.push p v) =
      -D.base.metric p (D.base.smooth.vectorDerivative D.base.T p u) v := by
  rw [D.push_pair,D.push_nabla p D.smooth_unit D.push_T]
  rfl

/-- `g(a,X) = X(log n)` for slice vectors, in the coordinates of the open product. -/
theorem push_accel (v : TangentSpace A₀ p) :
    D.accel (D.inner p) (D.push p v) =
      D.base.h p.1 p.2 (Phase.logGradient D.base p) (v : Event).2 := by
  have h : D.base.metric p (D.base.smooth.cov D.base.T D.base.T p) v =
      D.accel (D.inner p) (D.push p v) := by
    rw [D.push_pair,SmoothMetric.cov,D.push_nabla p D.smooth_unit D.push_T,D.push_T]
    rfl
  rw [← h,Phase.acceleration_T,D.base.metric_apply]
  simp only [mul_zero,zero_mul,zero_add]

/-- The second form is symmetric on slice vectors. -/
theorem second_symm {q : D.times × Space} {x y : TangentSpace A q}
    (hx : mvfderiv A (cutClock D.times) q x = 0) (hy : mvfderiv A (cutClock D.times) q y = 0) :
    D.second q x y = D.second q y x := by
  have hk (i j : Fin 3) : D.second q (D.setting.e i.succ q) (D.setting.e j.succ q) =
      D.second q (D.setting.e j.succ q) (D.setting.e i.succ q) := D.setting.k_symm i j q
  rw [Strichartz.spatial_expand D.setting hx,Strichartz.spatial_expand D.setting hy]
  generalize D.second q = β at hk ⊢
  have h (c d : Fin 3 → ℝ) : β (∑ i, c i • D.setting.e i.succ q) (∑ j, d j • D.setting.e j.succ q) =
      ∑ i, ∑ j, c i * d j * β (D.setting.e i.succ q) (D.setting.e j.succ q) := by
    simp only [Fin.sum_univ_three,map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
    ring
  rw [h,h,Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [hk j i,mul_comm (D.field q y _)]

end Lapse.UniformProduct

namespace SignedFaces

variable {D : UniformProduct S Λ} (W : SignedFaces D) (σ : Sign) (θ : Sphere)

section Points

variable (p : times 0 S × Space)

theorem inner_V : D.push p ((W.optical σ θ).V p) = W.V σ θ (D.inner p) := W.optical_V σ θ p

theorem inner_L : D.push p ((W.optical σ θ).L p) = W.L σ θ (D.inner p) := by
  change D.push p (D.base.T p + (W.optical σ θ).V p) = _
  rw [map_add,D.push_T,W.optical_V]
  rfl

theorem inner_B : D.push p ((W.optical σ θ).B p) = W.B σ θ (D.inner p) := by
  change D.push p (D.base.T p - (W.optical σ θ).V p) = _
  rw [map_sub,D.push_T,W.optical_V]
  rfl

theorem inner_b : (W.optical σ θ).b = W.b σ θ ∘ D.inner := funext (W.optical_b σ θ)

/-- Derivatives of the null lapse. -/
theorem inner_db (v : TangentSpace A₀ p) : mvfderiv A₀ (W.optical σ θ).b p v =
    mvfderiv A (W.b σ θ) (D.inner p) (D.push p v) := by
  rw [W.inner_b]
  exact D.push_apply (W.smooth_b σ θ).mdifferentiable p v

theorem slice_V : ((0:ℝ),((W.optical σ θ).V p : Event).2) = ((W.optical σ θ).V p : Event) :=
  Prod.ext ((W.optical σ θ).phase.horizontal_N p).symm rfl

theorem inner_delta :
    (W.optical σ θ).delta p = W.kappa σ θ (D.inner p) (W.V σ θ (D.inner p)) := by
  rw [(W.optical σ θ).delta_eq,D.base.second_apply,W.slice_V,kappa,← W.inner_V,D.push_second]

theorem inner_q : (W.optical σ θ).q p = D.accel (D.inner p) (W.V σ θ (D.inner p)) := by
  rw [(W.optical σ θ).q_eq (mem_univ p),← W.inner_V,D.push_accel]

theorem inner_d : (W.optical σ θ).d p = W.d σ θ (D.inner p) := by
  rw [(W.optical σ θ).d_eq,W.inner_delta,W.inner_q]
  rfl

theorem inner_nu : (W.optical σ θ).nu p = W.nu σ θ (D.inner p) := by
  change (W.optical σ θ).delta p + (W.optical σ θ).q p = _
  rw [W.inner_delta,W.inner_q,nu,d]
  ring

theorem inner_Bb : act (W.optical σ θ).B (W.optical σ θ).b p =
    mvfderiv A (W.b σ θ) (D.inner p) (W.B σ θ (D.inner p)) := by
  rw [act,W.inner_db,W.inner_B]

theorem inner_Lb : act (W.optical σ θ).L (W.optical σ θ).b p =
    mvfderiv A (W.b σ θ) (D.inner p) (W.L σ θ (D.inner p)) := by
  rw [act,W.inner_db,W.inner_L]

theorem inner_qb : (W.optical σ θ).qb p = W.qb σ θ (D.inner p) := by
  change act (W.optical σ θ).B (W.optical σ θ).b p - (W.optical σ θ).b p * (W.optical σ θ).nu p = _
  rw [W.inner_Bb,W.inner_nu,W.inner_b]
  rfl

end Points

variable {p : times 0 S × Space} (x y : ((W.optical σ θ).screen.fibre p).plane)

theorem inner_chi : letI := tangent_finite A₀ p
    bilinear ((W.optical σ θ).chi p) x y = W.chi σ θ (D.inner p) (D.push p x) (D.push p y) := by
  letI := tangent_finite A₀ p
  refine ((W.optical σ θ).phase.chi_apply p x y).trans ?_
  rw [Screen.proj_eq _ x.property,Screen.proj_eq _ y.property,D.push_pair,
    D.push_nabla p (W.smooth_L σ θ) (W.inner_L σ θ)]
  rfl

theorem inner_kP : letI := tangent_finite A₀ p
    bilinear ((W.optical σ θ).kP p) x y = D.second (D.inner p) (D.push p x) (D.push p y) := by
  letI := tangent_finite A₀ p
  rw [(W.optical σ θ).kP_apply,D.push_second,D.base.second_apply,(W.optical σ θ).horizontal x,
    (W.optical σ θ).horizontal y]

theorem inner_kappa : oneFormEquiv _ ((W.optical σ θ).kappa p) x.val =
    W.kappa σ θ (D.inner p) (D.push p x) := by
  rw [(W.optical σ θ).kappa_apply,D.base.second_apply,W.slice_V,(W.optical σ θ).horizontal x,
    kappa,← W.inner_V,D.push_second]

theorem inner_v : oneFormEquiv _ ((W.optical σ θ).v p) x.val =
    D.accel (D.inner p) (D.push p x) := by
  rw [(W.optical σ θ).v_apply,D.push_accel]

theorem inner_kappaBar : oneFormEquiv _ ((W.optical σ θ).kappaBar p) x.val =
    W.kappaBar σ θ (D.inner p) (D.push p x) := by
  change oneFormEquiv _ ((W.optical σ θ).kappa p - (W.optical σ θ).v p) x.val = _
  rw [map_sub,LinearMap.sub_apply,W.inner_kappa,W.inner_v]
  rfl

theorem inner_dP : oneFormEquiv _ ((W.optical σ θ).screen.dP (W.optical σ θ).b p) x.val =
    mvfderiv A (W.b σ θ) (D.inner p) (D.push p x) := by
  rw [(W.optical σ θ).screen.dP_on _ x,W.inner_db]

omit x in
theorem smooth_log : SmoothScalar A fun q => Real.log (W.b σ θ q) :=
  (W.smooth_b σ θ).log fun q => (W.U_phase σ).b_pos q θ

theorem inner_zeta : oneFormEquiv _ ((W.optical σ θ).zeta p) x.val =
    W.zeta σ θ (D.inner p) (D.push p x) := by
  rw [(W.optical σ θ).zeta_apply,W.inner_kappa]
  refine congrArg (W.kappa σ θ (D.inner p) (D.push p x) + ·) ?_
  have h : Real.log ∘ (W.optical σ θ).b = (fun q => Real.log (W.b σ θ q)) ∘ D.inner := by
    rw [W.inner_b]
    rfl
  rw [h]
  exact D.push_apply (W.smooth_log σ θ).mdifferentiable p _

end SignedFaces

/-! ### Slice lengths along an orthonormal screen frame -/

namespace SignedFaces

variable {D : UniformProduct S Λ} {W : SignedFaces D} {σ : Sign} {θ : Sphere}
    {p : D.times × Space} {f : Fin 2 → TangentSpace A p} (hf : W.Frame σ θ p f)

include hf in
/-- `|k|² = |k_P|² + 2|κ|² + k(V,V)²`. -/
theorem second_split : D.secondSize p ^ 2 = W.size₂ σ θ p (D.second p) ^ 2 +
    2 * W.size₁ σ θ p (W.kappa σ θ p) ^ 2 + W.kappa σ θ p (W.V σ θ p) ^ 2 := by
  have h := slice_square hf (D.second p).toBilinForm
  have hs (a : Fin 2) : D.second p (f a) (W.V σ θ p) = D.second p (W.V σ θ p) (f a) :=
    D.second_symm (hf.time a) ((W.U_phase σ).N_tangent D.temporal p θ)
  rw [Lapse.UniformProduct.secondSize,Real.sq_sqrt (by positivity)]
  refine h.trans ?_
  rw [size₁_frame hf,size₂_frame hf,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  change D.second p (W.V σ θ p) (W.V σ θ p) ^ 2 + ∑ a, D.second p (W.V σ θ p) (f a) ^ 2 +
    (∑ a, D.second p (f a) (W.V σ θ p) ^ 2 + ∑ a, ∑ b, D.second p (f a) (f b) ^ 2) =
      ∑ a, ∑ b, D.second p (f a) (f b) ^ 2 + 2 * ∑ a, D.second p (W.V σ θ p) (f a) ^ 2 +
        D.second p (W.V σ θ p) (W.V σ θ p) ^ 2
  simp only [hs]
  ring

include hf in
/-- `|a|² = |v|² + g(a,V)²`. -/
theorem accel_split : D.accelSize p ^ 2 = W.size₁ σ θ p (D.accel p) ^ 2 +
    D.accel p (W.V σ θ p) ^ 2 := by
  have h := slice_trace hf (LinearMap.BilinForm.linMulLin (D.accel p).toLinearMap
    (D.accel p).toLinearMap)
  simp only [LinearMap.BilinForm.linMulLin_apply,← pow_two] at h
  rw [Lapse.UniformProduct.accelSize,Real.sq_sqrt (by positivity),size₁_frame hf,
    Real.sq_sqrt (by positivity),add_comm]
  exact h

/-- `θ = χ + k_P` on every pair of vectors. -/
theorem bend_eq (p : D.times × Space) : W.bend σ θ p = W.chi σ θ p + D.second p := by
  have h : W.L σ θ = D.unit + W.V σ θ := rfl
  refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
  have h₁ : D.nabla (W.L σ θ) p x = D.nabla D.unit p x + D.nabla (W.V σ θ) p x := by
    rw [h]
    exact Strichartz.derivative_add D.setting D.smooth_unit (W.smooth_V σ θ) p x
  change D.field p (D.nabla (W.V σ θ) p x) y =
    D.field p (D.nabla (W.L σ θ) p x) y + -D.field p (D.nabla D.unit p x) y
  rw [h₁,map_add,add_apply]
  ring

/-! ### Smoothness of the closed fields -/

variable (W σ θ) {Y Z : ∀ p : D.times × Space, TangentSpace A p} (hY : SmoothField A Y)
include hY

theorem smooth_chi (hZ : SmoothField A Z) : SmoothScalar A fun p => W.chi σ θ p (Y p) (Z p) :=
  D.smooth_field (D.smooth_nabla (W.smooth_L σ θ) hY) hZ

theorem smooth_bend (hZ : SmoothField A Z) : SmoothScalar A fun p => W.bend σ θ p (Y p) (Z p) :=
  D.smooth_field (D.smooth_nabla (W.smooth_V σ θ) hY) hZ

theorem smooth_kappa : SmoothScalar A fun p => W.kappa σ θ p (Y p) :=
  D.smooth_second (W.smooth_V σ θ) hY

theorem smooth_kappaBar : SmoothScalar A fun p => W.kappaBar σ θ p (Y p) :=
  (W.smooth_kappa σ θ hY).sub (D.smooth_accel hY)

theorem smooth_db : SmoothScalar A fun p => mvfderiv A (W.b σ θ) p (Y p) :=
  Coarea.smooth_directional D.setting.metric.toSmoothMetric (W.smooth_b σ θ) hY

theorem smooth_zeta : SmoothScalar A fun p => W.zeta σ θ p (Y p) :=
  (W.smooth_kappa σ θ hY).add
    (Coarea.smooth_directional D.setting.metric.toSmoothMetric (W.smooth_log σ θ) hY)

omit hY

theorem smooth_d : SmoothScalar A (W.d σ θ) :=
  (W.smooth_kappa σ θ (W.smooth_V σ θ)).sub (D.smooth_accel (W.smooth_V σ θ))

theorem smooth_nu : SmoothScalar A (W.nu σ θ) :=
  (W.smooth_d σ θ).add ((SmoothScalar.constant 2).mul (D.smooth_accel (W.smooth_V σ θ)))

theorem smooth_qb : SmoothScalar A (W.qb σ θ) :=
  (W.smooth_db σ θ (W.smooth_B σ θ)).sub ((W.smooth_b σ θ).mul (W.smooth_nu σ θ))

end SignedFaces
end Curvature.Optical
