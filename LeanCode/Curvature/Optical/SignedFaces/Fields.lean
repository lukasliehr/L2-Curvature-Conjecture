import Curvature.Measure.Coarea.ConnectionIdentities.Gradient
import Curvature.Optical.SignedFaces.Phase
import Curvature.Strichartz.Parametrix.Hessian

/-!
# The optical fields of a signed face

The fields χ, χ̄, θ, κ, κ̄, v, ζ, d, ν and q_b of `st:fd149-2:faces` are defined on the closed
product, caps included. Lengths on the screen `ker dt ∩ ker dU` are computed with the projections
of the adapted spatial frame. Every orthonormal basis of the screen gives the same length, and the
lengths of smooth fields are continuous on the closed product.
-/

open Module Set Manifold IsManifold
open scoped ContDiff Manifold Matrix Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical

open Angular (Space Sphere)
open Lapse (UniformProduct)
open NormalizedPhase.Interval
open NormalizedPhase.Product (cutClock cut_clock)
open Strategy (Sign)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model

variable {S Λ : ℝ}

namespace Lapse.UniformProduct

variable (D : UniformProduct S Λ)

/-- The future unit normal `T` of the slices. -/
def unit (p : D.times × Space) : TangentSpace A p := normal A D.field (cutClock D.times) p

/-- The covariant differential `X ↦ D_X Y` of a spacetime vector field. -/
def nabla (Y : ∀ p : D.times × Space, TangentSpace A p) (p : D.times × Space) :
    TangentSpace A p →L[ℝ] TangentSpace A p :=
  D.setting.metric.toSmoothMetric.vectorDerivative Y p

/-- The form `k(X,Y) = -g(D_X T,Y)`. On slice vectors it is the second form of the slice. -/
def second (p : D.times × Space) : TangentSpace A p →L[ℝ] TangentSpace A p →L[ℝ] ℝ :=
  -((D.field p).comp (D.nabla D.unit p))

/-- The covector `g(a,·)` of the acceleration `a = D_T T`. -/
def accel (p : D.times × Space) : TangentSpace A p →L[ℝ] ℝ :=
  D.field p (D.nabla D.unit p (D.unit p))

/-- The length of `k` in the adapted spatial frame. -/
def secondSize (p : D.times × Space) : ℝ :=
  √(∑ i : Fin 3, ∑ j : Fin 3, D.second p (D.setting.e i.succ p) (D.setting.e j.succ p) ^ 2)

/-- The length of the acceleration in the adapted spatial frame. -/
def accelSize (p : D.times × Space) : ℝ :=
  √(∑ i : Fin 3, D.accel p (D.setting.e i.succ p) ^ 2)

theorem second_apply (p : D.times × Space) (x y : TangentSpace A p) :
    D.second p x y = D.setting.second p x y := rfl

theorem smooth_unit : SmoothField A D.unit :=
  D.setting.metric.toSmoothMetric.smooth_normal D.setting.clock D.setting.timelike

theorem smooth_nabla {Y Z : ∀ p : D.times × Space, TangentSpace A p} (hY : SmoothField A Y)
    (hZ : SmoothField A Z) : SmoothField A fun p => D.nabla Y p (Z p) :=
  D.setting.metric.toSmoothMetric.smooth_vectorDerivative D.setting.atlas hZ hY

theorem smooth_field {Y Z : ∀ p : D.times × Space, TangentSpace A p} (hY : SmoothField A Y)
    (hZ : SmoothField A Z) : SmoothScalar A fun p => D.field p (Y p) (Z p) :=
  Coarea.smooth_metric_scalar D.setting.metric.toSmoothMetric hY hZ

theorem smooth_second {Y Z : ∀ p : D.times × Space, TangentSpace A p} (hY : SmoothField A Y)
    (hZ : SmoothField A Z) : SmoothScalar A fun p => D.second p (Y p) (Z p) :=
  (D.smooth_field (D.smooth_nabla D.smooth_unit hY) hZ).neg

theorem smooth_accel {Y : ∀ p : D.times × Space, TangentSpace A p} (hY : SmoothField A Y) :
    SmoothScalar A fun p => D.accel p (Y p) :=
  D.smooth_field (D.smooth_nabla D.smooth_unit D.smooth_unit) hY

end Lapse.UniformProduct

namespace SignedFaces

variable {D : UniformProduct S Λ} (W : SignedFaces D) (σ : Sign) (θ : Sphere)

/-- `V = b∇U` for `U = σu_σ(·,θ)`. -/
def V (p : D.times × Space) : TangentSpace A p := (W.U_phase σ).N p θ

/-- `L = T + V`. -/
def L (p : D.times × Space) : TangentSpace A p := D.unit p + W.V σ θ p

/-- `B = T - V`. -/
def B (p : D.times × Space) : TangentSpace A p := D.unit p - W.V σ θ p

/-- The null lapse `b = |∇U|⁻¹`. -/
def b (p : D.times × Space) : ℝ := (W.U_phase σ).b p θ

/-- `χ(X,Y) = g(D_X L,Y)`. -/
def chi (p : D.times × Space) : TangentSpace A p →L[ℝ] TangentSpace A p →L[ℝ] ℝ :=
  (D.field p).comp (D.nabla (W.L σ θ) p)

/-- `χ̄(X,Y) = g(D_X B,Y)`. -/
def chiBar (p : D.times × Space) : TangentSpace A p →L[ℝ] TangentSpace A p →L[ℝ] ℝ :=
  (D.field p).comp (D.nabla (W.B σ θ) p)

/-- `θ(X,Y) = g(∇_X V,Y)`. For slice vectors X and Y the slice connection and the spacetime
connection give the same value. -/
def bend (p : D.times × Space) : TangentSpace A p →L[ℝ] TangentSpace A p →L[ℝ] ℝ :=
  (D.field p).comp (D.nabla (W.V σ θ) p)

/-- `κ = k(V,·)`. -/
def kappa (p : D.times × Space) : TangentSpace A p →L[ℝ] ℝ := D.second p (W.V σ θ p)

/-- `κ̄ = κ - v` with `v = g(a,·)`. -/
def kappaBar (p : D.times × Space) : TangentSpace A p →L[ℝ] ℝ := W.kappa σ θ p - D.accel p

/-- `ζ = κ + d log b`. -/
def zeta (p : D.times × Space) : TangentSpace A p →L[ℝ] ℝ :=
  W.kappa σ θ p + mvfderiv A (fun q => Real.log (W.b σ θ q)) p

/-- `d = k(V,V) - g(a,V)`. -/
def d (p : D.times × Space) : ℝ := W.kappa σ θ p (W.V σ θ p) - D.accel p (W.V σ θ p)

/-- `ν = d + 2g(a,V)`. -/
def nu (p : D.times × Space) : ℝ := W.d σ θ p + 2 * D.accel p (W.V σ θ p)

/-- `q_b = Bb - bν`. -/
def qb (p : D.times × Space) : ℝ :=
  mvfderiv A (W.b σ θ) p (W.B σ θ p) - W.b σ θ p * W.nu σ θ p

/-- The projection of the adapted spatial frame to the screen `ker dt ∩ ker dU`. -/
def screenE (i : Fin 3) (p : D.times × Space) : TangentSpace A p :=
  D.setting.e i.succ p - D.field p (D.setting.e i.succ p) (W.V σ θ p) • W.V σ θ p

/-- The length of a covector on the screen. -/
def size₁ (p : D.times × Space) (ℓ : TangentSpace A p →L[ℝ] ℝ) : ℝ :=
  √(∑ i, ℓ (W.screenE σ θ i p) ^ 2)

/-- The length of a bilinear form on the screen. -/
def size₂ (p : D.times × Space) (β : TangentSpace A p →L[ℝ] TangentSpace A p →L[ℝ] ℝ) : ℝ :=
  √(∑ i, ∑ j, β (W.screenE σ θ i p) (W.screenE σ θ j p) ^ 2)

/-- An orthonormal basis of the screen at a point. -/
abbrev Frame (p : D.times × Space) (f : Fin 2 → TangentSpace A p) : Prop :=
  (W.U_phase σ).SectionFrame p θ f

section Frames

variable {W σ θ} {p : D.times × Space} {f : Fin 2 → TangentSpace A p} (hf : W.Frame σ θ p f)
include hf

/-- The frame `(V,f₁,f₂)` of the slice is orthonormal. -/
theorem slice_ortho : ∀ a b : Fin 3, D.field p ((Fin.cons (W.V σ θ p) f : Fin 3 → _) a)
    ((Fin.cons (W.V σ θ p) f : Fin 3 → _) b) = if a = b then 1 else 0 := by
  have hu (a : Fin 2) : D.field p (W.V σ θ p) (f a) = 0 := by
    have h := (W.U_phase σ).deriv_spatial D.temporal (θ := θ) (hf.time a)
    rw [hf.level a] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (inv_ne_zero ((W.U_phase σ).b_pos p θ).ne')
  refine Fin.cases (Fin.cases ?_ fun b => ?_) fun a => Fin.cases ?_ fun b => ?_
  · exact (W.U_phase σ).N_unit p θ
  · exact (hu b).trans (if_neg (Fin.succ_ne_zero b).symm).symm
  · refine ((D.setting.metric.symm p _ _).trans (hu a)).trans (if_neg (Fin.succ_ne_zero a)).symm
  · refine (hf.ortho a b).trans ?_
    simp only [Fin.succ_inj]

theorem slice_time : ∀ a : Fin 3,
    mvfderiv A (cutClock D.times) p ((Fin.cons (W.V σ θ p) f : Fin 3 → _) a) = 0 :=
  Fin.cons ((W.U_phase σ).N_tangent D.temporal p θ) hf.time

/-- The columns of the slice frame in the adapted frame. -/
theorem slice_columns (a b : Fin 3) :
    ∑ i : Fin 3, D.field p ((Fin.cons (W.V σ θ p) f : Fin 3 → _) a) (D.setting.e i.succ p) *
      D.field p ((Fin.cons (W.V σ θ p) f : Fin 3 → _) b) (D.setting.e i.succ p) =
        if a = b then 1 else 0 := by
  rw [← slice_ortho hf a b]
  conv_rhs => rw [Strichartz.spatial_expand D.setting (slice_time hf b),map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

/-- The adapted frame in the slice frame. -/
theorem slice_expand (i : Fin 3) : D.setting.e i.succ p =
    ∑ a, D.field p ((Fin.cons (W.V σ θ p) f : Fin 3 → _) a) (D.setting.e i.succ p) •
      (Fin.cons (W.V σ θ p) f : Fin 3 → _) a := by
  let F : Fin 3 → TangentSpace A p := Fin.cons (W.V σ θ p) f
  let O : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a j => D.field p (F a) (D.setting.e j.succ p)
  have hO : O * Oᵀ = 1 := by
    ext a b
    rw [Matrix.mul_apply,Matrix.one_apply]
    exact slice_columns hf a b
  have hO' (j : Fin 3) : ∑ a, O a i * O a j = if i = j then 1 else 0 := by
    have hc : Oᵀ * O = 1 := mul_eq_one_comm.mp hO
    have h := congrFun (congrFun hc i) j
    rwa [Matrix.mul_apply,Matrix.one_apply] at h
  have h : ∑ a, O a i • F a = ∑ j : Fin 3, (∑ a, O a i * O a j) • D.setting.e j.succ p := by
    calc
      _ = ∑ a, O a i • ∑ j : Fin 3, O a j • D.setting.e j.succ p :=
        Finset.sum_congr rfl fun a _ =>
          congrArg (O a i • ·) (Strichartz.spatial_expand D.setting (slice_time hf a))
      _ = ∑ a, ∑ j : Fin 3, (O a i * O a j) • D.setting.e j.succ p := by
        simp only [Finset.smul_sum,smul_smul]
      _ = ∑ j : Fin 3, ∑ a, (O a i * O a j) • D.setting.e j.succ p := Finset.sum_comm
      _ = _ := by simp only [Finset.sum_smul]
  refine Eq.trans ?_ h.symm
  simp only [hO',ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

/-- Traces over the slice in the frame `(V,f₁,f₂)`. -/
theorem slice_trace (q : LinearMap.BilinForm ℝ (TangentSpace A p)) :
    ∑ i : Fin 3, q (D.setting.e i.succ p) (D.setting.e i.succ p) =
      q (W.V σ θ p) (W.V σ θ p) + ∑ a, q (f a) (f a) := by
  let F : Fin 3 → TangentSpace A p := Fin.cons (W.V σ θ p) f
  have h (i : Fin 3) : q (D.setting.e i.succ p) (D.setting.e i.succ p) =
      ∑ a, ∑ b, (D.field p (F a) (D.setting.e i.succ p) * D.field p (F b) (D.setting.e i.succ p)) *
        q (F a) (F b) := by
    have he : D.setting.e i.succ p = ∑ a, D.field p (F a) (D.setting.e i.succ p) • F a :=
      slice_expand hf i
    generalize D.setting.e i.succ p = w at he ⊢
    generalize D.field p = B at he ⊢
    conv_lhs => rw [he]
    simp only [Fin.sum_univ_three,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul]
    ring
  calc
    _ = ∑ a, ∑ b, (∑ i : Fin 3, D.field p (F a) (D.setting.e i.succ p) *
        D.field p (F b) (D.setting.e i.succ p)) * q (F a) (F b) := by
      rw [Finset.sum_congr rfl fun i _ => h i,Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ a, q (F a) (F a) := by
      simp only [F,slice_columns hf,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,
        if_true]
    _ = _ := Fin.sum_univ_succ _

/-- The columns of an orthonormal screen basis in the adapted frame. -/
theorem frame_columns (a b : Fin 2) :
    ∑ i : Fin 3, D.field p (f a) (D.setting.e i.succ p) * D.field p (f b) (D.setting.e i.succ p) =
      if a = b then 1 else 0 := by
  refine (slice_columns hf a.succ b.succ).trans ?_
  simp only [Fin.succ_inj]

/-- The projected frame vectors in an orthonormal screen basis. -/
theorem screen_expand (i : Fin 3) :
    W.screenE σ θ i p = ∑ a, D.field p (f a) (D.setting.e i.succ p) • f a := by
  rw [screenE,D.setting.metric.symm p (D.setting.e i.succ p) (W.V σ θ p)]
  exact sub_eq_of_eq_add' ((slice_expand hf i).trans (Fin.sum_univ_succ _))

/-- Traces over the screen are computed with the projected frame. -/
theorem frame_trace (q : LinearMap.BilinForm ℝ (TangentSpace A p)) :
    ∑ i, q (W.screenE σ θ i p) (W.screenE σ θ i p) = ∑ a, q (f a) (f a) := by
  have h (i : Fin 3) : q (W.screenE σ θ i p) (W.screenE σ θ i p) =
      ∑ a, ∑ b, (D.field p (f a) (D.setting.e i.succ p) * D.field p (f b) (D.setting.e i.succ p)) *
        q (f a) (f b) := by
    rw [screen_expand hf i]
    simp only [Fin.sum_univ_two,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul]
    ring
  calc
    _ = ∑ a, ∑ b, (∑ i : Fin 3, D.field p (f a) (D.setting.e i.succ p) *
        D.field p (f b) (D.setting.e i.succ p)) * q (f a) (f b) := by
      rw [Finset.sum_congr rfl fun i _ => h i,Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ _).symm
    _ = _ := by
      simp only [frame_columns hf,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,
        if_true]

theorem frame_square (ℓ : TangentSpace A p →ₗ[ℝ] ℝ) :
    ∑ i, ℓ (W.screenE σ θ i p) ^ 2 = ∑ a, ℓ (f a) ^ 2 := by
  have h := frame_trace hf (LinearMap.BilinForm.linMulLin ℓ ℓ)
  simpa only [LinearMap.BilinForm.linMulLin_apply,← pow_two] using h

theorem size₁_frame (ℓ : TangentSpace A p →L[ℝ] ℝ) : W.size₁ σ θ p ℓ = √(∑ a, ℓ (f a) ^ 2) :=
  congrArg Real.sqrt (frame_square hf ℓ.toLinearMap)

theorem size₂_frame (β : TangentSpace A p →L[ℝ] TangentSpace A p →L[ℝ] ℝ) :
    W.size₂ σ θ p β = √(∑ a, ∑ b, β (f a) (f b) ^ 2) := by
  refine congrArg Real.sqrt ?_
  calc
    _ = ∑ i, ∑ b, β (W.screenE σ θ i p) (f b) ^ 2 :=
      Finset.sum_congr rfl fun i _ => frame_square hf (β (W.screenE σ θ i p)).toLinearMap
    _ = ∑ b, ∑ i, β (W.screenE σ θ i p) (f b) ^ 2 := Finset.sum_comm
    _ = ∑ b, ∑ a, β (f a) (f b) ^ 2 := Finset.sum_congr rfl fun b _ => frame_square hf
      { toFun := fun x => β x (f b)
        map_add' := fun x y => by rw [map_add,add_apply]
        map_smul' := fun c x => by rw [map_smul,smul_apply,RingHom.id_apply] }
    _ = _ := Finset.sum_comm

/-- The square of the length of a bilinear form on the slice in the frame `(V,f₁,f₂)`. -/
theorem slice_square (β : LinearMap.BilinForm ℝ (TangentSpace A p)) :
    ∑ i : Fin 3, ∑ j : Fin 3, β (D.setting.e i.succ p) (D.setting.e j.succ p) ^ 2 =
      β (W.V σ θ p) (W.V σ θ p) ^ 2 + ∑ a, β (W.V σ θ p) (f a) ^ 2 +
        (∑ a, β (f a) (W.V σ θ p) ^ 2 + ∑ a, ∑ b, β (f a) (f b) ^ 2) := by
  have h (ℓ : TangentSpace A p →ₗ[ℝ] ℝ) : ∑ i : Fin 3, ℓ (D.setting.e i.succ p) ^ 2 =
      ℓ (W.V σ θ p) ^ 2 + ∑ a, ℓ (f a) ^ 2 := by
    have h := slice_trace hf (LinearMap.BilinForm.linMulLin ℓ ℓ)
    simpa only [LinearMap.BilinForm.linMulLin_apply,← pow_two] using h
  have h' (y : TangentSpace A p) : ∑ i : Fin 3, β (D.setting.e i.succ p) y ^ 2 =
      β (W.V σ θ p) y ^ 2 + ∑ a, β (f a) y ^ 2 := h (β.flip y)
  rw [Finset.sum_congr rfl fun i _ => h (β (D.setting.e i.succ p)),Finset.sum_add_distrib,h',
    Finset.sum_comm,Finset.sum_congr rfl fun a _ => h' (f a),Finset.sum_add_distrib,
    Finset.sum_comm (f := fun a b => β (f a) (f b) ^ 2)]
  ring

end Frames

section Smooth

theorem smooth_V : SmoothField A (W.V σ θ) :=
  ((W.U_phase σ).smooth_fields D.temporal cut_clock θ).2.1

theorem smooth_b : SmoothScalar A (W.b σ θ) :=
  ((W.U_phase σ).smooth_fields D.temporal cut_clock θ).1

theorem smooth_L : SmoothField A (W.L σ θ) :=
  Coarea.smooth_add_field D.smooth_unit (W.smooth_V σ θ)

theorem smooth_B : SmoothField A (W.B σ θ) := by
  have h : SmoothField A (D.unit + (fun _ => -1 : D.times × Space → ℝ) • W.V σ θ) :=
    Coarea.smooth_add_field D.smooth_unit
      (Coarea.smooth_smul_field (SmoothScalar.constant (-1)) (W.smooth_V σ θ))
  have he : W.B σ θ = D.unit + (fun _ => -1 : D.times × Space → ℝ) • W.V σ θ := funext fun p => by
    change D.unit p - W.V σ θ p = D.unit p + (-1:ℝ) • W.V σ θ p
    rw [neg_one_smul,sub_eq_add_neg]
  rw [he]
  exact h

theorem smooth_screen (i : Fin 3) : SmoothField A (W.screenE σ θ i) := by
  have hc := (D.smooth_field (D.setting.smooth i.succ) (W.smooth_V σ θ)).neg
  have h : SmoothField A (D.setting.e i.succ +
      (fun p => -(D.field p (D.setting.e i.succ p) (W.V σ θ p))) • W.V σ θ) :=
    Coarea.smooth_add_field (D.setting.smooth i.succ)
      (Coarea.smooth_smul_field hc (W.smooth_V σ θ))
  have he : W.screenE σ θ i = D.setting.e i.succ +
      (fun p => -(D.field p (D.setting.e i.succ p) (W.V σ θ p))) • W.V σ θ := funext fun p => by
    change D.setting.e i.succ p - D.field p (D.setting.e i.succ p) (W.V σ θ p) • W.V σ θ p =
      D.setting.e i.succ p + (-(D.field p (D.setting.e i.succ p) (W.V σ θ p))) • W.V σ θ p
    rw [neg_smul,sub_eq_add_neg]
  rw [he]
  exact h

variable {W σ θ}

/-- The length of a smooth covector field on the screen is continuous, caps included. -/
theorem size₁_continuous {ℓ : ∀ p : D.times × Space, TangentSpace A p →L[ℝ] ℝ}
    (h : ∀ Y, SmoothField A Y → SmoothScalar A fun p => ℓ p (Y p)) :
    Continuous fun p => W.size₁ σ θ p (ℓ p) :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
    ((Coarea.scalar_contMDiff (h _ (W.smooth_screen σ θ i))).continuous.pow 2))

/-- The length of a smooth bilinear form on the screen is continuous, caps included. -/
theorem size₂_continuous
    {β : ∀ p : D.times × Space, TangentSpace A p →L[ℝ] TangentSpace A p →L[ℝ] ℝ}
    (h : ∀ Y Z, SmoothField A Y → SmoothField A Z → SmoothScalar A fun p => β p (Y p) (Z p)) :
    Continuous fun p => W.size₂ σ θ p (β p) :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((Coarea.scalar_contMDiff
      (h _ _ (W.smooth_screen σ θ i) (W.smooth_screen σ θ j))).continuous.pow 2))

end Smooth

end SignedFaces
end Curvature.Optical
