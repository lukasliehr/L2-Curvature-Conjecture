import Curvature.ProductSlab.Lengths
import Curvature.ProductSlab.Trim

/-!
# Face derivatives in the frame

For `st:fd156-1:norms` and `st:fd156-1:cap-balance`. With the frame components `N_i` of the unit
normal of the sections, `ℓf = Tf + ∑ N_i e_i f` and `|∇_P f|² = |df|² - (∑ N_i e_i f)²`. The
components are `σ e_i u_σ/|du_σ|`, hence smooth, so that the face derivatives of a smooth scalar
are continuous on the whole window, vanish where its differential vanishes, and are at most
`|Tf| + |df|` and `|df|`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Atoms (arraySq Test differentialSupport)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

namespace Face

variable {S : ℝ} {D : Data S} {W : Window S} (H : Face D W) {f : W.J × Space → ℝ}
    (q : W.J × Space)

/-- The frame components of the unit normal of the sections. -/
def normalComp (i : Fin 3) (q : W.J × Space) : ℝ :=
  D.metric W q (H.N q) ((D.setting W).e i.succ q)

theorem normal_time : D.metric W q ((D.setting W).e 0 q) (H.N q) = 0 := by
  rw [(D.setting W).e_zero]
  exact H.null.N_perp q

theorem normalComp_unit : ∑ i, H.normalComp i q ^ 2 = 1 :=
  (frame_square (D.setting W) (H.normal_time q)).symm.trans (H.null.N_unit q)

theorem normalComp_eq (i : Fin 3) : H.normalComp i q =
    H.σ.val / gradLen (D.setting W) (D.phi W H.σ H.θ) q *
      (D.setting W).d (D.phi W H.σ H.θ) q i := by
  have hp : D.metric W q (Coarea.sliceGradient A (D.metric W) (cutClock W.J) (D.phi W H.σ H.θ) q)
      ((D.setting W).e i.succ q) = (D.setting W).d (D.phi W H.σ H.θ) q i := by
    refine Atoms.spatial_pair (D.setting W).metric.toSmoothMetric _ q _ ?_
    rw [← (D.setting W).e_zero,(D.setting W).gram,if_neg (Fin.succ_ne_zero i).symm]
  rw [normalComp,H.N_eq,map_smul,smul_apply,hp,slope_frame (D.setting W),smul_eq_mul]
  rfl

theorem normalComp_continuous (i : Fin 3) : Continuous (H.normalComp i) := by
  have hs : SmoothScalar A (D.phi W H.σ H.θ) := (D.phase W H.σ H.θ).smooth_u
  rw [funext (H.normalComp_eq · i)]
  refine (continuous_const.div (gradLen_continuous (D.setting W) hs) fun q => ?_).mul
    (scalar_continuous (smooth_d (D.setting W) hs i))
  exact (D.gradient_pos W H.σ H.θ q).ne'

/-- The derivative along the generator is `Tf + ∑ N_i e_i f`. -/
theorem ray_frame (f : W.J × Space → ℝ) : H.ray f q =
    (D.setting W).T f q + ∑ i, H.normalComp i q * (D.setting W).d f q i := by
  have hL : H.L q = (D.setting W).e 0 q + H.N q := by
    rw [(D.setting W).e_zero]
    rfl
  rw [ray,hL,map_add,frame_apply (D.setting W) (H.normal_time q)]
  rfl

theorem slice_gradient_dot (D : Data S) (f : W.J × Space → ℝ) (v : TangentSpace A q)
    (hv : D.metric W q ((D.setting W).e 0 q) v = 0) :
    D.metric W q (Coarea.sliceGradient A (D.metric W) (cutClock W.J) f q) v = mvfderiv A f q v := by
  refine Atoms.spatial_pair (D.setting W).metric.toSmoothMetric f q v ?_
  rwa [← (D.setting W).e_zero]

theorem slice_gradient_time (D : Data S) (f : W.J × Space → ℝ) :
    D.metric W q ((D.setting W).e 0 q)
      (Coarea.sliceGradient A (D.metric W) (cutClock W.J) f q) = 0 := by
  rw [(D.setting W).e_zero]
  exact Atoms.spatial_time (D.setting W).metric.toSmoothMetric f q ((D.setting W).timelike q)

/-- The squared length of the section gradient is `|df|² - (∑ N_i e_i f)²`. -/
theorem screen_frame (f : W.J × Space → ℝ) : H.screen f q ^ 2 =
    arraySq ((D.setting W).d f q) - (∑ i, H.normalComp i q * (D.setting W).d f q i) ^ 2 := by
  set Z := Coarea.sliceGradient A (D.metric W) (cutClock W.J) f q with hZ
  have hz := slice_gradient_time q D f
  have hn := H.normal_time q
  have hN : D.metric W q (H.N q) (H.N q) = 1 := H.null.N_unit q
  have h₁ : D.metric W q Z (H.N q) = ∑ i, H.normalComp i q * (D.setting W).d f q i :=
    (slice_gradient_dot q D f _ hn).trans (frame_apply (D.setting W) hn _)
  have h₂ : D.metric W q Z Z = arraySq ((D.setting W).d f q) := by
    refine (frame_square (D.setting W) hz).trans (Finset.sum_congr rfl fun i _ => ?_)
    refine congrArg (· ^ 2) (slice_gradient_dot q D f _ ?_)
    rw [(D.setting W).gram,if_neg (Fin.succ_ne_zero i).symm]
  have h₃ : D.metric W q (Z - D.metric W q Z (H.N q) • H.N q)
      (Z - D.metric W q Z (H.N q) • H.N q) =
        D.metric W q Z Z - D.metric W q Z (H.N q) ^ 2 := by
    simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,hN,
      (D.setting W).metric.symm q (H.N q) Z]
    ring
  have h₄ : 0 ≤ D.metric W q Z Z - D.metric W q Z (H.N q) ^ 2 := by
    rw [h₁,h₂,sub_nonneg]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
    rw [H.normalComp_unit,one_mul]
    rfl
  have h₅ : H.screen f q ^ 2 = D.metric W q Z Z - D.metric W q Z (H.N q) ^ 2 :=
    (congrArg (fun a => √a ^ 2) h₃).trans (Real.sq_sqrt h₄)
  rw [h₅,h₁,h₂]

theorem screen_nonneg (f : W.J × Space → ℝ) : 0 ≤ H.screen f q := Real.sqrt_nonneg _

theorem screen_eq (f : W.J × Space → ℝ) : H.screen f q = √(arraySq ((D.setting W).d f q) -
    (∑ i, H.normalComp i q * (D.setting W).d f q i) ^ 2) := by
  rw [← H.screen_frame,Real.sqrt_sq (H.screen_nonneg q f)]

theorem screen_le (f : W.J × Space → ℝ) : H.screen f q ≤ gradLen (D.setting W) f q := by
  rw [H.screen_eq]
  exact Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))

theorem normal_dot_le (f : W.J × Space → ℝ) :
    |∑ i, H.normalComp i q * (D.setting W).d f q i| ≤ gradLen (D.setting W) f q := by
  refine Real.abs_le_sqrt ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_)
  rw [H.normalComp_unit,one_mul]
  rfl

theorem abs_ray_le (f : W.J × Space → ℝ) :
    |H.ray f q| ≤ timeLen (D.setting W) f q + gradLen (D.setting W) f q := by
  rw [H.ray_frame]
  exact (abs_add_le _ _).trans (add_le_add_right (H.normal_dot_le q f) _)

theorem ray_continuous (hf : SmoothScalar A f) : Continuous (H.ray f) := by
  rw [funext (H.ray_frame · f)]
  exact (scalar_continuous (smooth_T _ hf)).add (continuous_finsetSum _ fun i _ =>
    (H.normalComp_continuous i).mul (scalar_continuous (smooth_d _ hf i)))

theorem screen_continuous (hf : SmoothScalar A f) : Continuous (H.screen f) := by
  rw [funext (H.screen_eq · f)]
  exact Real.continuous_sqrt.comp ((continuous_finsetSum _ fun i _ =>
    (scalar_continuous (smooth_d _ hf i)).pow 2).sub ((continuous_finsetSum _ fun i _ =>
      (H.normalComp_continuous i).mul (scalar_continuous (smooth_d _ hf i))).pow 2))

variable {q}

theorem ray_zero (h : mvfderiv A f q = 0) : H.ray f q = 0 := by rw [ray,h,zero_apply]

theorem screen_zero (h : mvfderiv A f q = 0) : H.screen f q = 0 := by
  have hd : (D.setting W).d f q = 0 := by
    funext i
    rw [Connection.Setting.d,Connection.D,h,zero_apply]
    rfl
  refine le_antisymm ((H.screen_le q f).trans_eq ?_) (H.screen_nonneg q f)
  rw [gradLen,hd]
  simp [arraySq]

/-- The length `|∇_P df|` of the entrywise section gradients of the spatial derivatives. -/
def screenArray (f : W.J × Space → ℝ) (q : W.J × Space) : ℝ :=
  √(∑ i, H.screen (fun q => (D.setting W).d f q i) q ^ 2)

/-- The length `|ℓ(df)|` of the entrywise generator derivatives of the spatial derivatives. -/
def rayArray (f : W.J × Space → ℝ) (q : W.J × Space) : ℝ :=
  √(∑ i, H.ray (fun q => (D.setting W).d f q i) q ^ 2)

/-- The length `|ℓf|`. -/
def rayLen (f : W.J × Space → ℝ) (q : W.J × Space) : ℝ := |H.ray f q|

theorem screenArray_continuous (hf : SmoothScalar A f) : Continuous (H.screenArray f) :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
    (H.screen_continuous (smooth_d _ hf i)).pow 2)

theorem rayArray_continuous (hf : SmoothScalar A f) : Continuous (H.rayArray f) :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
    (H.ray_continuous (smooth_d _ hf i)).pow 2)

theorem rayLen_continuous (hf : SmoothScalar A f) : Continuous (H.rayLen f) :=
  (H.ray_continuous hf).abs

theorem screenArray_zero (h : q ∉ differentialSupport A f) : H.screenArray f q = 0 := by
  have he (i : Fin 3) : H.screen (fun q => (D.setting W).d f q i) q = 0 :=
    H.screen_zero (Atoms.frame_derivative_zero (D.setting W) h i.succ)
  simp [screenArray,he]

theorem rayArray_zero (h : q ∉ differentialSupport A f) : H.rayArray f q = 0 := by
  have he (i : Fin 3) : H.ray (fun q => (D.setting W).d f q i) q = 0 :=
    H.ray_zero (Atoms.frame_derivative_zero (D.setting W) h i.succ)
  simp [rayArray,he]

end Face
end Curvature.ProductSlab
