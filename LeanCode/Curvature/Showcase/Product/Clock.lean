import Curvature.Geometry.NormalLapse.Evolution
import Curvature.Showcase.Product.Field
import Curvature.Terminal.Collar.Identity

/-!
# The clock and the leaves of the metric `-n² dt² + γ_t`

On `K × N` with the metric of `Fields`, real time is a temporal function with lapse `n` and normal
velocity `∂_t`. Hence the product is a temporal space and the map `(t,x) ↦ (t,x)` is its normal
parametrization. The metric of the leaf at time `t` is `γ_t` in the labels. The second form of the
leaf is determined by `∂_t γ = -2 n k`, where the derivative is one-sided at an included end.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 1024

namespace Curvature.Showcase.Product.Fields

open Harmonic (X)
open NormalLapse (leaf)
open Optical.ClosedData (productForm_apply)
open Terminal.Collar (clock clock_deriv clock_smooth identity_parametrization identity_product
  leafCharts leafManifold leaf_points points points_mem slice slice_deriv)
open Terminal.ShiftedMetric (dv dv_timeVector model timeVector)
open Time (halfModel)

attribute [local instance] Time.Domain.charts Time.Domain.manifold leafCharts leafManifold

local notation "S₃" => 𝓘(ℝ,X)

variable {K : Time.Domain} {N : Type*} [TopologicalSpace N] [ChartedSpace X N] {P : Fields K N}

/-- The multiple `c ∂_t` of the real time tangent of the product. -/
def timeTangent (z : K × N) (c : ℝ) : TangentSpace model z :=
  (c • timeVector z.1,(0 : TangentSpace S₃ z.2))

theorem split_time (z : K × N) (c : ℝ) : split z (timeTangent z c) = (c,(0:X)) := by
  refine Prod.ext ?_ rfl
  change dv z.1 (c • timeVector z.1) = c
  rw [map_smul,dv_timeVector,smul_eq_mul,mul_one]

theorem clock_time (z : K × N) (c : ℝ) :
    mvfderiv model (clock K N) z (timeTangent z c) = c :=
  (clock_deriv z _).trans (congrArg Prod.fst (split_time z c))

theorem smul_time (z : K × N) (r c : ℝ) : r • timeTangent z c = timeTangent z (r*c) := by
  apply (split_invertible z).injective
  rw [map_smul,split_time,split_time]
  exact Prod.ext rfl (smul_zero r)

theorem metric_time (z : K × N) (c : ℝ) (w : TangentSpace model z) :
    P.metric z (timeTangent z c) w = -((P.n z.1 z.2)^2 * c * dv z.1 w.1) := by
  rw [metric_split,split_time,split_apply,productForm_apply,map_zero]
  change -(P.n z.1 z.2)^2 * c * dv z.1 w.1 + 0 = _
  ring

variable [IsManifold S₃ ∞ N]

variable (P) in
theorem clock_gradient (z : K × N) : gradient model P.metric (clock K N) z =
    timeTangent z (-((P.n z.1 z.2)^2)⁻¹) := by
  have hn : (P.n z.1 z.2)^2 ≠ 0 := pow_ne_zero 2 (P.n_pos _ z.1.property z.2).ne'
  apply metric_injective z
  refine ContinuousLinearMap.ext fun w => ?_
  rw [P.lorentzian.toSmoothMetric.gradient_pairing,metric_time,clock_deriv,mul_neg,
    mul_inv_cancel₀ hn,neg_mul,one_mul,neg_neg]

variable (P) in
theorem clock_square (z : K × N) :
    clockSquare model P.metric (clock K N) z = -((P.n z.1 z.2)^2)⁻¹ := by
  rw [clockSquare,P.lorentzian.toSmoothMetric.gradient_pairing,clock_gradient,clock_time]

variable (P) in
theorem timelike (z : K × N) : clockSquare model P.metric (clock K N) z < 0 := by
  rw [clock_square]
  exact neg_neg_of_pos (inv_pos.mpr (pow_pos (P.n_pos _ z.1.property z.2) 2))

variable (P) in
/-- The lapse of real time is `n`. -/
theorem lapse_eq (z : K × N) : lapse model P.metric (clock K N) z = P.n z.1 z.2 := by
  rw [lapse,clock_square,neg_neg,Real.sqrt_inv,Real.sqrt_sq (P.n_pos _ z.1.property z.2).le,
    inv_inv]

variable (P) in
/-- The normal velocity of real time is `∂_t`. -/
theorem velocity_eq (z : K × N) : normalVelocity model P.metric (clock K N) z =
    (timeVector z.1,(0 : TangentSpace S₃ z.2)) := by
  have hn : (P.n z.1 z.2)^2 ≠ 0 := pow_ne_zero 2 (P.n_pos _ z.1.property z.2).ne'
  rw [normalVelocity_eq (P.timelike z),clock_square,clock_gradient,smul_time,
    inv_mul_cancel₀ (neg_ne_zero.mpr (inv_ne_zero hn))]
  exact Prod.ext (one_smul ℝ (timeVector z.1)) rfl

variable (P) in
/-- The identity of `K × N` as a normal product. The time `a` is used outside of `K` only. -/
theorem product (a : K) :
    NormalLapse.Product (V := X) model P.metric K (clock K N) (points a) :=
  identity_product P.lorentzian P.timelike P.velocity_eq a

variable (P) in
/-- The identity of `K × N` as a normal parametrization. -/
theorem parametrization (a : K) :
    Temporal.Parametrization model P.metric K (clock K N) (points a) :=
  identity_parametrization P.lorentzian P.timelike P.velocity_eq a

variable (a : K) {s : ℝ} (hs : s ∈ K.carrier)
include hs

theorem label_lapse (x : N) : lapse model P.metric (clock K N) (points a (s,x)) = P.n s x := by
  rw [points_mem a hs,lapse_eq]

/-- The leaves carry the metrics `γ` in the labels. -/
theorem label_metric : (P.parametrization a).metric s = P.γ s := by
  funext x
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  change inducedField S₃ model (leaf (points a) s) P.metric x u v = _
  rw [leaf_points a ⟨s,hs⟩,inducedField_apply,slice_deriv,slice_deriv]
  refine (metric_apply (slice ⟨s,hs⟩ x) _ _).trans ?_
  have h₀ : dv (⟨s,hs⟩ : K) (0 : TangentSpace halfModel (⟨s,hs⟩ : K)) = 0 := map_zero _
  refine (congrArg₂ (fun p q => -(P.n s x)^2 * p * q + P.γ s x u v) h₀ h₀).trans ?_
  ring

variable [T2Space N] [SecondCountableTopology N] [Nonempty N]

omit hs in
variable (P) in
/-- The product with the leaves of real time is a temporal space. -/
theorem space : Temporal.Space model P.metric K (clock K N) :=
  Terminal.Collar.space P.lorentzian P.timelike

/-- The second form of a leaf in the labels is the form `κ` with `∂_t γ = -2 n κ`. -/
theorem label_second {κ : BilinearField S₃ N} (h : ∀ x u v,
      HasDerivWithinAt (fun r => P.γ r x u v) (-2 * P.n s x * κ x u v) K.carrier s) :
    (P.parametrization a).second P.space s = κ := by
  funext x
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  have h₁ := (P.product a).metric_evolution hs x u v
  have h₂ : HasDerivWithinAt
      (fun r => NormalLapse.Product.G model P.metric (points a) r x u v)
      (-2 * P.n s x * κ x u v) K.carrier s :=
    (h x u v).congr (fun r hr => congrFun (label_metric (P := P) a hr) x ▸ rfl)
      (congrFun (label_metric (P := P) a hs) x ▸ rfl)
  have he := (K.uniqueDiff s hs).eq_deriv _ h₁ h₂
  have hn : NormalLapse.Product.n model P.metric (clock K N) (points a) s x = P.n s x :=
    label_lapse a hs x
  rw [hn] at he
  exact mul_left_cancel₀
    (mul_ne_zero (by norm_num) (P.n_pos s hs x).ne') he

end Curvature.Showcase.Product.Fields
