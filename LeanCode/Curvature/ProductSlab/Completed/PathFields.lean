import Curvature.ProductSlab.Completed.FieldLimits
import Curvature.ProductSlab.Completed.PathLimit

/-!
# Fields of limits of smooth waves

Step 2 of `st:fd160-1:path-limit`. If the paths of smooth functions converge in `C(I;E₀)` or
`C(I;E_*)`, the functions, their time derivatives and their spatial derivatives converge in
`C(I;L²(B))` for each ball B, to `φ`, `nW` and `D_xφ`. On relatively compact interior cylinders the
functions converge in `H¹(dt dx)`. In the graph class the same holds for `e_pφ_j` and for `Tφ_j`.
-/

open Filter MeasureTheory Module Set Metric TopologicalSpace
open scoped ContDiff Topology ENNReal Curvature.Sobolev.Homogeneous
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open _root_.Curvature.Sobolev (Gradient)
open Restart.Completed (HomOne Square Energy Graph)
open Wave (dx)
open Wave.Normal

section Representatives

variable {a b : ℝ} (hab : a ≤ b) {θ : Ioc (0:ℝ) 1}

/-- Jointly Borel representatives of the fields of a path in `C(I;E₀)`. -/
structure EnergyFields (y : C(Icc a b, Energy)) (φ w : ℝ × Space → ℂ)
    (g : Fin 3 → ℝ × Space → ℂ) : Prop where
  position : Joint a b (energyPosition hab y) φ
  velocity : Joint a b (energyVelocity hab y) w
  gradient : ∀ i, Joint a b (energyGradient hab y i) (g i)

/-- Jointly Borel representatives of the fields of a path in `C(I;E_*)`. -/
structure GraphFields (y : C(Icc a b, Graph θ)) (φ w : ℝ × Space → ℂ)
    (g k : Fin 3 → ℝ × Space → ℂ) (h : Fin 3 → Fin 3 → ℝ × Space → ℂ) : Prop where
  position : Joint a b (graphPosition hab y) φ
  velocity : Joint a b (graphVelocity hab y) w
  gradient : ∀ i, Joint a b (graphGradient hab y i) (g i)
  velocityGradient : ∀ i, Joint a b (graphVelocityGradient hab y i) (k i)
  second : ∀ i j, Joint a b (graphSecond hab y i j) (h i j)

theorem energyGradient_curve (y : C(Icc a b, Energy)) (i : Fin 3) :
    LocalCurve a b (energyGradient hab y i) :=
  (gradient_curve ((WithLp.continuous_fst 1 HomOne (Square ℂ)).comp_continuousOn
    (clamp_continuous hab y)) i).1

theorem graphGradient_curve (y : C(Icc a b, Graph θ)) (i : Fin 3) :
    LocalCurve a b (graphGradient hab y i) :=
  (gradient_curve (Graph.position.continuous.comp_continuousOn (clamp_continuous hab y)) i).1

theorem graphVelocityGradient_curve (y : C(Icc a b, Graph θ)) (i : Fin 3) :
    LocalCurve a b (graphVelocityGradient hab y i) :=
  (gradient_curve (Graph.velocity.continuous.comp_continuousOn (clamp_continuous hab y)) i).1

theorem energy_fields (y : C(Icc a b, Energy)) : ∃ φ w g, EnergyFields hab y φ w g := by
  obtain ⟨φ,hφ⟩ := (energyPosition_curve hab y).joint
  obtain ⟨w,hw⟩ := (energyVelocity_curve hab y).joint
  choose g hg using fun i => (energyGradient_curve hab y i).joint
  exact ⟨φ,w,g,hφ,hw,hg⟩

theorem graph_fields (y : C(Icc a b, Graph θ)) : ∃ φ w g k h, GraphFields hab y φ w g k h := by
  obtain ⟨φ,hφ⟩ := (graphPosition_curve hab y).joint
  obtain ⟨w,hw⟩ := (graphVelocity_curve hab y).joint
  choose g hg using fun i => (graphGradient_curve hab y i).joint
  choose k hk using fun i => (graphVelocityGradient_curve hab y i).joint
  obtain ⟨H,hH⟩ := joint_square ((Graph.hessian.continuous.comp_continuousOn
    (clamp_continuous hab y)).aestronglyMeasurable (μ := volume) measurableSet_Icc)
  refine ⟨φ,w,g,k,fun i j z => H z i j,hφ,hw,hg,hk,fun i j => ⟨?_,?_⟩⟩
  · exact (measurable_pi_iff.mp ((PiLp.continuous_ofLp 2 fun _ : Fin 3 => ℂ).measurable.comp
      (measurable_pi_iff.mp ((PiLp.continuous_ofLp 2 fun _ : Fin 3 =>
        Gradient 3 ℂ).measurable.comp hH.measurable) i)) j)
  · filter_upwards [hH.slices] with t ht
    filter_upwards [ht] with x hx
    rw [hx]
    rfl

end Representatives

section Convergence

variable {a b Λ : ℝ} (N : NormalMetric a b Λ) {f : ℕ → ℝ × Space → ℂ}
  (h : ∀ j, StripField a b (f j)) {θ : Ioc (0:ℝ) 1}

section Energy

variable {y : C(Icc a b, Energy)} (hy : Tendsto (fun j => (h j).energyPath N) atTop (𝓝 y))
include hy

/-- Convergence of `(φ_j,∂_tφ_j,D_xφ_j)` in `C(I;L²(B))` for paths in `C(I;E₀)`. -/
theorem energy_uniform :
    UniformLimit a b (fun j t x => f j (t,x)) (energyPosition N.lt.le y) ∧
    UniformLimit a b (fun j t x => timeD a b (f j) (t,x))
      (fun t x => N.n (t,x) • energyVelocity N.lt.le y t x) ∧
    (∀ i, UniformLimit a b (fun j t x => dx (f j) i (t,x)) (energyGradient N.lt.le y i)) ∧
    UniformLimit a b (fun j t x => N.vel (f j) (t,x)) (energyVelocity N.lt.le y) := by
  obtain ⟨l₁,l₂,l₃⟩ := energy_limits N.lt.le hy
  have hv : UniformLimit a b (fun j t x => N.vel (f j) (t,x)) (energyVelocity N.lt.le y) :=
    l₂.congr (fun j t ht => energyVelocity_smooth N (h j) N.lt.le ht) fun _ _ => EventuallyEq.rfl
  refine ⟨l₁.congr (fun j t ht => energyPosition_smooth N (h j) N.lt.le ht)
    fun _ _ => EventuallyEq.rfl,?_,fun i => (l₃ i).congr
      (fun j t ht => energyGradient_smooth N (h j) N.lt.le i ht) fun _ _ => EventuallyEq.rfl,hv⟩
  exact (hv.smul N.smooth_n.continuousOn).congr (fun j t ht => .of_forall fun x =>
    (timeD_vel N (f := f j) (show (t,x) ∈ strip a b from ⟨ht,mem_univ x⟩)).symm)
      fun _ _ => EventuallyEq.rfl

/-- The fields of the limit path in `C(I;E₀)` are limits on the cylinders. -/
theorem energy_first_limits {φ w : ℝ × Space → ℂ} {g : Fin 3 → ℝ × Space → ℂ}
    (e : EnergyFields N.lt.le y φ w g) : FirstLimits N f φ w g := by
  obtain ⟨l₁,-,l₃,l₂⟩ := energy_uniform N h hy
  exact ⟨fun j => (h j).smooth,l₁.cylinder (fun j => (h j).smooth.continuousOn) e.position,
    l₂.cylinder (fun j => ((h j).vel N).smooth.continuousOn) e.velocity,
    fun i => (l₃ i).cylinder (fun j => ((h j).dx i).smooth.continuousOn) (e.gradient i)⟩

end Energy

section Graph

variable {y : C(Icc a b, Graph θ)} (hy : Tendsto (fun j => (h j).graphPath N θ) atTop (𝓝 y))
include hy

/-- Convergence of `(φ_j,∂_tφ_j,D_xφ_j)`, and of `Tφ_j` and its spatial derivatives, in
`C(I;L²(B))` for paths in `C(I;E_*)`. -/
theorem graph_uniform :
    UniformLimit a b (fun j t x => f j (t,x)) (graphPosition N.lt.le y) ∧
    UniformLimit a b (fun j t x => timeD a b (f j) (t,x))
      (fun t x => N.n (t,x) • graphVelocity N.lt.le y t x) ∧
    (∀ i, UniformLimit a b (fun j t x => dx (f j) i (t,x)) (graphGradient N.lt.le y i)) ∧
    UniformLimit a b (fun j t x => N.vel (f j) (t,x)) (graphVelocity N.lt.le y) ∧
    ∀ i, UniformLimit a b (fun j t x => dx (N.vel (f j)) i (t,x))
      (graphVelocityGradient N.lt.le y i) := by
  have hv : UniformLimit a b (fun j t x => N.vel (f j) (t,x)) (graphVelocity N.lt.le y) :=
    (graph_velocity_limit N.lt.le hy).congr
      (fun j t ht => graphVelocity_smooth N (h j) N.lt.le θ ht) fun _ _ => EventuallyEq.rfl
  refine ⟨(graph_position_limit N.lt.le hy).congr
    (fun j t ht => graphPosition_smooth N (h j) N.lt.le θ ht) fun _ _ => EventuallyEq.rfl,?_,
    fun i => (graph_gradient_limit N.lt.le hy i).congr
      (fun j t ht => graphGradient_smooth N (h j) N.lt.le θ i ht) fun _ _ => EventuallyEq.rfl,hv,
    fun i => (graph_velocityGradient_limit N.lt.le hy i).congr
      (fun j t ht => graphVelocityGradient_smooth N (h j) N.lt.le θ i ht)
        fun _ _ => EventuallyEq.rfl⟩
  exact (hv.smul N.smooth_n.continuousOn).congr (fun j t ht => .of_forall fun x =>
    (timeD_vel N (f := f j) (show (t,x) ∈ strip a b from ⟨ht,mem_univ x⟩)).symm)
      fun _ _ => EventuallyEq.rfl

omit hy in
theorem graphSecond_smooth (j : ℕ) (i k : Fin 3) {t : ℝ} (ht : t ∈ Icc a b) :
    graphSecond N.lt.le ((h j).graphPath N θ) i k t =ᵐ[volume]
      fun x => dx (dx (f j) k) i (t,x) := by
  have h₁ : graphSecond N.lt.le ((h j).graphPath N θ) i k t =
      fun x => (h j).hessian ⟨t,ht⟩ x i k := by
    funext x
    rw [graphSecond,clamp_mem N.lt.le ht,StripField.graphPath,StripField.graph_hessian]
  rw [h₁]
  filter_upwards [(Restart.Completed.secondArray_mem ((h j).slice ⟨t,ht⟩)).coeFn_toLp] with x hx
  change Restart.Completed.testHessian ((h j).slice ⟨t,ht⟩) x i k = _
  rw [Restart.Completed.testHessian,hx]
  change fderiv ℝ (fun y => fderiv ℝ ((h j).slice ⟨t,ht⟩) y (_root_.Curvature.Sobolev.axis k)) x
    (_root_.Curvature.Sobolev.axis i) = _
  rw [funext fun y => (h j).fderiv_slice ⟨t,ht⟩ y k]
  exact ((h j).dx k).fderiv_slice ⟨t,ht⟩ x i

/-- The fields of the limit path in `C(I;E_*)` are limits on the cylinders. -/
theorem graph_second_limits {F : ℕ → HomForcing a b} {F₀ : HomForcing a b}
    (hF : ∀ j, ∀ᵐ t ∂stripTime a b, (fun x => N.wave (f j) (t,x)) =ᵐ[volume] (F j t).value)
    (l : Tendsto F atTop (𝓝 F₀)) {φ w F' : ℝ × Space → ℂ} {g k : Fin 3 → ℝ × Space → ℂ}
    {H : Fin 3 → Fin 3 → ℝ × Space → ℂ} (e : GraphFields N.lt.le y φ w g k H)
    (e' : Joint a b (fun t => (F₀ t).value) F') : SecondLimits N f φ w F' g k H := by
  obtain ⟨l₁,-,l₃,l₂,l₄⟩ := graph_uniform N h hy
  refine ⟨⟨fun j => (h j).smooth,l₁.cylinder (fun j => (h j).smooth.continuousOn) e.position,
    l₂.cylinder (fun j => ((h j).vel N).smooth.continuousOn) e.velocity,
    fun i => (l₃ i).cylinder (fun j => ((h j).dx i).smooth.continuousOn) (e.gradient i)⟩,
    fun i => (l₄ i).cylinder (fun j => (((h j).vel N).dx i).smooth.continuousOn)
      (e.velocityGradient i),fun i m => ?_,
    hom_cylinder l (fun j => ((h j).wave N).smooth.continuousOn) hF e'⟩
  exact ((graph_second_limit N.lt.le hy i m).congr
    (fun j t ht => graphSecond_smooth N h j i m ht) fun _ _ => EventuallyEq.rfl).cylinder
      (fun j => (((h j).dx m).dx i).smooth.continuousOn) (e.second i m)

end Graph
end Convergence
end Curvature.ProductSlab
