import Curvature.ProductSlab.Completed.WaveBridge
import Curvature.ProductSlab.Completed.Curves
import Curvature.Restart.Completed.Spaces.Path
import Curvature.Restart.Completed.Spaces.Density

/-!
# Cauchy paths of smooth fields with bounded support

For `st:fd160-1:path-limit`. A strip field is a complex function, smooth on the closed strip and
supported in one fixed ball. All of its derivatives are strip fields. Its slices are compact smooth
functions and move continuously in `L²`, in the homogeneous space and with their Hessians, so a pair
of strip fields is a continuous path in both completed spaces.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology Curvature.Sobolev.Homogeneous
noncomputable section

namespace Curvature.ProductSlab

open Angular (Space)
open Restart.Completed (HomOne Square Hessians Energy Graph gradientL gradientL_apply testClass
  testClass_value testClass_gradient testSquare test_square testHessian secondArray secondArray_mem
  test_isHessian energyTest graphTest)
open _root_.Curvature.Sobolev (axis Gradient classicalGradient)
open _root_.Curvature.Sobolev.Homogeneous (DotH1 Test)
open Wave (dx)
open Wave.Normal

variable {a b Λ : ℝ} {f f' w w' : ℝ × Space → ℂ}

/-- A complex function which is smooth on the closed strip and supported in one fixed ball. -/
structure StripField (a b : ℝ) (f : ℝ × Space → ℂ) : Prop where
  lt : a < b
  smooth : ContDiffOn ℝ ∞ f (strip a b)
  support : ∃ R : ℝ, ∀ t ∈ Icc a b, ∀ x, R < ‖x‖ → f (t,x) = 0

theorem strip_univ : strip a b = part a b (univ : Set (ℝ × Space)) :=
  (inter_univ _).symm

/-- Slices of a continuous field with bounded support move continuously in `L²`. -/
theorem continuous_slices {E : Type*} [NormedAddCommGroup E] {g : ℝ × Space → E}
    (hg : ContinuousOn g (strip a b)) (hR : ∃ R : ℝ, ∀ t ∈ Icc a b, ∀ x, R < ‖x‖ → g (t,x) = 0)
    {u : Icc a b → Lp E 2 (volume : Measure Space)} (hu : ∀ t : Icc a b, u t =ᵐ[volume]
      fun x => g (t,x)) : Continuous u := by
  obtain ⟨R,hR⟩ := hR
  refine continuous_iff_continuousAt.mpr fun t₀ =>
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr ?_
  have h₁ := slices_tendsto (I := Icc a b) (isCompact_closedBall (0 : Space) R)
    (hg.mono (prod_mono_right (subset_univ _))) t₀.2
  have h₂ : Tendsto (fun t : Icc a b => (t:ℝ)) (𝓝 t₀) (𝓝[Icc a b] t₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,.of_forall fun t => t.2⟩
  refine (h₁.comp h₂).congr fun t => ?_
  have h₃ : (Function.support fun x => g (t,x) - g (t₀,x)) ⊆ Metric.closedBall (0 : Space) R := by
    intro x hx
    by_contra h
    rw [mem_closedBall_zero_iff,not_le] at h
    exact hx (by simp only [hR t t.2 x h,hR t₀ t₀.2 x h,sub_zero])
  rw [Function.comp_apply,eLpNorm_restrict_eq_of_support_subset h₃]
  exact (eLpNorm_congr_ae ((hu t).sub (hu t₀))).symm

namespace StripField

section Calculus

theorem sub (h : StripField a b f) (h' : StripField a b f') :
    StripField a b fun p => f p - f' p := by
  obtain ⟨R,hR⟩ := h.support
  obtain ⟨R',hR'⟩ := h'.support
  refine ⟨h.lt,h.smooth.sub h'.smooth,max R R',fun t ht x hx => ?_⟩
  rw [hR t ht x ((le_max_left _ _).trans_lt hx),hR' t ht x ((le_max_right _ _).trans_lt hx),
    sub_zero]

theorem smul (h : StripField a b f) {c : ℝ × Space → ℝ} (hc : ContDiffOn ℝ ∞ c (strip a b)) :
    StripField a b fun p => c p • f p := by
  obtain ⟨R,hR⟩ := h.support
  exact ⟨h.lt,hc.smul h.smooth,R,fun t ht x hx => by rw [hR t ht x hx,smul_zero]⟩

variable (h : StripField a b f)
include h

theorem smooth_part : ContDiffOn ℝ ∞ f (part a b univ) := strip_univ (a := a) (b := b) ▸ h.smooth

theorem differentiable_part : DifferentiableOn ℝ f (part a b univ) :=
  h.smooth_part.differentiableOn (by simp)

/-- Off the support ball the field agrees with zero near every point. -/
theorem off : ∃ R : ℝ, ∀ t ∈ Icc a b, ∀ x, R < ‖x‖ →
    (t,x) ∈ part a b {p : ℝ × Space | R < ‖p.2‖} ∧
      EqOn f (fun _ => 0) (part a b {p : ℝ × Space | R < ‖p.2‖}) := by
  obtain ⟨R,hR⟩ := h.support
  exact ⟨R,fun t ht x hx => ⟨⟨⟨ht,mem_univ _⟩,hx⟩,fun p hp => hR p.1 hp.1.1 p.2 hp.2⟩⟩

theorem timeD : StripField a b (timeD a b f) := by
  obtain ⟨R,hR⟩ := h.off
  refine ⟨h.lt,strip_univ (a := a) (b := b) ▸ smooth_timeD h.lt isOpen_univ h.smooth_part,R,
    fun t ht x hx => ?_⟩
  obtain ⟨h₁,h₂⟩ := hR t ht x hx
  rw [timeD_congr (isOpen_lt continuous_const continuous_snd.norm) h₁ h₂]
  exact congrFun (derivWithin_const (Icc a b) (0:ℂ)) t

theorem dx (i : Fin 3) : StripField a b (dx f i) := by
  obtain ⟨R,hR⟩ := h.off
  refine ⟨h.lt,strip_univ (a := a) (b := b) ▸ smooth_dx h.lt isOpen_univ h.smooth_part i,R,
    fun t ht x hx => ?_⟩
  obtain ⟨h₁,h₂⟩ := hR t ht x hx
  rw [dx_congr (isOpen_lt continuous_const continuous_snd.norm) h₁ h₂]
  change deriv (fun _ : ℝ => (0:ℂ)) 0 = 0
  exact deriv_const _ _

theorem vel (N : NormalMetric a b Λ) : StripField a b (N.vel f) :=
  h.timeD.smul (N.smooth_n.inv fun _ hp => (N.n_pos hp).ne')

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ × Space → ℂ}
    (hF : ∀ i ∈ s, StripField a b (F i)) : StripField a b fun p => ∑ i ∈ s, F i p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨h.lt,contDiffOn_const,0,fun _ _ _ _ => rfl⟩
  | insert i s hi ih =>
    obtain ⟨-,s₁,R₁,h₁⟩ := hF i (Finset.mem_insert_self i s)
    obtain ⟨-,s₂,R₂,h₂⟩ := ih fun j hj => hF j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    refine ⟨h.lt,s₁.add s₂,max R₁ R₂,fun t ht x hx => ?_⟩
    rw [h₁ t ht x ((le_max_left _ _).trans_lt hx),h₂ t ht x ((le_max_right _ _).trans_lt hx),
      add_zero]

theorem wave (N : NormalMetric a b Λ) : StripField a b (N.wave f) := by
  have h₁ (i : Fin 3) : StripField a b (Wave.dx (fun q => ∑ j, N.h q i j • Wave.dx f j q) i) :=
    (h.sum _ fun j _ => (h.dx j).smul (N.smooth_h i j)).dx i
  exact ((h.sum _ fun i _ => h₁ i).sub (h.timeD.smul N.smooth_μ).timeD).smul
    (N.smooth_ρ.inv fun _ hp => (N.ρ_pos hp).ne')

end Calculus

section Slices

variable (h : StripField a b f)

include h in
theorem slice_smooth {t : ℝ} (ht : t ∈ Icc a b) : ContDiff ℝ ∞ fun y => f (t,y) :=
  Restart.Completed.slice_smooth (f := fun t x => f (t,x)) h.smooth ht

/-- The slice at a time of the interval, as a compact smooth function. -/
def slice (t : Icc a b) : Test ℂ :=
  ⟨fun x => f (t,x),h.slice_smooth t.2,by
    obtain ⟨R,hR⟩ := h.support
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) R)
      fun x hx => ?_
    by_contra h'
    rw [mem_closedBall_zero_iff,not_le] at h'
    exact hx (hR t t.2 x h'),subset_univ _⟩

theorem slice_apply (t : Icc a b) (x : Space) : h.slice t x = f (t,x) := rfl

theorem fderiv_slice (t : Icc a b) (x : Space) (i : Fin 3) :
    fderiv ℝ (h.slice t) x (axis i) = Wave.dx f i (t,x) :=
  (dx_slice ((h.slice_smooth t.2).differentiable (by simp) x) i).symm

/-- The path of squares of a strip field. -/
def square : C(Icc a b, Square ℂ) :=
  ⟨fun t => testSquare (h.slice t),continuous_slices h.smooth.continuousOn h.support fun t =>
    (test_square (h.slice t)).coeFn_toLp⟩

/-- The path of positions of a strip field. -/
def position : C(Icc a b, HomOne) := by
  refine ⟨fun t => testClass (h.slice t),?_⟩
  have hc : Continuous fun t : Icc a b => gradientL (testClass (h.slice t)) := by
    refine continuous_slices (g := fun p => WithLp.toLp 2 fun i => Wave.dx f i p)
      ((PiLp.continuous_toLp 2 fun _ : Fin 3 => ℂ).comp_continuousOn
        (continuousOn_pi.mpr fun i => (h.dx i).smooth.continuousOn)) ?_ fun t => ?_
    · choose R hR using fun i => (h.dx i).support
      refine ⟨∑ i, |R i|,fun t ht x hx => PiLp.ext fun i => hR i t ht x ?_⟩
      exact ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |R i|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i))).trans_lt hx
    · rw [gradientL_apply]
      filter_upwards [testClass_gradient (h.slice t)] with x hx
      rw [hx]
      exact PiLp.ext fun i => h.fderiv_slice t x i
  exact gradientL.isometry.isUniformInducing.isInducing.continuous_iff.mpr hc

/-- The path of Hessian arrays of a strip field. -/
def hessian : C(Icc a b, Hessians) := by
  refine ⟨fun t => testHessian (h.slice t),?_⟩
  refine continuous_slices (g := fun p => WithLp.toLp 2 fun i => WithLp.toLp 2 fun j =>
    Wave.dx (Wave.dx f j) i p)
    ((PiLp.continuous_toLp 2 fun _ : Fin 3 => Gradient 3 ℂ).comp_continuousOn
      (continuousOn_pi.mpr fun i => (PiLp.continuous_toLp 2 fun _ : Fin 3 => ℂ).comp_continuousOn
        (continuousOn_pi.mpr fun j => ((h.dx j).dx i).smooth.continuousOn))) ?_ fun t => ?_
  · choose R hR using fun (z : Fin 3 × Fin 3) => ((h.dx z.2).dx z.1).support
    refine ⟨∑ z, |R z|,fun t ht x hx => PiLp.ext fun i => PiLp.ext fun j => hR (i,j) t ht x ?_⟩
    exact ((le_abs_self _).trans (Finset.single_le_sum (f := fun z => |R z|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ (i,j)))).trans_lt hx
  · filter_upwards [(secondArray_mem (h.slice t)).coeFn_toLp] with x hx
    rw [testHessian,hx]
    refine PiLp.ext fun i => PiLp.ext fun j => ?_
    change fderiv ℝ (fun y => fderiv ℝ (h.slice t) y (axis j)) x (axis i) = _
    rw [funext fun y => h.fderiv_slice t y j]
    exact (h.dx j).fderiv_slice t x i

variable (h' : StripField a b w)

/-- The path in `E₀` of a pair of strip fields. -/
def energy : C(Icc a b, Energy) :=
  ⟨fun t => energyTest (h.slice t,h'.slice t),(WithLp.prod_continuous_toLp 1 HomOne (Square ℂ)).comp
    (h.position.continuous.prodMk h'.square.continuous)⟩

/-- The path in `E_*` of a pair of strip fields. -/
def graph (η : Ioc (0:ℝ) 1) : C(Icc a b, Graph η) := by
  refine ⟨fun t => graphTest η (h.slice t,h'.slice t),continuous_induced_rng.mpr ?_⟩
  exact (WithLp.prod_continuous_toLp 1 Hessians (WithLp 1 (HomOne × HomOne))).comp
    (h.hessian.continuous.prodMk ((WithLp.prod_continuous_toLp 1 HomOne HomOne).comp
      (h'.position.continuous.prodMk (h.position.continuous.const_smul ((η:ℝ):ℂ)))))

variable (η : Ioc (0:ℝ) 1) (t : Icc a b)

theorem graph_position : Graph.position (h.graph h' η t) = h.position t :=
  Graph.position_mk _ _ _ (test_isHessian _)

theorem graph_velocity : Graph.velocity (h.graph h' η t) = h'.position t := rfl

theorem graph_hessian : Graph.hessian (h.graph h' η t) = h.hessian t := rfl

theorem position_value : (h.position t).value =ᵐ[volume] fun x => f (t,x) :=
  testClass_value (h.slice t)

theorem position_gradient (i : Fin 3) :
    (fun x => (h.position t).gradient x i) =ᵐ[volume] fun x => Wave.dx f i (t,x) := by
  filter_upwards [testClass_gradient (h.slice t)] with x hx
  change (testClass (h.slice t)).gradient x i = _
  rw [hx]
  exact h.fderiv_slice t x i

theorem square_apply : h.square t =ᵐ[volume] fun x => f (t,x) :=
  (test_square (h.slice t)).coeFn_toLp

end Slices

section Difference

variable (h₁ : StripField a b f) (h₂ : StripField a b f') (k₁ : StripField a b w)
  (k₂ : StripField a b w') (t : Icc a b)

theorem position_sub : (h₁.sub h₂).position t = h₁.position t - h₂.position t := by
  refine Subtype.ext (?_ : ((h₁.sub h₂).position t).value = _)
  change _ = (h₁.position t).value - (h₂.position t).value
  refine Lp.ext ((testClass_value _).trans (EventuallyEq.trans ?_ (Lp.coeFn_sub _ _).symm))
  filter_upwards [testClass_value (h₁.slice t),testClass_value (h₂.slice t)] with x e₁ e₂
  change _ = (testClass (h₁.slice t)).value x - (testClass (h₂.slice t)).value x
  rw [e₁,e₂]
  rfl

theorem square_sub : (h₁.sub h₂).square t = h₁.square t - h₂.square t := by
  refine Lp.ext ((test_square _).coeFn_toLp.trans (EventuallyEq.trans ?_ (Lp.coeFn_sub _ _).symm))
  filter_upwards [(test_square (h₁.slice t)).coeFn_toLp,
    (test_square (h₂.slice t)).coeFn_toLp] with x e₁ e₂
  change _ = (testSquare (h₁.slice t)) x - (testSquare (h₂.slice t)) x
  rw [testSquare,testSquare,e₁,e₂]
  rfl

theorem energy_sub : (h₁.sub h₂).energy (k₁.sub k₂) = h₁.energy k₁ - h₂.energy k₂ := by
  refine ContinuousMap.ext fun t => ?_
  exact congrArg (WithLp.toLp 1) (Prod.ext (position_sub h₁ h₂ t) (square_sub k₁ k₂ t))

theorem graph_sub (η : Ioc (0:ℝ) 1) :
    (h₁.sub h₂).graph (k₁.sub k₂) η = h₁.graph k₁ η - h₂.graph k₂ η := by
  refine ContinuousMap.ext fun t => Graph.ext ?_ ?_
  · rw [ContinuousMap.sub_apply,map_sub,graph_position,graph_position,graph_position]
    exact position_sub h₁ h₂ t
  · rw [ContinuousMap.sub_apply,map_sub]
    exact position_sub k₁ k₂ t

end Difference

end StripField
end Curvature.ProductSlab
