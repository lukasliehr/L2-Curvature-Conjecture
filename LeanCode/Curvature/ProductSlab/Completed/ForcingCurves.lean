import Curvature.ProductSlab.Completion
import Curvature.ProductSlab.Completed.WaveLimit

/-!
# Sources and paths as curves with local convergence

For `st:fd160-1:path-limit`. Sources in `L¹(I;L²)` and in `L²(I;Ḣ¹)` are curves in `L¹(I;L²(B))`
for every ball B, and convergence of the sources gives local convergence of the curves. Uniform
convergence of paths in the completed spaces gives convergence in `C(I;L²(B))` of the positions,
the velocities and the position gradients.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology Curvature.Sobolev.Homogeneous
noncomputable section

namespace Curvature.ProductSlab

open Angular (Space)
open Restart.Completed (HomOne Square Energy Graph gradientL gradientL_apply entry entry_ae)

variable {a b : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

section Forcing

theorem forcing_bound {r : ℝ} (T : X →L[ℂ] Lp ℂ 2 ((volume : Measure Space).restrict (ball 0 r)))
    {G : ℝ → X} {u : ℝ → Space → ℂ}
    (hu : ∀ᵐ t ∂stripTime a b, u t =ᵐ[volume.restrict (ball 0 r)] T (G t)) :
    cylinderNorm a b r u ≤ ‖T‖ₑ * ∫⁻ t in Icc a b, ‖G t‖ₑ := by
  rw [← lintegral_const_mul' _ _ enorm_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hu] with t ht
  rw [eLpNorm_congr_ae ht,← Lp.enorm_def]
  exact T.le_opENorm _

theorem square_time {G : HomForcing a b} : ∫⁻ t in Icc a b, ‖G t‖ₑ ≤
    ‖G‖ₑ * volume (Icc a b) ^ (1/2:ℝ) := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two
    (Lp.aestronglyMeasurable G)
  rw [eLpNorm_one_eq_lintegral_enorm,Measure.restrict_apply_univ,← Lp.enorm_def] at h
  refine h.trans_eq ?_
  norm_num

theorem sum_time {G : SumForcing a b} : ∫⁻ t in Icc a b, ‖G t‖ₑ = ‖G‖ₑ := by
  rw [Lp.enorm_def,eLpNorm_one_eq_lintegral_enorm]

theorem interval_power : volume (Icc a b) ^ (1/2:ℝ) ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_Icc_lt_top.ne

theorem sum_norm (G : SumForcing a b) (r : ℝ) : cylinderNorm a b r (fun t => G t) ≤
    ‖squareLocal (ball (0 : Space) r)‖ₑ * ‖G‖ₑ := by
  rw [← sum_time]
  exact forcing_bound (squareLocal (ball 0 r)) (.of_forall fun t => (squareLocal_ae (G t)).symm)

theorem hom_norm (G : HomForcing a b) (r : ℝ) : cylinderNorm a b r (fun t => (G t).value) ≤
    ‖homLocal (ball (0 : Space) r)‖ₑ * (‖G‖ₑ * volume (Icc a b) ^ (1/2:ℝ)) :=
  (forcing_bound (homLocal (ball 0 r)) (.of_forall fun t => (homLocal_ae (G t)).symm)).trans
    (mul_le_mul_right square_time _)

theorem sum_source (F : SumForcing a b) : SourceCurve a b fun t => F t :=
  ⟨joint_square (Lp.aestronglyMeasurable F),fun r =>
    (sum_norm F r).trans_lt (ENNReal.mul_lt_top enorm_lt_top enorm_lt_top)⟩

theorem hom_source (F : HomForcing a b) : SourceCurve a b fun t => (F t).value :=
  ⟨joint_value (Lp.aestronglyMeasurable F),fun r => (hom_norm F r).trans_lt
    (ENNReal.mul_lt_top enorm_lt_top (ENNReal.mul_lt_top enorm_lt_top interval_power.lt_top))⟩

theorem sum_sub (F G : SumForcing a b) :
    ∀ᵐ t ∂stripTime a b, (F - G) t =ᵐ[volume] fun x => F t x - G t x := by
  filter_upwards [Lp.coeFn_sub F G] with t ht
  rw [ht]
  exact Lp.coeFn_sub (F t) (G t)

theorem hom_sub (F G : HomForcing a b) :
    ∀ᵐ t ∂stripTime a b, ((F - G) t).value =ᵐ[volume] fun x => (F t).value x - (G t).value x := by
  filter_upwards [Lp.coeFn_sub F G] with t ht
  rw [ht,Pi.sub_apply,value_sub]
  exact Lp.coeFn_sub (F t).value (G t).value

theorem sum_limit {F : ℕ → SumForcing a b} {F₀ : SumForcing a b} (h : Tendsto F atTop (𝓝 F₀)) :
    LocalLimit a b (fun j t => F j t) fun t => F₀ t := fun r => by
  have h₀ : Tendsto (fun j => ‖F j - F₀‖ₑ) atTop (𝓝 0) := tendsto_iff_enorm_sub_tendsto_zero.mp h
  have h₁ := ENNReal.Tendsto.const_mul (a := ‖squareLocal (ball (0 : Space) r)‖ₑ) h₀
    (.inr enorm_ne_top)
  rw [mul_zero] at h₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁ (fun _ => zero_le)
    fun j => ?_
  exact (cylinderNorm_congr (sum_sub (F j) F₀) r).symm.trans_le (sum_norm (F j - F₀) r)

theorem hom_limit {F : ℕ → HomForcing a b} {F₀ : HomForcing a b} (h : Tendsto F atTop (𝓝 F₀)) :
    LocalLimit a b (fun j t => (F j t).value) fun t => (F₀ t).value := fun r => by
  have h₀ : Tendsto (fun j => ‖F j - F₀‖ₑ) atTop (𝓝 0) := tendsto_iff_enorm_sub_tendsto_zero.mp h
  have h₁ := ENNReal.Tendsto.const_mul (a := ‖homLocal (ball (0 : Space) r)‖ₑ)
    (ENNReal.Tendsto.mul_const (b := volume (Icc a b) ^ (1/2:ℝ)) h₀ (.inr interval_power))
      (.inr enorm_ne_top)
  rw [zero_mul,mul_zero] at h₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁ (fun _ => zero_le)
    fun j => ?_
  exact (cylinderNorm_congr (hom_sub (F j) F₀) r).symm.trans_le (hom_norm (F j - F₀) r)

end Forcing

section Paths

/-- Uniform convergence of paths gives uniform convergence of the images in `L²(B)`. -/
theorem path_limit {z : ℕ → C(Icc a b, X)} {z₀ : C(Icc a b, X)} (h : Tendsto z atTop (𝓝 z₀))
    (T : ∀ r : ℝ, X →L[ℂ] Lp ℂ 2 ((volume : Measure Space).restrict (ball 0 r)))
    {u : ℕ → ℝ → Space → ℂ} {v : ℝ → Space → ℂ}
    (hu : ∀ j r (t : Icc a b), u j t =ᵐ[volume.restrict (ball 0 r)] T r (z j t))
    (hv : ∀ r (t : Icc a b), v t =ᵐ[volume.restrict (ball 0 r)] T r (z₀ t)) :
    UniformLimit a b u v := fun r => by
  have h₁ := ENNReal.Tendsto.const_mul (a := ‖T r‖ₑ)
    (tendsto_iff_enorm_sub_tendsto_zero.mp h) (.inr enorm_ne_top)
  rw [mul_zero] at h₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁ (fun _ => zero_le)
    fun j => iSup_le fun t => ?_
  have h₂ : (fun x => u j t x - v t x) =ᵐ[volume.restrict (ball 0 r)] T r (z j t - z₀ t) := by
    rw [map_sub]
    filter_upwards [hu j r t,hv r t,Lp.coeFn_sub (T r (z j t)) (T r (z₀ t))] with x e₁ e₂ e₃
    rw [e₁,e₂,e₃]
    rfl
  rw [eLpNorm_congr_ae h₂,← Lp.enorm_def]
  refine (T r).le_opENorm _ |>.trans (mul_le_mul_right ?_ _)
  rw [← ofReal_norm,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((z j - z₀).norm_coe_le_norm t)

/-- The entries of the position gradient on a ball. -/
def gradientLocal (i : Fin 3) (r : ℝ) :
    HomOne →L[ℂ] Lp ℂ 2 ((volume : Measure Space).restrict (ball 0 r)) :=
  (squareLocal (ball 0 r)).comp ((entry ℂ i).comp gradientL.toContinuousLinearMap)

theorem gradientLocal_ae (i : Fin 3) (r : ℝ) (u : HomOne) :
    (fun x => u.gradient x i) =ᵐ[volume.restrict (ball 0 r)] gradientLocal i r u := by
  have h := ae_restrict_of_ae (s := ball (0 : Space) r) (entry_ae i (gradientL u))
  refine EventuallyEq.trans ?_ (squareLocal_ae (entry ℂ i (gradientL u))).symm
  filter_upwards [h] with x hx
  rw [hx,gradientL_apply]

section Classes

variable (hab : a ≤ b)

/-- Positions of a path in `E₀`, extended by the end values. -/
def energyPosition (z : C(Icc a b, Energy)) (t : ℝ) : Space → ℂ := (z (projIcc a b hab t)).fst.value

/-- Velocities of a path in `E₀`. -/
def energyVelocity (z : C(Icc a b, Energy)) (t : ℝ) : Space → ℂ := (z (projIcc a b hab t)).snd

/-- Position gradients of a path in `E₀`. -/
def energyGradient (z : C(Icc a b, Energy)) (i : Fin 3) (t : ℝ) (x : Space) : ℂ :=
  (z (projIcc a b hab t)).fst.gradient x i

variable {η : Ioc (0:ℝ) 1}

/-- Positions of a path in `E_*`. -/
def graphPosition (z : C(Icc a b, Graph η)) (t : ℝ) : Space → ℂ :=
  (z (projIcc a b hab t)).position.value

/-- Velocities of a path in `E_*`. -/
def graphVelocity (z : C(Icc a b, Graph η)) (t : ℝ) : Space → ℂ :=
  (z (projIcc a b hab t)).velocity.value

/-- Position gradients of a path in `E_*`. -/
def graphGradient (z : C(Icc a b, Graph η)) (i : Fin 3) (t : ℝ) (x : Space) : ℂ :=
  (z (projIcc a b hab t)).position.gradient x i

/-- Velocity gradients of a path in `E_*`. -/
def graphVelocityGradient (z : C(Icc a b, Graph η)) (i : Fin 3) (t : ℝ) (x : Space) : ℂ :=
  (z (projIcc a b hab t)).velocity.gradient x i

/-- Second partials `∂_i∂_jφ` of a path in `E_*`. -/
def graphSecond (z : C(Icc a b, Graph η)) (i j : Fin 3) (t : ℝ) (x : Space) : ℂ :=
  (z (projIcc a b hab t)).hessian x i j

theorem energy_cauchy (z : C(Icc a b, Energy)) :
    CauchyPath a b η (energyPosition hab z) (energyVelocity hab z) :=
  .energy z (fun t => by rw [energyPosition,projIcc_val])
    fun t => by rw [energyVelocity,projIcc_val]

theorem graph_cauchy (z : C(Icc a b, Graph η)) :
    CauchyPath a b η (graphPosition hab z) (graphVelocity hab z) :=
  .graph z (fun t => by rw [graphPosition,projIcc_val])
    fun t => by rw [graphVelocity,projIcc_val]

theorem energy_limits {z : ℕ → C(Icc a b, Energy)} {z₀ : C(Icc a b, Energy)}
    (h : Tendsto z atTop (𝓝 z₀)) :
    UniformLimit a b (fun j => energyPosition hab (z j)) (energyPosition hab z₀) ∧
    UniformLimit a b (fun j => energyVelocity hab (z j)) (energyVelocity hab z₀) ∧
    ∀ i, UniformLimit a b (fun j => energyGradient hab (z j) i) (energyGradient hab z₀ i) := by
  let P : Energy →L[ℂ] HomOne := WithLp.fstL 1 ℂ HomOne (Square ℂ)
  let V : Energy →L[ℂ] Square ℂ := WithLp.sndL 1 ℂ HomOne (Square ℂ)
  refine ⟨path_limit h (fun r => (homLocal (ball 0 r)).comp P) (fun j r t => ?_) fun r t => ?_,
    path_limit h (fun r => (squareLocal (ball 0 r)).comp V) (fun j r t => ?_) fun r t => ?_,
    fun i => path_limit h (fun r => (gradientLocal i r).comp P) (fun j r t => ?_) fun r t => ?_⟩
  · rw [energyPosition,projIcc_val]
    exact (homLocal_ae _).symm
  · rw [energyPosition,projIcc_val]
    exact (homLocal_ae _).symm
  · rw [energyVelocity,projIcc_val]
    exact (squareLocal_ae _).symm
  · rw [energyVelocity,projIcc_val]
    exact (squareLocal_ae _).symm
  · unfold energyGradient
    rw [projIcc_val]
    exact gradientLocal_ae i r _
  · unfold energyGradient
    rw [projIcc_val]
    exact gradientLocal_ae i r _

/-- The entries of the Hessian array on a ball. -/
def hessianLocal (i j : Fin 3) (r : ℝ) :
    Graph η →L[ℂ] Lp ℂ 2 ((volume : Measure Space).restrict (ball 0 r)) :=
  (squareLocal (ball 0 r)).comp ((entry ℂ j).comp ((entry _ i).comp Graph.hessian))

theorem hessianLocal_ae (i j : Fin 3) (r : ℝ) (u : Graph η) :
    (fun x => u.hessian x i j) =ᵐ[volume.restrict (ball 0 r)] hessianLocal i j r u := by
  refine EventuallyEq.trans ?_ (squareLocal_ae _).symm
  filter_upwards [ae_restrict_of_ae (s := ball (0 : Space) r) (entry_ae i u.hessian),
    ae_restrict_of_ae (s := ball (0 : Space) r) (entry_ae j (entry _ i u.hessian))] with x h₁ h₂
  rw [← h₁]
  exact h₂.symm

variable {z : ℕ → C(Icc a b, Graph η)} {z₀ : C(Icc a b, Graph η)} (h : Tendsto z atTop (𝓝 z₀))
include h

theorem graph_position_limit :
    UniformLimit a b (fun j => graphPosition hab (z j)) (graphPosition hab z₀) := by
  refine path_limit h (fun r => (homLocal (ball 0 r)).comp Graph.position) (fun j r t => ?_)
    fun r t => ?_
  · rw [graphPosition,projIcc_val,ContinuousLinearMap.comp_apply]
    exact (homLocal_ae (z j t).position).symm
  · rw [graphPosition,projIcc_val,ContinuousLinearMap.comp_apply]
    exact (homLocal_ae (z₀ t).position).symm

theorem graph_velocity_limit :
    UniformLimit a b (fun j => graphVelocity hab (z j)) (graphVelocity hab z₀) := by
  refine path_limit h (fun r => (homLocal (ball 0 r)).comp Graph.velocity) (fun j r t => ?_)
    fun r t => ?_
  · rw [graphVelocity,projIcc_val,ContinuousLinearMap.comp_apply]
    exact (homLocal_ae (z j t).velocity).symm
  · rw [graphVelocity,projIcc_val,ContinuousLinearMap.comp_apply]
    exact (homLocal_ae (z₀ t).velocity).symm

theorem graph_gradient_limit (i : Fin 3) :
    UniformLimit a b (fun j => graphGradient hab (z j) i) (graphGradient hab z₀ i) := by
  refine path_limit h (fun r => (gradientLocal i r).comp Graph.position) (fun j r t => ?_)
    fun r t => ?_
  · unfold graphGradient
    rw [projIcc_val,ContinuousLinearMap.comp_apply]
    exact gradientLocal_ae i r (z j t).position
  · unfold graphGradient
    rw [projIcc_val,ContinuousLinearMap.comp_apply]
    exact gradientLocal_ae i r (z₀ t).position

theorem graph_velocityGradient_limit (i : Fin 3) :
    UniformLimit a b (fun j => graphVelocityGradient hab (z j) i)
      (graphVelocityGradient hab z₀ i) := by
  refine path_limit h (fun r => (gradientLocal i r).comp Graph.velocity) (fun j r t => ?_)
    fun r t => ?_
  · unfold graphVelocityGradient
    rw [projIcc_val,ContinuousLinearMap.comp_apply]
    exact gradientLocal_ae i r (z j t).velocity
  · unfold graphVelocityGradient
    rw [projIcc_val,ContinuousLinearMap.comp_apply]
    exact gradientLocal_ae i r (z₀ t).velocity

theorem graph_second_limit (i k : Fin 3) :
    UniformLimit a b (fun j => graphSecond hab (z j) i k) (graphSecond hab z₀ i k) := by
  refine path_limit h (hessianLocal i k) (fun j r t => ?_) fun r t => ?_
  · unfold graphSecond
    rw [projIcc_val]
    exact hessianLocal_ae i k r (z j t)
  · unfold graphSecond
    rw [projIcc_val]
    exact hessianLocal_ae i k r (z₀ t)

end Classes
end Paths
end Curvature.ProductSlab
