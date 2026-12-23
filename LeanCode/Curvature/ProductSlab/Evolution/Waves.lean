import Curvature.ProductSlab.Completed.WaveBounds
import Curvature.ProductSlab.Evolution.Paths
import Curvature.ProductSlab.Impulse.StripLinear

/-!
# The linear spaces of waves with zero source

For `st:restart:completed-wave:evolution` (3). Linear combinations of waves solve the equation with
the combined sources. The waves with zero source in `C(I;E₀)` and in `C(I;E_*)` form linear spaces.
Existence for every value at every time and the estimates of the completed waves show that a wave
is determined by its value at one time, with the constants of the coordinate norms.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal LineDeriv Topology Curvature.Sobolev.Homogeneous
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Restart.Completed (Energy Graph)
open Wave.Normal

section Tools

/-- A nonempty set of vectors which contains `u + c•v` with u and v is a linear space. -/
def combinationSpace {V : Type*} [AddCommGroup V] [Module ℂ V] (s : Set V) (h₀ : s.Nonempty)
    (h : ∀ u ∈ s, ∀ v ∈ s, ∀ c : ℂ, u + c • v ∈ s) : Submodule ℂ V where
  carrier := s
  add_mem' {u v} hu hv := by
    have h₁ := h u hu v hv 1
    rwa [one_smul] at h₁
  zero_mem' := by
    obtain ⟨u,hu⟩ := h₀
    have h₁ := h u hu u hu (-1)
    rwa [neg_one_smul,add_neg_cancel] at h₁
  smul_mem' c u hu := by
    have h₁ := h u hu u hu (c - 1)
    rwa [sub_smul,one_smul,add_sub_cancel] at h₁

theorem zero_combination {V : Type*} [AddCommGroup V] [Module ℂ V] (c : ℂ) :
    (0 : V) + c • (0 : V) = 0 := by rw [smul_zero,add_zero]

theorem norm_le_of_enorm {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    {x : X} {y : Y} {C : ℝ} (hC : 0 ≤ C) (h : ‖x‖ₑ ≤ ENNReal.ofReal C * ‖y‖ₑ) :
    ‖x‖ ≤ C * ‖y‖ := by
  rwa [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul hC,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (norm_nonneg _))] at h

end Tools

section Linear

variable {a b Λ : ℝ} {N : NormalMetric a b Λ}

/-- A linear combination of representatives represents the linear combination of the classes. -/
theorem class_combine {p : ℝ≥0∞} (f g : Lp ℂ p (volume : Measure Space)) (c : ℂ) :
    (f : Space → ℂ) + c • (g : Space → ℂ) =ᵐ[volume] (f + c • g : Lp ℂ p volume) :=
  ((Lp.coeFn_add f (c • g)).trans ((EventuallyEq.refl _ _).add (Lp.coeFn_smul c g))).symm

/-- A linear combination of two solutions solves the equation with the combined source. -/
theorem WaveEquation.combine {φ φ' φ₀ W W' W₀ F F' F₀ : ℝ → Space → ℂ} (h : WaveEquation N φ W F)
    (h' : WaveEquation N φ' W' F') (c : ℂ) (hφ : LocalCurve a b φ) (hφ' : LocalCurve a b φ')
    (hW : LocalCurve a b W) (hW' : LocalCurve a b W') (hF : SourceCurve a b F)
    (hF' : SourceCurve a b F') (e₁ : ∀ t, φ t + c • φ' t =ᵐ[volume] φ₀ t)
    (e₂ : ∀ t, W t + c • W' t =ᵐ[volume] W₀ t)
    (e₃ : ∀ᵐ t ∂stripTime a b, F t + c • F' t =ᵐ[volume] F₀ t) : WaveEquation N φ₀ W₀ F₀ := by
  have s₁ := Impulse.Source.smul c hφ'.source
  have s₂ := Impulse.Source.add hφ.source s₁.1
  have n₁ := (hW.smul N.smooth_n.continuousOn).source
  have n₂ := Impulse.Source.smul c (hW'.smul N.smooth_n.continuousOn).source
  have n₃ := Impulse.Source.add n₁ n₂.1
  have f₁ := Impulse.Source.smul c hF'
  have f₂ := Impulse.Source.add hF f₁.1
  have h₀ : stripDist a b φ₀ = stripDist a b φ + c • stripDist a b φ' := by
    rw [← s₁.2,← s₂.2]
    exact (Impulse.strip_congr_source s₂.1 (.of_forall e₁)).symm
  constructor
  · rw [h₀,Impulse.deriv_add,Impulse.deriv_csmul,h.time,h'.time,← n₂.2,← n₃.2]
    refine Impulse.strip_congr_source n₃.1 (.of_forall fun t => ?_)
    filter_upwards [e₂ t] with x hx
    rw [← hx]
    simp only [Pi.add_apply,Pi.smul_apply,smul_add,smul_comm c]
  · rw [h₀,Impulse.box_add,Impulse.box_csmul,h.box,h'.box,← f₁.2,← f₂.2]
    exact Impulse.strip_congr_source f₂.1 e₃

/-- Linear combinations of waves in `C(I;E₀)`. -/
theorem energy_combine {y y' : C(Icc a b, Energy)} {F F' : SumForcing a b}
    (h : WaveEquation N (energyPosition N.lt.le y) (energyVelocity N.lt.le y) fun t => F t)
    (h' : WaveEquation N (energyPosition N.lt.le y') (energyVelocity N.lt.le y') fun t => F' t)
    (c : ℂ) : WaveEquation N (energyPosition N.lt.le (y + c • y'))
      (energyVelocity N.lt.le (y + c • y')) fun t => (F + c • F') t := by
  refine h.combine h' c (energyPosition_curve _ y) (energyPosition_curve _ y')
    (energyVelocity_curve _ y) (energyVelocity_curve _ y') (sum_source F) (sum_source F')
    (fun t => class_combine _ _ c) (fun t => class_combine _ _ c) ?_
  filter_upwards [Lp.coeFn_add F (c • F'),Lp.coeFn_smul c F'] with t h₁ h₂
  rw [h₁,Pi.add_apply,h₂]
  exact class_combine _ _ c

/-- Linear combinations of waves in `C(I;E₀)` with zero source. -/
theorem energy_combine_zero {y y' : C(Icc a b, Energy)}
    (h : WaveEquation N (energyPosition N.lt.le y) (energyVelocity N.lt.le y)
      fun t => (0 : SumForcing a b) t)
    (h' : WaveEquation N (energyPosition N.lt.le y') (energyVelocity N.lt.le y')
      fun t => (0 : SumForcing a b) t) (c : ℂ) :
    WaveEquation N (energyPosition N.lt.le (y + c • y')) (energyVelocity N.lt.le (y + c • y'))
      fun t => (0 : SumForcing a b) t := by
  have h₁ := energy_combine h h' c
  have h₂ : (0 : SumForcing a b) + c • (0 : SumForcing a b) = 0 := zero_combination c
  rwa [h₂] at h₁

/-- Linear combinations of waves in `C(I;E_*)`. -/
theorem graph_combine {θ : Ioc (0:ℝ) 1} {y y' : C(Icc a b, Graph θ)} {F F' : HomForcing a b}
    (h : WaveEquation N (graphPosition N.lt.le y) (graphVelocity N.lt.le y) fun t => (F t).value)
    (h' : WaveEquation N (graphPosition N.lt.le y') (graphVelocity N.lt.le y')
      fun t => (F' t).value) (c : ℂ) :
    WaveEquation N (graphPosition N.lt.le (y + c • y')) (graphVelocity N.lt.le (y + c • y'))
      fun t => ((F + c • F') t).value := by
  have e (T : Graph θ →L[ℂ] Restart.Completed.HomOne) (u v : Graph θ) :
      ((T u).value : Space → ℂ) + c • ((T v).value : Space → ℂ) =ᵐ[volume]
        (T (u + c • v)).value := by
    rw [map_add,map_smul]
    exact class_combine _ _ c
  refine h.combine h' c (graphPosition_curve _ y) (graphPosition_curve _ y')
    (graphVelocity_curve _ y) (graphVelocity_curve _ y') (hom_source F) (hom_source F')
    (fun t => e Graph.position _ _) (fun t => e Graph.velocity _ _) ?_
  filter_upwards [Lp.coeFn_add F (c • F'),Lp.coeFn_smul c F'] with t h₁ h₂
  rw [h₁,Pi.add_apply,h₂]
  exact class_combine _ _ c

/-- Linear combinations of waves in `C(I;E_*)` with zero source. -/
theorem graph_combine_zero {θ : Ioc (0:ℝ) 1} {y y' : C(Icc a b, Graph θ)}
    (h : WaveEquation N (graphPosition N.lt.le y) (graphVelocity N.lt.le y)
      fun t => ((0 : HomForcing a b) t).value)
    (h' : WaveEquation N (graphPosition N.lt.le y') (graphVelocity N.lt.le y')
      fun t => ((0 : HomForcing a b) t).value) (c : ℂ) :
    WaveEquation N (graphPosition N.lt.le (y + c • y')) (graphVelocity N.lt.le (y + c • y'))
      fun t => ((0 : HomForcing a b) t).value := by
  have h₁ := graph_combine h h' c
  have h₂ : (0 : HomForcing a b) + c • (0 : HomForcing a b) = 0 := zero_combination c
  rwa [h₂] at h₁

/-- A curve of null classes has the distribution 0. -/
theorem strip_null {u : ℝ → Space → ℂ} (h : ∀ᵐ t ∂stripTime a b, u t =ᵐ[volume] 0) :
    stripDist a b u = 0 := by
  have h₁ := Impulse.Source.smul 0 (sum_source (0 : SumForcing a b))
  refine (Impulse.strip_congr_source h₁.1 ?_).symm.trans (h₁.2.trans
    (DFunLike.ext _ _ fun ψ => zero_smul ℂ (stripDist a b _ ψ)))
  filter_upwards [h] with t ht
  exact (EventuallyEq.of_eq (zero_smul ℂ _)).trans ht.symm

/-- The zero sources of the two classes have the distribution 0. -/
theorem zero_sources : stripDist a b (fun t => (0 : SumForcing a b) t) = 0 ∧
    stripDist a b (fun t => ((0 : HomForcing a b) t).value) = 0 := by
  constructor
  · refine strip_null ?_
    filter_upwards [Lp.coeFn_zero (Restart.Completed.Square ℂ) 1 (stripTime a b)] with t ht
    rw [ht]
    exact Lp.coeFn_zero _ _ _
  · refine strip_null ?_
    filter_upwards [Lp.coeFn_zero Restart.Completed.HomOne 2 (stripTime a b)] with t ht
    rw [ht]
    exact Lp.coeFn_zero _ _ _

end Linear

section Spaces

variable {S : ℝ} {D : Data S} {W : Window S} {Λ K ε M η : ℝ} (hc : CommonChart D W Λ K ε M η)

/-- The waves in `C(I;E₀)` with zero source. -/
def CommonChart.energyWaves : Submodule ℂ C(Icc W.a W.b, Energy) :=
  combinationSpace {y | WaveEquation hc.cut.normal (energyPosition W.lt.le y)
      (energyVelocity W.lt.le y) fun t => (0 : SumForcing W.a W.b) t}
    (let ⟨y,h,_⟩ := hc.energy_wave ⟨W.a,left_mem_Icc.mpr W.lt.le⟩ 0 0; ⟨y,h.2⟩)
    fun _ h _ h' c => energy_combine_zero (N := hc.cut.normal) h h' c

/-- The waves in `C(I;E_*)` with zero source. -/
def CommonChart.graphWaves : Submodule ℂ C(Icc W.a W.b, Graph (chartWeight η)) :=
  combinationSpace {y | WaveEquation hc.cut.normal (graphPosition W.lt.le y)
      (graphVelocity W.lt.le y) fun t => ((0 : HomForcing W.a W.b) t).value}
    (let ⟨y,h,_⟩ := hc.graph_wave ⟨W.a,left_mem_Icc.mpr W.lt.le⟩ 0 0; ⟨y,h.2⟩)
    fun _ h _ h' c => graph_combine_zero (N := hc.cut.normal) h h' c

include hc

theorem CommonChart.energyFactor_nonneg : 0 ≤ energyFactor Λ K :=
  mul_nonneg (zero_le_one.trans (one_le_chartConstant hc.cut.one_le))
    (Real.rpow_nonneg (zero_le_one.trans hc.cut.one_le_lam) _)

theorem CommonChart.graphFactor_nonneg : 0 ≤ graphFactor D W Λ K :=
  mul_nonneg (mul_nonneg zero_le_three (zero_le_one.trans (one_le_chartConstant hc.cut.one_le)))
    (sq_nonneg _)

/-- A wave in `C(I;E₀)` with zero source is determined by its value at any time, and it is bounded
by this value with the factor `CΛ^{5/2}`. -/
theorem CommonChart.energy_determined : Determined hc.energyWaves (energyFactor Λ K) where
  nonneg := hc.energyFactor_nonneg
  attained s z := by
    obtain ⟨y,⟨hy,h⟩,-⟩ := hc.energy_wave s 0 z
    exact ⟨y,h,hy⟩
  bound y h s := by
    have h₁ := hc.energy_norms s (le_self_add.trans (hc.energy_wave_bound h s))
    rw [enorm_zero,add_zero] at h₁
    exact norm_le_of_enorm hc.energyFactor_nonneg h₁

/-- A wave in `C(I;E_*)` with zero source is determined by its value at any time, and it is bounded
by this value with the factor `3C(C_Λ(1+L))²`. -/
theorem CommonChart.graph_determined : Determined hc.graphWaves (graphFactor D W Λ K) where
  nonneg := hc.graphFactor_nonneg
  attained s z := by
    obtain ⟨y,⟨hy,h⟩,-⟩ := hc.graph_wave s 0 z
    exact ⟨y,h,hy⟩
  bound y h s := by
    have h₁ := hc.graph_norms s (hc.graph_weighted h s hc.weight_ge (chartWeight η).2.2).1
    rw [enorm_zero,mul_zero,add_zero] at h₁
    exact norm_le_of_enorm hc.graphFactor_nonneg h₁

end Spaces

end Curvature.ProductSlab
