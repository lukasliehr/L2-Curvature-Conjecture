import Curvature.ProductSlab.Completed.PathBounds

/-!
# Limits of the paths of smooth waves

For `st:fd160-1:path-limit`, the paths, the equation and the first local limits. The difference of
two smooth waves is a smooth wave with the difference of the sources, so the compact estimates make
the paths Cauchy in `C(I;E₀)` or `C(I;E_*)`. The limit has the limiting data and solves the limiting
wave equation. The fields and their first partials converge in `C(I;L²(B))` for each ball B.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Topology ENNReal Curvature.Sobolev.Homogeneous
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Optical.NormalizedPhase.Interval
open Restart.Completed (HomOne Square Energy Graph energyTest graphTest)
open Wave.Normal

section Smooth

variable {a b Λ : ℝ} {f f' w w' : ℝ × Space → ℂ}

theorem UniformLimit.congr {u u' : ℕ → ℝ → Space → ℂ} {v v' : ℝ → Space → ℂ}
    (h : UniformLimit a b u v) (hu : ∀ j, ∀ t ∈ Icc a b, u j t =ᵐ[volume] u' j t)
    (hv : ∀ t ∈ Icc a b, v t =ᵐ[volume] v' t) : UniformLimit a b u' v' := by
  refine fun r => (h r).congr fun j => iSup_congr fun t => eLpNorm_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (hu j t t.2),ae_restrict_of_ae (hv t t.2)] with x h₁ h₂
  rw [h₁,h₂]

namespace StripField

theorem slice_congr (h : StripField a b f) (h' : StripField a b f') (he : EqOn f f' (strip a b))
    (t : Icc a b) : h.slice t = h'.slice t :=
  DFunLike.ext _ _ fun x => he (show ((t:ℝ),x) ∈ strip a b from ⟨t.2,mem_univ _⟩)

theorem energy_congr (h : StripField a b f) (h' : StripField a b f') (k : StripField a b w)
    (k' : StripField a b w') (hf : EqOn f f' (strip a b)) (hw : EqOn w w' (strip a b)) :
    h.energy k = h'.energy k' := by
  refine ContinuousMap.ext fun t => ?_
  change energyTest (h.slice t,k.slice t) = energyTest (h'.slice t,k'.slice t)
  rw [h.slice_congr h' hf t,k.slice_congr k' hw t]

theorem graph_congr (h : StripField a b f) (h' : StripField a b f') (k : StripField a b w)
    (k' : StripField a b w') (hf : EqOn f f' (strip a b)) (hw : EqOn w w' (strip a b))
    (θ : Ioc (0:ℝ) 1) : h.graph k θ = h'.graph k' θ := by
  refine ContinuousMap.ext fun t => ?_
  change graphTest θ (h.slice t,k.slice t) = graphTest θ (h'.slice t,k'.slice t)
  rw [h.slice_congr h' hf t,k.slice_congr k' hw t]

variable (N : NormalMetric a b Λ)

theorem strip_part {p : ℝ × Space} (hp : p ∈ strip a b) :
    p ∈ part a b (univ : Set (ℝ × Space)) := ⟨hp,mem_univ _⟩

theorem vel_sub (h : StripField a b f) (h' : StripField a b f') :
    EqOn (N.vel fun p => f p - f' p) (fun p => N.vel f p - N.vel f' p) (strip a b) := by
  intro p hp
  change (N.n p)⁻¹ • Wave.Normal.timeD a b (fun p => f p - f' p) p =
    (N.n p)⁻¹ • Wave.Normal.timeD a b f p - (N.n p)⁻¹ • Wave.Normal.timeD a b f' p
  rw [timeD_sub N.lt isOpen_univ h.differentiable_part h'.differentiable_part (strip_part hp),
    smul_sub]

theorem energyPath_sub (h : StripField a b f) (h' : StripField a b f') :
    (h.sub h').energyPath N = h.energyPath N - h'.energyPath N :=
  ((h.sub h').energy_congr (h.sub h') _ ((h.vel N).sub (h'.vel N)) (fun _ _ => rfl)
    (vel_sub N h h')).trans (energy_sub h h' (h.vel N) (h'.vel N))

theorem graphPath_sub (h : StripField a b f) (h' : StripField a b f') (θ : Ioc (0:ℝ) 1) :
    (h.sub h').graphPath N θ = h.graphPath N θ - h'.graphPath N θ :=
  ((h.sub h').graph_congr (h.sub h') _ ((h.vel N).sub (h'.vel N)) (fun _ _ => rfl)
    (vel_sub N h h') θ).trans (graph_sub h h' (h.vel N) (h'.vel N) θ)

theorem wave_sub (h : StripField a b f) (h' : StripField a b f') :
    EqOn (N.wave fun p => f p - f' p) (fun p => N.wave f p - N.wave f' p) (strip a b) :=
  fun _ hp => N.wave_sub isOpen_univ h.smooth_part h'.smooth_part (strip_part hp)

theorem sum_difference (h : StripField a b f) (h' : StripField a b f') {F F' : SumForcing a b}
    (hF : ∀ᵐ t ∂stripTime a b, (fun x => N.wave f (t,x)) =ᵐ[volume] F t)
    (hF' : ∀ᵐ t ∂stripTime a b, (fun x => N.wave f' (t,x)) =ᵐ[volume] F' t) :
    ∀ᵐ t ∂stripTime a b,
      (fun x => N.wave (fun p => f p - f' p) (t,x)) =ᵐ[volume] (F - F') t := by
  filter_upwards [hF,hF',sum_sub F F',ae_restrict_mem measurableSet_Icc] with t h₁ h₂ h₃ ht
  filter_upwards [h₁,h₂,h₃] with x e₁ e₂ e₃
  rw [e₃,← e₁,← e₂]
  exact wave_sub N h h' (show (t,x) ∈ strip a b from ⟨ht,mem_univ _⟩)

theorem hom_difference (h : StripField a b f) (h' : StripField a b f') {F F' : HomForcing a b}
    (hF : ∀ᵐ t ∂stripTime a b, (fun x => N.wave f (t,x)) =ᵐ[volume] (F t).value)
    (hF' : ∀ᵐ t ∂stripTime a b, (fun x => N.wave f' (t,x)) =ᵐ[volume] (F' t).value) :
    ∀ᵐ t ∂stripTime a b,
      (fun x => N.wave (fun p => f p - f' p) (t,x)) =ᵐ[volume] ((F - F') t).value := by
  filter_upwards [hF,hF',hom_sub F F',ae_restrict_mem measurableSet_Icc] with t h₁ h₂ h₃ ht
  filter_upwards [h₁,h₂,h₃] with x e₁ e₂ e₃
  rw [e₃,← e₁,← e₂]
  exact wave_sub N h h' (show (t,x) ∈ strip a b from ⟨ht,mem_univ _⟩)

end StripField

section Classes

variable (N : NormalMetric a b Λ) (h : StripField a b f) (hab : a ≤ b)

theorem clamp_mem {t : ℝ} (ht : t ∈ Icc a b) : projIcc a b hab t = ⟨t,ht⟩ := projIcc_of_mem hab ht

theorem energyPosition_smooth {t : ℝ} (ht : t ∈ Icc a b) :
    energyPosition hab (h.energyPath N) t =ᵐ[volume] fun x => f (t,x) := by
  rw [energyPosition,clamp_mem hab ht]
  exact h.position_value ⟨t,ht⟩

theorem energyVelocity_smooth {t : ℝ} (ht : t ∈ Icc a b) :
    energyVelocity hab (h.energyPath N) t =ᵐ[volume] fun x => N.vel f (t,x) := by
  rw [energyVelocity,clamp_mem hab ht]
  exact (h.vel N).square_apply ⟨t,ht⟩

theorem energyGradient_smooth (i : Fin 3) {t : ℝ} (ht : t ∈ Icc a b) :
    energyGradient hab (h.energyPath N) i t =ᵐ[volume] fun x => Wave.dx f i (t,x) := by
  have h₁ : energyGradient hab (h.energyPath N) i t =
      fun x => ((h.energyPath N) ⟨t,ht⟩).fst.gradient x i := by
    funext x
    rw [energyGradient,clamp_mem hab ht]
  rw [h₁]
  exact h.position_gradient ⟨t,ht⟩ i

variable (θ : Ioc (0:ℝ) 1)

theorem graphPosition_smooth {t : ℝ} (ht : t ∈ Icc a b) :
    graphPosition hab (h.graphPath N θ) t =ᵐ[volume] fun x => f (t,x) := by
  rw [graphPosition,clamp_mem hab ht,StripField.graphPath,h.graph_position]
  exact h.position_value ⟨t,ht⟩

theorem graphVelocity_smooth {t : ℝ} (ht : t ∈ Icc a b) :
    graphVelocity hab (h.graphPath N θ) t =ᵐ[volume] fun x => N.vel f (t,x) := by
  rw [graphVelocity,clamp_mem hab ht,StripField.graphPath,h.graph_velocity]
  exact (h.vel N).position_value ⟨t,ht⟩

theorem graphGradient_smooth (i : Fin 3) {t : ℝ} (ht : t ∈ Icc a b) :
    graphGradient hab (h.graphPath N θ) i t =ᵐ[volume] fun x => Wave.dx f i (t,x) := by
  have h₁ : graphGradient hab (h.graphPath N θ) i t =
      fun x => (h.position ⟨t,ht⟩).gradient x i := by
    funext x
    rw [graphGradient,clamp_mem hab ht,StripField.graphPath,h.graph_position]
  rw [h₁]
  exact h.position_gradient ⟨t,ht⟩ i

theorem graphVelocityGradient_smooth (i : Fin 3) {t : ℝ} (ht : t ∈ Icc a b) :
    graphVelocityGradient hab (h.graphPath N θ) i t =ᵐ[volume]
      fun x => Wave.dx (N.vel f) i (t,x) := by
  have h₁ : graphVelocityGradient hab (h.graphPath N θ) i t =
      fun x => ((h.vel N).position ⟨t,ht⟩).gradient x i := by
    funext x
    rw [graphVelocityGradient,clamp_mem hab ht,StripField.graphPath,h.graph_velocity]
  rw [h₁]
  exact (h.vel N).position_gradient ⟨t,ht⟩ i

include h in
/-- The classical equation of a smooth wave in the form of the limit theorem. -/
theorem smooth_equation {φ V F : ℝ → Space → ℂ}
    (hφ : ∀ t ∈ Icc a b, φ t =ᵐ[volume] fun x => f (t,x))
    (hV : ∀ t ∈ Icc a b, V t =ᵐ[volume] fun x => N.vel f (t,x))
    (hF : ∀ᵐ t ∂stripTime a b, (fun x => N.wave f (t,x)) =ᵐ[volume] F t) :
    WaveEquation N φ V F := by
  obtain ⟨h₁,h₂⟩ := smooth_waveCurve N h.smooth
  have e₁ : stripDist a b φ = stripDist a b fun t x => f (t,x) :=
    (strip_congr h₁.position fun t ht => (hφ t ht).symm).symm
  constructor
  · rw [e₁,h₁.time]
    refine strip_congr (h₁.velocity.smul N.smooth_n.continuousOn) fun t ht => ?_
    filter_upwards [hV t ht] with x hx
    rw [hx]
    rfl
  · rw [e₁,h₂]
    have hw : LocalCurve a b fun t x => N.wave f (t,x) :=
      LocalCurve.of_continuous (h.wave N).smooth.continuousOn
    obtain ⟨g,hg⟩ := hw.joint
    exact stripDist_congr hg (hw.locally hg) hF

end Classes

section Curves

variable (hab : a ≤ b)

theorem clamp_continuous {X : Type*} [TopologicalSpace X] (z : C(Icc a b, X)) :
    ContinuousOn (fun t => z (projIcc a b hab t)) (Icc a b) :=
  (z.continuous.comp continuous_projIcc).continuousOn

theorem energyPosition_curve (z : C(Icc a b, Energy)) : LocalCurve a b (energyPosition hab z) :=
  value_curve ((WithLp.continuous_fst 1 HomOne (Square ℂ)).comp_continuousOn
    (clamp_continuous hab z))

theorem energyVelocity_curve (z : C(Icc a b, Energy)) : LocalCurve a b (energyVelocity hab z) :=
  square_curve ((WithLp.continuous_snd 1 HomOne (Square ℂ)).comp_continuousOn
    (clamp_continuous hab z))

variable {θ : Ioc (0:ℝ) 1}

theorem graphPosition_curve (z : C(Icc a b, Graph θ)) : LocalCurve a b (graphPosition hab z) :=
  value_curve (Graph.position.continuous.comp_continuousOn (clamp_continuous hab z))

theorem graphVelocity_curve (z : C(Icc a b, Graph θ)) : LocalCurve a b (graphVelocity hab z) :=
  value_curve (Graph.velocity.continuous.comp_continuousOn (clamp_continuous hab z))

/-- The wave equation passes to limits of paths in `C(I;E₀)`. -/
theorem energy_equation_limit {N : NormalMetric a b Λ} {y : ℕ → C(Icc a b, Energy)}
    {y₀ : C(Icc a b, Energy)} (hy : Tendsto y atTop (𝓝 y₀)) {F : ℕ → ℝ → Space → ℂ}
    {F₀ : ℝ → Space → ℂ} (hF : ∀ j, SourceCurve a b (F j)) (hF₀ : SourceCurve a b F₀)
    (l : LocalLimit a b F F₀)
    (h : ∀ j, WaveEquation N (energyPosition hab (y j)) (energyVelocity hab (y j)) (F j)) :
    WaveEquation N (energyPosition hab y₀) (energyVelocity hab y₀) F₀ := by
  obtain ⟨l₁,l₂,-⟩ := energy_limits hab hy
  exact WaveEquation.limit h (fun j => (energyPosition_curve hab (y j)).source)
    (energyPosition_curve hab y₀).source (fun j => energyVelocity_curve hab (y j))
    (energyVelocity_curve hab y₀) hF hF₀ l₁.toLocal l₂.toLocal l

/-- The wave equation passes to limits of paths in `C(I;E_*)`. -/
theorem graph_equation_limit {N : NormalMetric a b Λ} {y : ℕ → C(Icc a b, Graph θ)}
    {y₀ : C(Icc a b, Graph θ)} (hy : Tendsto y atTop (𝓝 y₀)) {F : ℕ → ℝ → Space → ℂ}
    {F₀ : ℝ → Space → ℂ} (hF : ∀ j, SourceCurve a b (F j)) (hF₀ : SourceCurve a b F₀)
    (l : LocalLimit a b F F₀)
    (h : ∀ j, WaveEquation N (graphPosition hab (y j)) (graphVelocity hab (y j)) (F j)) :
    WaveEquation N (graphPosition hab y₀) (graphVelocity hab y₀) F₀ :=
  WaveEquation.limit h (fun j => (graphPosition_curve hab (y j)).source)
    (graphPosition_curve hab y₀).source (fun j => graphVelocity_curve hab (y j))
    (graphVelocity_curve hab y₀) hF hF₀ (graph_position_limit hab hy).toLocal
    (graph_velocity_limit hab hy).toLocal l

/-- The equation of the path of a smooth wave in `C(I;E₀)`. -/
theorem energyPath_equation (N : NormalMetric a b Λ) (h : StripField a b f) {F : ℝ → Space → ℂ}
    (hF : ∀ᵐ t ∂stripTime a b, (fun x => N.wave f (t,x)) =ᵐ[volume] F t) :
    WaveEquation N (energyPosition hab (h.energyPath N)) (energyVelocity hab (h.energyPath N)) F :=
  smooth_equation N h (fun _ ht => energyPosition_smooth N h hab ht)
    (fun _ ht => energyVelocity_smooth N h hab ht) hF

/-- The equation of the path of a smooth wave in `C(I;E_*)`. -/
theorem graphPath_equation (N : NormalMetric a b Λ) (h : StripField a b f) (θ : Ioc (0:ℝ) 1)
    {F : ℝ → Space → ℂ}
    (hF : ∀ᵐ t ∂stripTime a b, (fun x => N.wave f (t,x)) =ᵐ[volume] F t) :
    WaveEquation N (graphPosition hab (h.graphPath N θ)) (graphVelocity hab (h.graphPath N θ)) F :=
  smooth_equation N h (fun _ ht => graphPosition_smooth N h hab θ ht)
    (fun _ ht => graphVelocity_smooth N h hab θ ht) hF

end Curves

end Smooth

section Cauchy

variable {a b : ℝ} {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [CompleteSpace X]

/-- Paths controlled by their value at one time and by a source converge with these. -/
theorem paths_converge {u : ℕ → C(Icc a b, X)} {G : ℕ → Y} {G₀ : Y} {s : Icc a b} {z : X}
    {A B : ℝ≥0∞} (hA : A ≠ ⊤) (hB : B ≠ ⊤) (hz : Tendsto (fun j => u j s) atTop (𝓝 z))
    (hG : Tendsto G atTop (𝓝 G₀))
    (h : ∀ i j, ‖u i - u j‖ₑ ≤ A * (‖u i s - u j s‖ₑ + B * ‖G i - G j‖ₑ)) :
    ∃ y : C(Icc a b, X), Tendsto u atTop (𝓝 y) ∧ y s = z := by
  obtain ⟨y,hy⟩ := limit_of_differences
    (bounded_differences (G := fun p : ℕ × ℕ => ‖u p.1 - u p.2‖ₑ) hz hG hA hB fun p => h p.1 p.2)
  have hs := (continuous_eval_const (F := C(Icc a b, X)) s).tendsto y
  exact ⟨y,hy,tendsto_nhds_unique (hs.comp hy) hz⟩

end Cauchy

section Differences

variable {S : ℝ} {D : Data S} {W : Window S} {Λ K ε M η : ℝ} (hc : CommonChart D W Λ K ε M η)
  {f f' : ℝ × Space → ℂ} (h : StripField W.a W.b f) (h' : StripField W.a W.b f') (s : W.J)
include hc

theorem CommonChart.energy_difference {F F' : SumForcing W.a W.b}
    (hF : ∀ᵐ t ∂stripTime W.a W.b, (fun x => hc.cut.normal.wave f (t,x)) =ᵐ[volume] F t)
    (hF' : ∀ᵐ t ∂stripTime W.a W.b, (fun x => hc.cut.normal.wave f' (t,x)) =ᵐ[volume] F' t) :
    ‖h.energyPath hc.cut.normal - h'.energyPath hc.cut.normal‖ₑ ≤
      ENNReal.ofReal (energyFactor Λ K) *
        (‖h.energyPath hc.cut.normal s - h'.energyPath hc.cut.normal s‖ₑ + 1 * ‖F - F'‖ₑ) := by
  have h₁ := hc.energy_bound (h.sub h') (h.sum_difference hc.cut.normal h' hF hF') s
  rw [StripField.energyPath_sub] at h₁
  rw [one_mul]
  exact h₁

theorem CommonChart.graph_difference {F F' : HomForcing W.a W.b}
    (hF : ∀ᵐ t ∂stripTime W.a W.b, (fun x => hc.cut.normal.wave f (t,x)) =ᵐ[volume] (F t).value)
    (hF' : ∀ᵐ t ∂stripTime W.a W.b,
      (fun x => hc.cut.normal.wave f' (t,x)) =ᵐ[volume] (F' t).value) :
    ‖h.graphPath hc.cut.normal (chartWeight η) - h'.graphPath hc.cut.normal (chartWeight η)‖ₑ ≤
      ENNReal.ofReal (graphFactor D W Λ K) *
        (‖h.graphPath hc.cut.normal (chartWeight η) s -
          h'.graphPath hc.cut.normal (chartWeight η) s‖ₑ +
            ENNReal.ofReal (Λ ^ (5/4:ℝ)) * ‖F - F'‖ₑ) := by
  have h₁ := hc.graph_bound (h.sub h') (h.hom_difference hc.cut.normal h' hF hF') s
  rw [StripField.graphPath_sub] at h₁
  exact h₁

end Differences

section Limits

variable {S : ℝ} {D : Data S} {W : Window S} {Λ K ε M η : ℝ} (hc : CommonChart D W Λ K ε M η)
  {f : ℕ → ℝ × Space → ℂ} (h : ∀ j, StripField W.a W.b (f j)) (s : W.J)
include hc

/-- Smooth waves with converging data in `E₀` and converging sources in `L¹(I;L²)` have paths
converging in `C(I;E₀)` to a path with the limiting data and the limiting equation. -/
theorem CommonChart.energy_limit {F : ℕ → SumForcing W.a W.b} {F₀ : SumForcing W.a W.b}
    (hF : ∀ j, ∀ᵐ t ∂stripTime W.a W.b,
      (fun x => hc.cut.normal.wave (f j) (t,x)) =ᵐ[volume] F j t)
    (l : Tendsto F atTop (𝓝 F₀)) {z : Energy}
    (hz : Tendsto (fun j => (h j).energyPath hc.cut.normal s) atTop (𝓝 z)) :
    ∃ y : C(Icc W.a W.b, Energy),
      Tendsto (fun j => (h j).energyPath hc.cut.normal) atTop (𝓝 y) ∧ y s = z ∧
      WaveEquation hc.cut.normal (energyPosition W.lt.le y) (energyVelocity W.lt.le y)
        fun t => F₀ t := by
  obtain ⟨y,hy,h₁⟩ := paths_converge ENNReal.ofReal_ne_top ENNReal.one_ne_top hz l
    fun i j => hc.energy_difference (h i) (h j) s (hF i) (hF j)
  exact ⟨y,hy,h₁,energy_equation_limit W.lt.le hy (fun j => sum_source (F j)) (sum_source F₀)
    (sum_limit l) fun j => energyPath_equation W.lt.le hc.cut.normal (h j) (hF j)⟩

/-- Smooth waves with converging data in `E_*` and converging sources in `L²(I;Ḣ¹)` have paths
converging in `C(I;E_*)` to a path with the limiting data and the limiting equation. -/
theorem CommonChart.graph_limit {F : ℕ → HomForcing W.a W.b} {F₀ : HomForcing W.a W.b}
    (hF : ∀ j, ∀ᵐ t ∂stripTime W.a W.b,
      (fun x => hc.cut.normal.wave (f j) (t,x)) =ᵐ[volume] (F j t).value)
    (l : Tendsto F atTop (𝓝 F₀)) {z : Graph (chartWeight η)}
    (hz : Tendsto (fun j => (h j).graphPath hc.cut.normal (chartWeight η) s) atTop (𝓝 z)) :
    ∃ y : C(Icc W.a W.b, Graph (chartWeight η)),
      Tendsto (fun j => (h j).graphPath hc.cut.normal (chartWeight η)) atTop (𝓝 y) ∧ y s = z ∧
      WaveEquation hc.cut.normal (graphPosition W.lt.le y) (graphVelocity W.lt.le y)
        fun t => (F₀ t).value := by
  obtain ⟨y,hy,h₁⟩ := paths_converge ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hz l
    fun i j => hc.graph_difference (h i) (h j) s (hF i) (hF j)
  exact ⟨y,hy,h₁,graph_equation_limit W.lt.le hy (fun j => hom_source (F j)) (hom_source F₀)
    (hom_limit l) fun j => graphPath_equation W.lt.le hc.cut.normal (h j) _ (hF j)⟩

end Limits
end Curvature.ProductSlab
