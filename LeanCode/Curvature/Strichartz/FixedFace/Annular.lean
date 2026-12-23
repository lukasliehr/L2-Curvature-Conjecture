import Curvature.Restart.Completed.Spaces.Realizations
import Curvature.Strichartz.FixedFace.Chart
import Curvature.Strichartz.FixedFace.ClassicalPaths

/-!
# Exact energy of an annular half-wave

Proposition `st:strichartz-energy-bridge:completed-wave:annular`. Let U be smooth by local extension
on a window, with a pair in `Ḣ¹(dx) × L²(dx)` at one time and with `□U` in `L²(dV)`. Then `(U,TU)`
is the completed wave with this pair and the source `□U`, and it satisfies the first energy
estimate with the classical derivatives on the faces. If also `∇²U`, `dTU` at this time and `d□U`
are square integrable, `(U,TU)` is the completed wave in `E_*` and `d²U` satisfies the graph
estimate. The half-waves of the two signed phases with annular data are smooth, which gives the
proposition, including the inequalities (En1) and (En2) at this datum.
-/

open Filter MeasureTheory Module Set TopologicalSpace Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal Curvature.Sobolev.Homogeneous
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strichartz.FixedFace

open Angular (Space)
open Angular.Frequency (Sign)
open Optical.NormalizedPhase.Interval
open ProductSlab (Data Framed Window CommonChart chartConstant chartWeight stripTime SumForcing
  HomForcing WaveEquation energyPosition energyVelocity graphPosition graphVelocity energy_cauchy
  graph_cauchy energy_unique graph_unique classical_agreement herm gradLen)
open Restart.Completed (HomOne Square Energy Graph arr length length₂ leafVolume leafVolume_le sizeZ
  sizeOne sizeTwo)
open Restart.Completed.Annular (LocallyExtends)
open _root_.Curvature.Sobolev (Gradient axis hasWeakDeriv_of_contDiffOn)
open Wave.Normal (strip)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S : ℝ}

section Definitions

variable (D : Framed S) (W : Window S) (φ : W.J × Space → ℂ) (t : W.J)

/-- `D₁(t;φ,Tφ) = ‖dφ(t)‖₂ + ‖Tφ(t)‖₂` in `L²(dμ_t)`. -/
def energyOne : ℝ≥0∞ :=
  D.norm W 2 (spatialD (D.setting W) φ) t + D.norm W 2 (partialD (D.setting W) φ 0) t

/-- `D₂(t;φ,Tφ) = ‖∇²φ(t)‖₂ + ‖dTφ(t)‖₂` in `L²(dμ_t)`. -/
def energyTwo : ℝ≥0∞ :=
  D.norm W 2 (hessianD (D.setting W) φ) t +
    D.norm W 2 (spatialD (D.setting W) (partialD (D.setting W) φ 0)) t

end Definitions

section Lengths

variable {D : Framed S} {W : Window S} {F : Type*} [NormedAddCommGroup F] {G : W.J × Space → F}
  {u : W.J × Space → ℝ}

theorem norm_length (h : ∀ q, ‖G q‖ = u q) (t : W.J) : D.norm W 2 G t = D.norm W 2 u t :=
  (eLpNorm_norm _).symm.trans (congrArg (fun v => eLpNorm v 2 _) (funext fun x => h (t,x)))

theorem total_length (h : ∀ q, ‖G q‖ = u q) : D.total W 2 G = D.total W 2 u :=
  (eLpNorm_norm _).symm.trans (congrArg (fun v => eLpNorm v 2 _) (funext h))

variable {φ : W.J × Space → ℂ} (h : SmoothParts A φ) (t : W.J)
include h

theorem energyOne_eq : energyOne D W φ t = D.gradNorm W φ t + D.normalNorm W φ t :=
  congrArg₂ (· + ·) (norm_length (h.spatial_norm (D.setting W)) t)
    (norm_length (h.time_norm (D.setting W)) t)

theorem energyTwo_eq : energyTwo D W φ t = D.D₂ W φ t :=
  congrArg₂ (· + ·) (norm_length (h.hessian_norm (D.setting W)) t)
    (norm_length (h.spatial_time_norm (D.setting W)) t)

end Lengths

section Full

variable {D : Framed S} {W : Window S} {φ : W.J × Space → ℂ} (hφ : LocallyExtends A ∞ φ)
include hφ

theorem partialD_continuous (α : Fin 4) : Continuous (partialD (D.setting W) φ α) :=
  extends_continuous (smoothParts_iff.mp ((smoothParts_of hφ).derivative (D.setting W) α))

/-- The square sum of the four frame derivatives satisfies `‖∂φ(t)‖₂ ≤ D₁(t;φ,Tφ)`. -/
theorem full_energy (t : W.J) :
    D.norm W 2 (fullD (D.setting W) φ) t ≤ energyOne D W φ t := by
  have h₀ := partialD_continuous (D := D) hφ
  have h₁ : Continuous (spatialD (D.setting W) φ) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => h₀ i.succ)
  have ht : Continuous fun x : Space => ((t,x) : W.J × Space) := by fun_prop
  refine (eLpNorm_mono_real (f := fun x => fullD (D.setting W) φ (t,x))
    (g := fun x => ‖spatialD (D.setting W) φ (t,x)‖ + ‖partialD (D.setting W) φ 0 (t,x)‖)
    fun x => SmoothParts.full_le (D.setting W) (t,x) φ).trans ?_
  refine (eLpNorm_add_le (h₁.comp ht).norm.aestronglyMeasurable
    ((h₀ 0).comp ht).norm.aestronglyMeasurable (by norm_num)).trans_eq ?_
  exact congrArg₂ (· + ·) (eLpNorm_norm _) (eLpNorm_norm _)

end Full

section Smooth

variable {D : Data S} {W : Window S} {Λ K ε M η : ℝ}

/-- The pair `(U,TU)` is the solution in `C(I;E₀)` of `∂_tφ = nW`, `□φ = P` in distributions, where
the source path P has the slices of `□U`. Solutions are determined by their pair at one time. -/
structure FirstSolution (hc : CommonChart D W Λ K ε M η) (U : W.J × Space → ℂ)
    (P : SumForcing W.a W.b) (y : C(Icc W.a W.b, Energy)) : Prop where
  source : ∀ᵐ t : W.J ∂W.dt, (P t : Space → ℂ) =ᵐ[volume] fun x => boxD (D.setting W) U (t,x)
  equation : WaveEquation hc.cut.normal (energyPosition W.lt.le y) (energyVelocity W.lt.le y)
    fun t => P t
  position : ∀ t : W.J, ((y t).fst.value : Space → ℂ) =ᵐ[volume] fun x => U (t,x)
  velocity : ∀ t : W.J, ((y t).snd : Space → ℂ) =ᵐ[volume]
    fun x => partialD (D.setting W) U 0 (t,x)
  unique : ∀ (s : W.J) (y' : C(Icc W.a W.b, Energy)), y' s = y s → WaveEquation hc.cut.normal
    (energyPosition W.lt.le y') (energyVelocity W.lt.le y') (fun t => P t) → y' = y

/-- The pair `(U,TU)` is the solution in `C(I;E_*)` of `∂_tφ = nW`, `□φ = P` in distributions, where
the source path P in `L²(I;Ḣ¹(dx))` has the slices of `□U` and of its coordinate gradient. Solutions
are determined by their pair at one time. -/
structure SecondSolution (hc : CommonChart D W Λ K ε M η) (U : W.J × Space → ℂ)
    (P : HomForcing W.a W.b) (y : C(Icc W.a W.b, Graph (chartWeight η))) : Prop where
  source : ∀ᵐ t : W.J ∂W.dt,
    ((P t).value : Space → ℂ) =ᵐ[volume] (fun x => boxD (D.setting W) U (t,x)) ∧
      ((P t).gradient : Space → Gradient 3 ℂ) =ᵐ[volume]
        fun x => arr (fderiv ℝ (fun y => boxD (D.setting W) U (t,y)) x)
  equation : WaveEquation hc.cut.normal (graphPosition W.lt.le y) (graphVelocity W.lt.le y)
    fun t => (P t).value
  position : ∀ t : W.J, ((Graph.position (y t)).value : Space → ℂ) =ᵐ[volume] fun x => U (t,x)
  velocity : ∀ t : W.J, ((Graph.velocity (y t)).value : Space → ℂ) =ᵐ[volume]
    fun x => partialD (D.setting W) U 0 (t,x)
  unique : ∀ (s : W.J) (y' : C(Icc W.a W.b, Graph (chartWeight η))), y' s = y s →
    WaveEquation hc.cut.normal (graphPosition W.lt.le y') (graphVelocity W.lt.le y')
      (fun t => (P t).value) → y' = y

/-- A property of almost every time of the window as a property on the real line. -/
theorem window_ae {p : ℝ → Prop} (h : ∀ᵐ t : W.J ∂W.dt, p t) : ∀ᵐ t ∂stripTime W.a W.b, p t := by
  have he := (measurePreserving_subtype_coe (μa := (volume : Measure ℝ))
    (s := Icc W.a W.b) measurableSet_Icc).map_eq
  rw [stripTime,← he]
  exact (MeasurableEmbedding.subtype_coe measurableSet_Icc).ae_map_iff.mpr h

variable (hc : CommonChart D W Λ K ε M η) {U : W.J × Space → ℂ} (hU : LocallyExtends A ∞ U)
  (s : W.J) (hv : ∃ v : HomOne, (v.value : Space → ℂ) =ᵐ[volume] fun x => U (s,x))
  (hw : MemLp (fun x => partialD (D.setting W) U 0 (s,x)) 2 volume)
  (hF : MemLp (boxD (D.setting W) U) 2 (D.vol W))
include hU hv hw hF

/-- Item 1 for a smooth function on the window. -/
theorem first_solution : (∃ P y, FirstSolution hc U P y) ∧
    (⨆ t, energyOne D.toFramed W U t) + D.firstFaces W U ≤
      ENNReal.ofReal (chartConstant K) * (energyOne D.toFramed W U s +
        ENNReal.ofReal √(2 * (W.b - W.a)) * D.total W 2 (boxD (D.setting W) U)) := by
  obtain ⟨f,hf,rfl⟩ := strip_rep hU
  have hg := hc.cut.wave_smooth hf
  have hb : boxD (D.setting W) (f ∘ incl) = hc.cut.normal.wave f ∘ incl :=
    funext (box_wave hf hc.cut)
  have ht : partialD (D.setting W) (f ∘ incl) 0 = hc.cut.normal.vel f ∘ incl :=
    funext (partial_time hf hc.cut)
  obtain ⟨v,hv⟩ := hv
  have hw' : MemLp (fun x => hc.cut.normal.vel f (s,x)) 2 volume := by
    rw [ht] at hw
    exact hw
  rw [hb] at hF
  obtain ⟨P,hP⟩ := sum_path hc.cut (hg.continuousOn.comp_continuous incl_continuous incl_mem) hF
  obtain ⟨y,⟨hy,e⟩,-⟩ := hc.energy_wave s P (WithLp.toLp 1 (v,hw'.toLp _))
  have he (r : W.J) : projIcc W.a W.b W.lt.le r = r := projIcc_val W.lt.le r
  obtain ⟨a₁,a₂⟩ := classical_agreement (N := hc.cut.normal)
    (energy_cauchy (η := ⟨1,one_pos,le_rfl⟩) W.lt.le y) e.time e.box hf s.2
    (by rw [energyPosition,he,hy]; exact hv)
    (by rw [energyVelocity,he,hy]; exact hw'.coeFn_toLp)
    (window_ae (p := fun t => (fun x => hc.cut.normal.wave f (t,x)) =ᵐ[volume] P t)
      (hP.mono fun t ht => ht.symm))
  have hp (t : W.J) : ((y t).fst.value : Space → ℂ) =ᵐ[volume] fun x => f (t,x) := by
    have h := (a₁ t t.2).1
    rwa [energyPosition,he] at h
  have hq (t : W.J) : ((y t).snd : Space → ℂ) =ᵐ[volume]
      fun x => hc.cut.normal.vel f (t,x) := by
    have h := (a₁ t t.2).2
    rwa [energyVelocity,he] at h
  refine ⟨⟨P,y,?_,e,hp,?_,fun r y' hr e' =>
    energy_unique (N := hc.cut.normal) (s := r) e' e hr⟩,?_⟩
  · rw [hb]
    exact hP
  · rw [ht]
    exact hq
  · have h₁ (t : W.J) : sizeOne (D.leaf t) (y t) = energyOne D.toFramed W (f ∘ incl) t :=
      (sizeOne_class hf t hc.cut (hp t) (hq t)).symm.trans
        (energyOne_eq (strip_parts hf) t).symm
    have h := hc.energy_wave_bound e s
    rw [faces_class hf hc e a₂,h₁ s,iSup_congr h₁] at h
    rw [hb]
    refine h.trans ?_
    gcongr
    exact sumNorm_class hg hc.cut hP

variable (hh : D.norm W 2 (hessianD (D.setting W) U) s < ⊤)
  (hd : D.norm W 2 (spatialD (D.setting W) (partialD (D.setting W) U 0)) s < ⊤)
include hh hd

include hc in
omit hF in
/-- The cap pair is an element of `E_*`. The velocity is in `Ḣ¹(dx)` by the chart norms. -/
theorem graph_datum (θ : Ioc (0:ℝ) 1) :
    ∃ z : Graph θ, ((Graph.position z).value : Space → ℂ) =ᵐ[volume] (fun x => U (s,x)) ∧
      ((Graph.velocity z).value : Space → ℂ) =ᵐ[volume]
        fun x => partialD (D.setting W) U 0 (s,x) := by
  have hr {G G' : Space → ℂ} (h : G =ᵐ[volume] G') :
      G =ᵐ[volume.restrict ((⊤ : Opens Space) : Set Space)] G' := ae_restrict_of_ae h
  obtain ⟨f,hf,rfl⟩ := strip_rep hU
  have ht : partialD (D.setting W) (f ∘ incl) 0 = hc.cut.normal.vel f ∘ incl :=
    funext (partial_time hf hc.cut)
  have hm := hc.sliceMetric s.2
  have hg := hc.cut.vel_smooth hf
  have k₁ : ContDiff ℝ ∞ fun x => f (s,x) := Framed.strip_slice hf s
  have k₂ : ContDiff ℝ ∞ fun x => hc.cut.normal.vel f (s,x) := Framed.strip_slice hg s
  have hw' : MemLp (fun x => hc.cut.normal.vel f (s,x)) 2 volume := by
    rw [ht] at hw
    exact hw
  have e₁ : D.norm W 2 (hessianD (D.setting W) (f ∘ incl)) s = eLpNorm (fun x =>
      length₂ (D.leaf s x) (Restart.Completed.Background.hessian (D.leaf s) (fun y => f (s,y)) x)) 2
        (leafVolume (D.leaf s)) := by
    rw [norm_length ((strip_parts hf).hessian_norm (D.setting W)) s,Framed.norm_leaf]
    exact congrArg (fun F => eLpNorm F 2 _) (funext fun x => D.herm_hess hf s x)
  have e₂ : D.norm W 2 (spatialD (D.setting W) (partialD (D.setting W) (f ∘ incl) 0)) s =
      eLpNorm (fun x => length (D.leaf s x) (fderiv ℝ (fun y => hc.cut.normal.vel f (s,y)) x)) 2
        (leafVolume (D.leaf s)) := by
    rw [ht,norm_length ((strip_parts hg).spatial_norm (D.setting W)) s,Framed.norm_leaf]
    exact congrArg (fun F => eLpNorm F 2 _) (funext fun x => D.herm_grad hg s x)
  have hd' : eLpNorm (slopeLen D.toFramed W s fun x => hc.cut.normal.vel f (s,x)) 2
      (D.μ (D.time W s)) < ⊤ := by
    rw [← D.volume_form W s,← D.leaf_eq W s,funext (slopeLen_eq D.toFramed W s _),
      ← D.leaf_eq W s,← e₂]
    exact hd
  obtain ⟨h₆,-,-⟩ := slice_class hc.cut s k₂ hw' hd'
  obtain ⟨v,hv⟩ := hv
  have six {G : Space → ℂ} (h : MemLp G 6 volume) : MemLp G 6 (leafVolume (D.leaf s)) :=
    h.of_measure_le_smul ENNReal.ofReal_ne_top (leafVolume_le hm.elliptic)
  have hc₁ : Continuous (fderiv ℝ fun x => f (s,x)) := k₁.continuous_fderiv (by simp)
  have hc₂ : Continuous (fderiv ℝ (fderiv ℝ fun x => f (s,x))) :=
    (k₁.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)
  rw [ht]
  refine (hc.leafMetrics.geometric_pairs hc.slope s.2 θ _ _).mpr ⟨six ((Lp.memLp _).ae_eq hv),
    six h₆,⟨fderiv ℝ fun x => f (s,x),⟨fun i => ?_,?_⟩,
      Restart.Completed.Background.hessian (D.leaf s) fun x => f (s,x),⟨?_,fun i j φ => ?_,?_⟩⟩,
    fderiv ℝ fun x => hc.cut.normal.vel f (s,x),fun i => ?_,?_⟩
  · exact hasWeakDeriv_of_contDiffOn (k₁.of_le (by simp)).contDiffOn (axis i)
  · rw [← sizeZ_smooth k₁ (D.leaf s) hv]
    exact (hc.sizeZ_le s v).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top)
  · exact hm.covariant_measurable hc₁.aestronglyMeasurable hc₂.aestronglyMeasurable
  · have h₂ : ContDiff ℝ 2 fun x => f (s,x) := by exact_mod_cast contDiff_infty.mp k₁ 2
    exact Restart.Completed.Background.weakHessian_classical hm.positive.toIsMetricOn
      h₂.contDiffOn i j φ
  · rw [← e₁]
    exact hh
  · exact hasWeakDeriv_of_contDiffOn (k₂.of_le (by simp)).contDiffOn (axis i)
  · rw [← e₂]
    exact hd

/-- Item 2 for a smooth function on the window. -/
theorem second_solution
    (hG : D.total W 2 (spatialD (D.setting W) (boxD (D.setting W) U)) < ⊤) :
    (∃ P y, SecondSolution hc U P y) ∧
      ⨆ t, D.norm W 2 (secondD (D.setting W) U) t ≤ ENNReal.ofReal (chartConstant K) *
        (energyTwo D.toFramed W U s +
          D.total W 2 (spatialD (D.setting W) (boxD (D.setting W) U)) +
            ENNReal.ofReal η * D.norm W 2 (spatialD (D.setting W) U) s) := by
  obtain ⟨z,hz,hz'⟩ := graph_datum hc hU s hv hw hh hd (chartWeight η)
  obtain ⟨f,hf,rfl⟩ := strip_rep hU
  have hg := hc.cut.wave_smooth hf
  have hb : boxD (D.setting W) (f ∘ incl) = hc.cut.normal.wave f ∘ incl :=
    funext (box_wave hf hc.cut)
  have ht : partialD (D.setting W) (f ∘ incl) 0 = hc.cut.normal.vel f ∘ incl :=
    funext (partial_time hf hc.cut)
  have hl : LocallyExtends A ∞ (hc.cut.normal.wave f ∘ incl : W.J × Space → ℂ) :=
    smoothParts_iff.mp (strip_parts hg)
  have hs := total_length (D := D.toFramed) ((strip_parts hg).spatial_norm (D.setting W))
  rw [hb] at hF
  rw [ht] at hz'
  rw [hb,hs] at hG ⊢
  obtain ⟨P,hP⟩ := hom_path hc.cut hl hG (.inl hF)
  obtain ⟨y,⟨hy,e⟩,-⟩ := hc.graph_wave s P z
  have he (r : W.J) : projIcc W.a W.b W.lt.le r = r := projIcc_val W.lt.le r
  obtain ⟨a₁,-⟩ := classical_agreement (N := hc.cut.normal) (graph_cauchy W.lt.le y) e.time e.box hf
    s.2 (by rw [graphPosition,he,hy]; exact hz) (by rw [graphVelocity,he,hy]; exact hz')
    (window_ae (p := fun t => (fun x => hc.cut.normal.wave f (t,x)) =ᵐ[volume] (P t).value)
      (hP.mono fun t ht => ht.1.symm))
  have hp (t : W.J) : ((Graph.position (y t)).value : Space → ℂ) =ᵐ[volume]
      fun x => f (t,x) := by
    have h := (a₁ t t.2).1
    rwa [graphPosition,he] at h
  have hq (t : W.J) : ((Graph.velocity (y t)).value : Space → ℂ) =ᵐ[volume]
      fun x => hc.cut.normal.vel f (t,x) := by
    have h := (a₁ t t.2).2
    rwa [graphVelocity,he] at h
  refine ⟨⟨P,y,?_,e,hp,?_,fun r y' hr e' =>
    graph_unique (N := hc.cut.normal) (s := r) e' e hr⟩,iSup_le fun t => ?_⟩
  · rw [hb]
    exact hP
  · rw [ht]
    exact hq
  · have h := (hc.graph_wave_bound e s).1.1
    have h₁ : D.norm W 2 (secondD (D.setting W) (f ∘ incl)) t = D.secondSize t (y t) :=
      (norm_length ((strip_parts hf).second_norm (D.setting W)) t).trans
        (secondNorm_class hf t (hp t))
    have h₂ : energyTwo D.toFramed W (f ∘ incl) s = sizeTwo (D.leaf s) (y s) :=
      (energyTwo_eq (strip_parts hf) s).trans (sizeTwo_class hf s hc.cut (hp s) (hq s))
    have h₃ : D.norm W 2 (spatialD (D.setting W) (f ∘ incl)) s =
        sizeZ (D.leaf s) (Graph.position (y s)) :=
      (norm_length ((strip_parts hf).spatial_norm (D.setting W)) s).trans
        (gradNorm_class hf s (hp s))
    rw [h₁,h₂,h₃,← homNorm_class hg (hP.mono fun t ht => ht.1)]
    refine le_trans ?_ h
    exact le_self_add.trans ((le_iSup (fun t : W.J => D.arraySize t (y t)) t).trans le_self_add)

end Smooth

/-- A smooth function is a class of `Ḣ¹ = {z ∈ L⁶(dx) : D_xz ∈ L²(dx)}` if and only if it has
these two properties with its classical gradient. -/
theorem homOne_iff {G : Space → ℂ} (hG : ContDiff ℝ ∞ G) :
    (∃ v : HomOne, (v.value : Space → ℂ) =ᵐ[volume] G) ↔
      MemLp G 6 volume ∧ MemLp (fun x => arr (fderiv ℝ G x)) 2 volume := by
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨(Lp.memLp _).ae_eq hv,(Lp.memLp v.gradient).ae_eq ?_⟩
    filter_upwards [smooth_differential hG hv] with x hx
    rw [← hx]
    ext j
    exact (Restart.Completed.cov_axis _ j).symm
  · rintro ⟨h₆,h₂⟩
    have hw : _root_.Curvature.Sobolev.HasWeakGradient (⊤ : Opens Space) G
        fun x => arr (fderiv ℝ G x) :=
      ⟨(h₆.locallyIntegrable (by norm_num)).locallyIntegrableOn _,fun j =>
        hasWeakDeriv_of_contDiffOn (hG.of_le (by simp)).contDiffOn (axis j)⟩
    obtain ⟨v,hv,-⟩ :=
      _root_.Curvature.Sobolev.Homogeneous.exists_representative ℂ hw h₆ h₂
    exact ⟨v,hv⟩

/-- The initial time 0 of the interval `[0,S]`. -/
def initial (D : Framed S) : D.full.J := ⟨0,left_mem_Icc.mpr D.pos.le⟩

namespace WaveData

variable {D : Data S} {Λ K ε M η : ℝ} (h : WaveData D Λ K ε M η) (σ : Sign) {f : Space → ℂ}
  (hf : Strichartz.Annular f)
include h hf

/-- Lemma `st:fd149-1:annular-smooth` for the two phases of the data. -/
theorem wave_extends : LocallyExtends A ∞ (wave (jointPhase D σ) f) := by
  have hs := hf.wave_smooth (h.joint σ)
  rwa [Restart.Completed.Annular.waveIntegral_eq] at hs

/-- Proposition `st:strichartz-energy-bridge:completed-wave:annular`. Here
`Φ = S_σf = ∫ e^{iλu_σ(·,ω)}f(ξ)dξ` with f in `L²(dξ)` and zero almost everywhere off an annulus,
`F = □Φ`, and all norms are those of the arrays of the frame for `dμ_t`, `dν_H` and `dV`. The
hypotheses are `F ∈ L²(dV)`, `Φ(0) ∈ Ḣ¹` and `TΦ(0) ∈ L²(dx)`, and in item 2 also
`∇²Φ(0), dTΦ(0) ∈ L²(dμ₀)` and `dF ∈ L²(dV)`. The last assertion of each item is the inequality of
(En1) with `C_E = √2C` and of (En2) with `C_Y = C`, `ε_Y = 0`. -/
theorem annular_energy :
    let C := D.setting D.full
    let Φ := wave (jointPhase D σ) f
    let F := boxD C Φ
    let o := initial D.toFramed
    let B := 100 * (10 ^ 4 * K ^ 2)
    MemLp F 2 (D.vol D.full) →
    MemLp (fun x => Φ (o,x)) 6 volume →
    MemLp (fun x => arr (fderiv ℝ (fun y => Φ (o,y)) x)) 2 volume →
    MemLp (fun x => partialD C Φ 0 (o,x)) 2 volume →
    ((∃ P y, FirstSolution h.chart Φ P y) ∧
      (⨆ t, energyOne D.toFramed D.full Φ t) + D.firstFaces D.full Φ ≤ ENNReal.ofReal B *
        (energyOne D.toFramed D.full Φ o + ENNReal.ofReal √(2 * S) * D.total D.full 2 F) ∧
      ∀ t, D.norm D.full 2 (fullD C Φ) t ≤ ENNReal.ofReal (√2 * B) *
        (energyOne D.toFramed D.full Φ o + D.total D.full 2 F)) ∧
    (D.norm D.full 2 (hessianD C Φ) o < ⊤ →
      D.norm D.full 2 (spatialD C (partialD C Φ 0)) o < ⊤ →
      D.total D.full 2 (spatialD C F) < ⊤ →
      (∃ P y, SecondSolution h.chart Φ P y) ∧
      (⨆ t, D.norm D.full 2 (secondD C Φ) t ≤ ENNReal.ofReal B *
        (energyTwo D.toFramed D.full Φ o + D.total D.full 2 (spatialD C F) +
          ENNReal.ofReal η * D.norm D.full 2 (spatialD C Φ) o)) ∧
      ∀ t, D.norm D.full 2 (secondD C Φ) t ≤ ENNReal.ofReal B *
        (energyTwo D.toFramed D.full Φ o + D.norm D.full 2 (spatialD C Φ) o +
          D.total D.full 2 (spatialD C F))) := by
  intro C Φ F o B hF h₆ hx hw
  have hΦ : LocallyExtends A ∞ Φ := h.wave_extends σ hf
  obtain ⟨U,hU,hU'⟩ := strip_rep hΦ
  have hv : ∃ v : HomOne, (v.value : Space → ℂ) =ᵐ[volume] fun x => Φ (o,x) := by
    refine (homOne_iff ?_).mpr ⟨h₆,hx⟩
    rw [← hU']
    exact Framed.strip_slice hU o
  have hS : D.full.b - D.full.a = S := sub_zero S
  have h₁ := first_solution h.chart hΦ o hv hw hF
  rw [hS] at h₁
  refine ⟨⟨h₁.1,h₁.2,fun t => ?_⟩,fun hh hd hG => ?_⟩
  · refine (full_energy hΦ t).trans
      (((le_iSup (energyOne D.toFramed D.full Φ) t).trans le_self_add).trans (h₁.2.trans ?_))
    have hB : 0 ≤ B := by
      change (0:ℝ) ≤ 100 * (10 ^ 4 * K ^ 2)
      positivity
    have e₁ : (1:ℝ≥0∞) ≤ ENNReal.ofReal √2 :=
      ENNReal.one_le_ofReal.mpr (Real.one_le_sqrt.mpr one_le_two)
    have e₂ : ENNReal.ofReal √(2 * S) ≤ ENNReal.ofReal √2 :=
      ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (by linarith [D.le_one]))
    rw [mul_comm √2 B,ENNReal.ofReal_mul hB,mul_assoc,mul_add (ENNReal.ofReal √2)]
    exact mul_le_mul_right (add_le_add (le_mul_of_one_le_left' e₁) (mul_le_mul_left e₂ _)) _
  · have h₂ := second_solution h.chart hΦ o hv hw hF hh hd hG
    refine ⟨h₂.1,h₂.2,fun t => ((le_iSup _ t).trans h₂.2).trans (mul_le_mul_right ?_ _)⟩
    have e : ENNReal.ofReal η ≤ 1 := ENNReal.ofReal_le_one.mpr h.chart.weight_le
    rw [add_right_comm]
    exact add_le_add_left (add_le_add_right (mul_le_of_le_one_left' e) _) _

end WaveData
end Curvature.Strichartz.FixedFace
