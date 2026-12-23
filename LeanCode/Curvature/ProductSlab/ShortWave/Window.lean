import Curvature.ProductSlab.ShortWave.Entry

/-!
# Paths of smooth real functions on a window

For Theorem `st:a25-short-atoms:wave`. On every closed interval of the prefix the path of an entry
is the path of the restricted function and its normal derivative, and it solves the weak wave
equation with the restricted source. All slice norms of this path are norms of classical
derivatives. The sixth norms of `dφ` and `Tφ` are bounded by second derivatives, although φ need
not be compactly supported. On the faces the weak derivatives of `dφ` are the classical ones, so
the norm Y of the completed wave is the one of the smooth function.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Impulse (ShortChart ShortData shrink windowIn windowLeft window_transfer)
open Optical.NormalizedPhase.Interval
open Optical.ReferenceCut
open Restart.Completed (HomOne Graph differential length leafVolume leafVolume_ac ofFunction
  sizeTwo sizeZ)
open Wave.Normal

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S : ℝ} {D : Data S} {W : Window S} {Λ K ε M η : ℝ} {θ : Ioc (0:ℝ) 1}

/-- A path in `C(I;E_*)` whose position and velocity are a smooth real function φ and `Tφ`. -/
structure RealPath (D : Framed S) (W : Window S) (φ : W.J × Space → ℝ)
    (y : C(Icc W.a W.b, Graph θ)) : Prop where
  smooth : SmoothScalar A φ
  position : ∀ t : W.J, (Graph.position (y t)).value =ᵐ[volume] fun x => (φ (t,x) : ℂ)
  velocity : ∀ t : W.J, (Graph.velocity (y t)).value =ᵐ[volume]
    fun x => ((D.setting W).T φ (t,x) : ℂ)

theorem lift_comp (φ : W.J × Space → ℝ) :
    (lift φ ∘ incl : W.J × Space → ℂ) = fun q => (φ q : ℂ) := funext (lift_incl φ)

namespace RealPath

variable {φ : W.J × Space → ℝ}

section Slices

variable {y : C(Icc W.a W.b, Graph θ)} (H : RealPath D.toFramed W φ y) (t : W.J)
include H

theorem smooth_lift : ContDiffOn ℝ ∞ (lift φ) (strip W.a W.b) := lift_smooth H.smooth

theorem position_lift : (Graph.position (y t)).value =ᵐ[volume] fun x => lift φ (t,x) :=
  (H.position t).trans (.of_forall fun x => (lift_incl φ (t,x)).symm)

/-- The norms `‖d²φ‖₂`, `‖dφ‖₂` and `‖∇²φ‖₂` on a slice. -/
theorem spatial : D.secondNorm W φ t = D.secondSize t (y t) ∧
    D.gradNorm W φ t = sizeZ (D.leaf t) (Graph.position (y t)) ∧
    D.hessNorm W φ t = D.hessSize t (y t) := by
  have h := slice_sizes (D := D) H.smooth_lift t (H.position_lift t)
  rw [lift_comp] at h
  exact h

variable (hc : D.Cut W Λ K)
include hc

theorem velocity_lift : (Graph.velocity (y t)).value =ᵐ[volume]
    fun x => hc.normal.vel (lift φ) (t,x) :=
  (H.velocity t).trans (.of_forall fun x =>
    (real_vel (D := D.toFramed) H.smooth_lift (lift_incl φ) (t,x) hc).symm)

/-- The norm `‖d(Tφ)‖₂` on a slice. -/
theorem temporal : D.gradTimeNorm W φ t = sizeZ (D.leaf t) (Graph.velocity (y t)) := by
  have hf := H.smooth_lift
  have h₁ := (slice_gradient (hc.vel_smooth hf) t (H.velocity_lift t hc)).1
  have h₂ : D.gradTimeNorm W φ t = D.gradTimeNorm W (lift φ ∘ incl : W.J × Space → ℂ) t := by
    rw [lift_comp]
    rfl
  rw [h₂,Framed.gradTimeNorm,Framed.norm_leaf]
  refine eLpNorm_congr_ae (leafVolume_ac.ae_le ?_)
  filter_upwards [h₁] with x hx
  rw [hc.herm_gradTime hf,hx]

/-- The size `D₂` of the pair on a slice. -/
theorem cap_size : sizeTwo (D.leaf t) (y t) = D.hessNorm W φ t + D.gradTimeNorm W φ t := by
  rw [H.temporal t hc,(H.spatial t).2.2]
  rfl

theorem array_size : D.arraySize t (y t) = D.secondNorm W φ t + D.gradTimeNorm W φ t := by
  rw [H.temporal t hc,(H.spatial t).1]
  rfl

end Slices

section Six

variable {y : C(Icc W.a W.b, Graph θ)} (H : RealPath D.toFramed W φ y)
  (hc : CommonChart D W Λ K ε M η) (t : W.J)
include H hc

/-- The inequality `‖dφ‖₆ ≤ K‖d²φ‖₂` on a slice. -/
theorem gradient_six : D.norm W 6 (gradLen (D.setting W) φ) t ≤
    ENNReal.ofReal K * D.secondNorm W φ t := by
  rw [(H.spatial t).1]
  refine le_of_eq_of_le ?_ (hc.gradient_six t (y t) (slice_contDiff H.smooth t) (H.position t))
  rw [Framed.norm,← D.volume_form W t,D.leaf_eq W t]
  exact congrArg (fun F => eLpNorm F 6 _) (funext fun x => D.gradLen_slice W H.smooth t x)

/-- The inequality `‖Tφ‖₆ ≤ K‖d(Tφ)‖₂` on a slice. -/
theorem velocity_six : D.norm W 6 (timeLen (D.setting W) φ) t ≤
    ENNReal.ofReal K * D.gradTimeNorm W φ t := by
  have h := (hc.complex_completion t).1 (Graph.velocity (y t))
  rw [H.temporal t hc.cut,D.leaf_eq W t]
  refine le_of_eq_of_le ?_ h
  rw [Framed.norm,← D.volume_form W t]
  refine eLpNorm_congr_norm_ae (leafVolume_ac.ae_le ?_)
  filter_upwards [H.velocity t] with x hx
  rw [hx,timeLen,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_abs]

end Six

section Faces

variable {y : C(Icc W.a W.b, Graph (chartWeight η))} (H : RealPath D.toFramed W φ y)
include H

theorem strip_dist : stripDist W.a W.b (graphPosition W.lt.le y) =
    ofFunction volume (openStrip W.a W.b) (lift φ) := by
  have hf := H.smooth_lift
  rw [← stripDist_continuous hf.continuousOn]
  refine (strip_congr (LocalCurve.of_continuous hf.continuousOn) fun t ht => ?_).symm
  rw [graphPosition,projIcc_of_mem W.lt.le ht]
  exact (H.position_lift ⟨t,ht⟩).symm

variable (hc : CommonChart D W Λ K ε M η) {F : HomForcing W.a W.b}
  (e : WaveEquation hc.cut.normal (graphPosition W.lt.le y) (graphVelocity W.lt.le y)
    fun t => (F t).value)
include hc e

/-- The weak derivatives of the traces of `dφ` on the faces are the classical ones. -/
theorem faces : D.frameFaces W y = ⨆ L : Face D W, L.derivNorm φ := by
  have hf := H.smooth_lift
  obtain ⟨u,w,p,m,G,r⟩ := graph_fields W.lt.le y
  rw [frameFaces_eq r.gradient,Data.weakFaces]
  refine iSup_congr fun L => ?_
  obtain ⟨U,V,k,-⟩ := hc.frame_pairs e r.gradient L
  obtain ⟨h₁,h₂⟩ := hc.graph_classical e r (hf.mono openStrip_subset) H.strip_dist k
  have h₃ := L.derivNorm_eq hf hc.cut
  rw [lift_comp] at h₃
  rw [k.norm_eq,eLpNorm_congr_ae h₁,eLpNorm_congr_ae h₂]
  exact h₃.symm

/-- The norm Y of the completed wave is the norm Y of the smooth function φ. -/
theorem path_Y : D.pathY W y = D.Y W φ := by
  rw [Data.pathY,H.faces hc e]
  exact congrArg (· + _) (iSup_congr fun t => H.array_size t hc.cut)

end Faces

end RealPath

namespace Entry

variable {φ : D.full.J × Space → ℝ} {F : HomForcing 0 S} (I : Window S)

/-- The path of an entry on a window. -/
theorem window {y : C(Icc 0 S, Graph θ)} (H : Entry D.toFramed φ y F) :
    RealPath D.toFramed I (D.over I φ) (y.comp (windowIn I)) where
  smooth := over_smooth I H.smooth
  position t := H.position (I.J.inclusion I.sub t)
  velocity t := (H.velocity (I.J.inclusion I.sub t)).trans (.of_forall fun x =>
    congrArg Complex.ofReal (D.T_cut (V := I) (W := D.full) I.sub H.smooth.mdifferentiable
      (t,x)).symm)

/-- The weak wave equation on a window, with the restricted source. -/
theorem window_equation {y : C(Icc 0 S, Graph (chartWeight η))} (H : Entry D.toFramed φ y F)
    (hc : CommonChart D D.full Λ K ε M η) :
    WaveEquation (hc.restrict I.sub).1.cut.normal (graphPosition I.lt.le (y.comp (windowIn I)))
      (graphVelocity I.lt.le (y.comp (windowIn I))) fun t => (shrink I.sub F t).value := by
  have h := window_transfer I (H.equation hc.cut)
  have hN : hc.cut.whole.restrict I.lt I.sub = (hc.restrict I.sub).1.cut.normal :=
    normal_ext rfl rfl
  rwa [hN] at h

/-- On a window an entry is the completed wave from its left state and the restricted source. -/
theorem solution {N C_S Kb : ℝ} {h : ShortChart D Λ K ε M η N} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (P : ShortData h C_S Kb X) {y : C(Icc 0 S, Graph (chartWeight η))}
    (H : Entry D.toFramed φ y F) : y.comp (windowIn I) =
      P.solution I (y (windowIn I (windowLeft I))) (shrink I.sub F) :=
  P.solution_path I _ _ rfl (window_transfer I (H.equation h.chart.cut))

end Entry

end Curvature.ProductSlab
