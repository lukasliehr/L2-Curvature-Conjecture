import Curvature.Optical.MassiveShear.Differentiation.Projected
import Curvature.Optical.MassiveShear.Differentiation.SplitRegular
import Curvature.Optical.MassiveShear.Differentiation.Squares

/-!
# The arrays of the split fields and of the shear

For `st:a19-massive-shear:differentiation`. Over a patch the split fields are moderate arrays of
order zero and the trace-free shear is a symbol of order `3/2`. Projected derivatives along the
slice and along the radial direction preserve the moderate order, and an angular derivative at a
fixed position lowers it by one. So the first derivatives of the fields and their gradients are
square integrable on the cuts.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space)
open AngularGeometry (two one)
open AngularGeometry.PositivePhase (pullL)
open _root_.Curvature.Chart (slotAction)
open Differentiation (Weighted region)
open Heat.Parameter (Time)
open Massive (W₂)
open PhaseSlab (chiHat)
open Sharp (X)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000

/-! ### Closure under the projected derivatives -/

section Closure

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    {D : Prepared K T prof S h η} {P : Patch} {V : ℝ} {E F H Y : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H]
    [NormedSpace ℝ H] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {s s' : ℝ} {B : Box}

theorem Symbol.act (Q : E →L[ℝ] F →L[ℝ] F) {Γ : ℝ × Space × X → Y →L[ℝ] E}
    {f : ℝ × Space × X → F} (hΓ : Symbol B s' Γ) (hf : Symbol B s f) :
    Symbol B (s'+s) fun z => (Q.flip (f z)).comp (Γ z) :=
  hΓ.bilinear (((ContinuousLinearMap.compL ℝ Y E F).comp Q.flip).flip) hf

theorem Symbol.smulRight {ξ : ℝ × Space × X → Y →L[ℝ] ℝ} {f : ℝ × Space × X → F}
    (hξ : Symbol B s' ξ) (hf : Symbol B s f) : Symbol B (s'+s) fun z => (ξ z).smulRight (f z) :=
  hξ.bilinear (ContinuousLinearMap.smulRightL ℝ Y F) hf

theorem Moderate.act (Q : E →L[ℝ] F →L[ℝ] F) {Γ : ℝ × Space × X → Y →L[ℝ] E}
    {f : ℝ × Space × X → F} (hΓ : Symbol (D.box P.toWindow) s' Γ) (hf : Moderate D P V s f) :
    Moderate D P V (s'+s) fun z => (Q.flip (f z)).comp (Γ z) :=
  hf.bilinear (((ContinuousLinearMap.compL ℝ Y E F).comp Q.flip).flip) hΓ

theorem Moderate.compose {A : ℝ × Space × X → F →L[ℝ] H} {f : ℝ × Space × X → Y →L[ℝ] F}
    (hA : Symbol (D.box P.toWindow) s' A) (hf : Moderate D P V s f) :
    Moderate D P V (s'+s) fun z => (A z).comp (f z) :=
  hf.bilinear (ContinuousLinearMap.compL ℝ Y F H) hA

theorem Moderate.apply {A : ℝ × Space × X → F →L[ℝ] H} {f : ℝ × Space × X → F}
    (hA : Symbol (D.box P.toWindow) s' A) (hf : Moderate D P V s f) :
    Moderate D P V (s'+s) fun z => A z (f z) :=
  hf.bilinear (ContinuousLinearMap.id ℝ (F →L[ℝ] H)) hA

theorem Moderate.eval {a : ℝ × Space × X → Y} {f : ℝ × Space × X → Y →L[ℝ] F}
    (ha : Symbol (D.box P.toWindow) s' a) (hf : Moderate D P V s f) :
    Moderate D P V (s'+s) fun z => f z (a z) :=
  hf.bilinear (ContinuousLinearMap.id ℝ (Y →L[ℝ] F)).flip ha

variable {r : ℕ} {f : ℝ × Space × X → (ℝ × Space) [×r]→L[ℝ] ℝ}

/-- The radial vector `bN` as an array. -/
def Geometry.radialV {S : ℝ} (G : Geometry S) (P : Patch) (z : ℝ × Space × X) : Space :=
  G.lapseA P z • G.normalA P z

/-- The projected derivative of an array in the direction `bN`. -/
def Geometry.drA {S : ℝ} (G : Geometry S) (P : Patch)
    (f : ℝ × Space × X → (ℝ × Space) [×r]→L[ℝ] ℝ) (z : ℝ × Space × X) :
    (ℝ × Space) [×r]→L[ℝ] ℝ := G.dpA P f z (G.radialV P z)

theorem Geometry.Exterior.radialV_zero {S : ℝ} {G : Geometry S} (h : G.Exterior)
    (hc : G.Coordinates) (P : Patch) : Symbol (G.box P.toWindow) 0 (G.radialV P) :=
  ((h.lapseA_zero P hc).smul (h.normalA_zero P hc)).cast (add_zero 0).symm

theorem Moderate.dpA (hf : Moderate D P V s f) : Moderate D P V s (D.dpA P f) := by
  have h₁ := hf.act (slotAction (E := ℝ × Space) r) (D.exterior.slotΓ_order P)
  have h₂ := hf.dx.sub (h₁.mono (by linarith))
  have h₃ := h₂.compose (D.exterior.pull_order P D.coordinates (r := r))
  exact (h₃.mono (by linarith)).congr fun z _ => rfl

theorem Moderate.daA (hf : Moderate D P V s f) (ζ : X) : Moderate D P V (s-1) (D.daA P ζ f) := by
  have h₁ := (hf.dθ.eval (Symbol.constant ζ)).apply (D.exterior.pull_order P D.coordinates (r := r))
  exact (h₁.mono (by linarith)).congr fun z _ => rfl

theorem Moderate.drA (hf : Moderate D P V s f) : Moderate D P V s (D.drA P f) :=
  ((hf.dpA.eval (D.exterior.radialV_zero D.coordinates P)).mono (by linarith)).congr fun z _ => rfl

theorem Symbol.dpA {S : ℝ} {G : Geometry S} (h : G.Exterior) (hc : G.Coordinates)
    (hf : Symbol (G.box P.toWindow) s f) : Symbol (G.box P.toWindow) (s+1) (G.dpA P f) := by
  have h₁ := (h.slotΓ_order P).act (slotAction (E := ℝ × Space) r) hf
  have h₂ := hf.dx.sub (h₁.mono (by linarith))
  exact (((h.pull_order P hc (r := r)).clm_comp h₂).mono (by linarith)).congr fun z _ => rfl

theorem Symbol.daA {S : ℝ} {G : Geometry S} (h : G.Exterior) (hc : G.Coordinates)
    (hf : Symbol (G.box P.toWindow) s f) (ζ : X) :
    Symbol (G.box P.toWindow) s (G.daA P ζ f) := by
  have h₁ := (h.pull_order P hc (r := r)).clm_apply (hf.dθ.clm_apply (Symbol.constant ζ))
  exact (h₁.mono (by linarith)).congr fun z _ => rfl

theorem Symbol.drA {S : ℝ} {G : Geometry S} (h : G.Exterior) (hc : G.Coordinates)
    (hf : Symbol (G.box P.toWindow) s f) : Symbol (G.box P.toWindow) (s+1) (G.drA P f) :=
  (((hf.dpA h hc).clm_apply (h.radialV_zero hc P)).mono (by linarith)).congr fun z _ => rfl

end Closure

/-! ### Square integrable arrays -/

section Tame

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    (D : Prepared K T prof S h η) (P : Patch) {r : ℕ} {s : ℝ}

/-- An array over a patch which is square integrable on the cuts together with its projected
derivative along the slice. -/
structure Prepared.Tame (f : ℝ × Space × X → (ℝ × Space) [×r]→L[ℝ] ℝ) : Prop where
  value : ∀ V, SquareOn D P V f
  slope : ∀ V, SquareOn D P V (D.dpA P f)
  diff : ∀ z ∈ Icc 0 S ×ˢ ((univ : Set Space) ×ˢ interior P.K),
    DifferentiableAt ℝ (fun q => f (z.1,q)) z.2

variable {D P} {f : ℝ × Space × X → (ℝ × Space) [×r]→L[ℝ] ℝ}

theorem Moderate.tame (hf : ∀ V, Moderate D P V s f) (hs : -1 ≤ s) : D.Tame P f :=
  ⟨fun V => (hf V).square hs,fun V => (hf V).dpA.square hs,fun z hz =>
    (hf (|D.phaseA P z|+1)).differentiable ⟨hz,lt_add_one _⟩⟩

theorem Symbol.tame (hf : Symbol (D.box P.toWindow) s f) (hs : 3/2 ≤ s) : D.Tame P f :=
  ⟨fun _ => hf.square hs,fun _ => (hf.dpA D.exterior D.coordinates).square (by linarith),
    fun z hz => (Symbol.at_time hf.smooth hz.1 z.2.1
      (P.subset (interior_subset hz.2.2))).differentiableAt (by simp)⟩

theorem Prepared.Tame.zero : D.Tame P (fun _ => (0 : (ℝ × Space) [×r]→L[ℝ] ℝ)) :=
  Moderate.tame (s := 0) (fun _ => .zero) (by norm_num)

end Tame

/-! ### The split fields and the shear -/

section Fields

variable {S : ℝ} (G : Geometry S) (P : Patch)

/-- A field depending on the angle as an array over a patch. -/
def fieldA {F : Type} (P : Patch) (u : ℝ × Space → Sphere → F) (z : ℝ × Space × X) : F :=
  u (z.1,z.2.1) (P.ang z.2.2)

theorem Geometry.Exterior.dualA_zero (h : G.Exterior) (hc : G.Coordinates) (a : Fin 2) :
    Symbol (G.box P.toWindow) 0 (G.dualA P a) :=
  ((((h.metric_zero P.toWindow).clm_apply (h.screenA_zero P hc a)).cast
    (add_zero 0).symm).post ((ContinuousLinearMap.compL ℝ (ℝ × Space) Space ℝ).flip
      (.snd ℝ ℝ Space))).congr fun _ _ => rfl

/-- The trace-free shear in the Cartesian slots. -/
def Geometry.shearA (z : ℝ × Space × X) : (ℝ × Space) [×2]→L[ℝ] ℝ :=
  two ((G.chiA P z - (G.tauA P z / 2) • (G.metricA z).bilinearComp (G.projA P z)
    (G.projA P z)).bilinearComp (.snd ℝ ℝ Space) (.snd ℝ ℝ Space))

variable {G}

theorem Geometry.Exterior.shearA (h : G.Exterior) (hc : G.Coordinates) :
    Symbol (G.box P.toWindow) (3/2) (G.shearA P) := by
  have h₁ := (h.metric_zero P.toWindow).pullback (h.projA_zero P hc) (h.projA_zero P hc)
  have h₂ : Symbol (G.box P.toWindow) (3/2) fun z => G.tauA P z / 2 :=
    ((h.tauA P hc).const_smul (1/2)).congr fun z _ => by
      rw [smul_eq_mul]
      ring
  have h₃ := (h.chiA P hc).sub ((h₂.smul h₁).cast (add_zero _).symm)
  exact (h₃.pullback (Symbol.constant (ContinuousLinearMap.snd ℝ ℝ Space))
    (Symbol.constant (ContinuousLinearMap.snd ℝ ℝ Space))).post two

/-- The array of the trace-free shear. -/
theorem Geometry.shearA_eq {z : ℝ × Space × X} (hz : z.1 ∈ Icc 0 S) :
    fieldA P (fun p θ => two (chiHat G.phase p θ)) z = G.shearA P z := by
  obtain ⟨t,x,ϑ⟩ := z
  refine congrArg two (ContinuousLinearMap.ext fun Y => ContinuousLinearMap.ext fun Y' => ?_)
  have hp (Y : ℝ × Space) : G.phase.proj (t,x) (P.ang ϑ) Y = (0,G.projA P (t,x,ϑ) Y.2) :=
    DFunLike.congr_fun (slotProj_eq P hz x ϑ) Y
  have hl := G.phase.laws (p := (t,x)) hz (mem_univ (P.ang ϑ))
  have h₁ : (G.phase.jet (t,x) (P.ang ϑ)).chi Y Y' = G.chiA P (t,x,ϑ) Y.2 Y'.2 := by
    have h₂ (Y Y' : ℝ × Space) : (G.phase.jet (t,x) (P.ang ϑ)).chi Y Y' =
        (G.phase.jet (t,x) (P.ang ϑ)).chi (0,G.projA P (t,x,ϑ) Y.2)
          (0,G.projA P (t,x,ϑ) Y'.2) := by
      rw [← hp,← hp]
      exact ((hl.chi_proj_left _ _).trans (hl.chi_proj_right _ _)).symm
    rw [h₂]
    exact (h₂ (0,Y.2) (0,Y'.2)).symm
  have h₂ : (G.phase.jet (t,x) (P.ang ϑ)).gamma Y Y' =
      G.metricA (t,x,ϑ) (G.projA P (t,x,ϑ) Y.2) (G.projA P (t,x,ϑ) Y'.2) := by
    change G.slab.metric (t,x) (G.phase.proj (t,x) (P.ang ϑ) Y)
      (G.phase.proj (t,x) (P.ang ϑ) Y') = _
    rw [hp,hp]
    exact G.slab.space_space (t,x) _ _
  change (G.phase.jet (t,x) (P.ang ϑ)).chi Y Y' - (PhaseSlab.tau G.phase (t,x) (P.ang ϑ) / 2) *
    (G.phase.jet (t,x) (P.ang ϑ)).gamma Y Y' = _
  rw [h₁,h₂]
  rfl

end Fields

section Split

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    {D : Prepared K T prof S h η} {U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ}
    {Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ}

theorem outer_symbol (D : Prepared K T prof S h η) (P : Patch) (a b : Fin 2) :
    Symbol (D.box P.toWindow) 0
      fun z => two ((D.dualA P a z).smulRight (D.dualA P b z)) := by
  have h₁ := (Geometry.Exterior.dualA_zero D.toGeometry P D.exterior D.coordinates a).smulRight
    (Geometry.Exterior.dualA_zero D.toGeometry P D.exterior D.coordinates b)
  exact (h₁.cast (add_zero 0).symm).post two

theorem one_symbol (D : Prepared K T prof S h η) (P : Patch) (a : Fin 2) :
    Symbol (D.box P.toWindow) 0 fun z => one (D.dualA P a z) :=
  (Geometry.Exterior.dualA_zero D.toGeometry P D.exterior D.coordinates a).post one

/-- The fields of a split are moderate arrays of order zero. -/
theorem Prepared.Split.moderate (H : D.Split U Z) (P : Patch) (V : ℝ) :
    Moderate D P V 0 (fieldA P U) ∧ Moderate D P V 0 (fieldA P Z) := by
  obtain ⟨u,hu,he⟩ := D.chartSolution P V
  constructor
  · refine (Moderate.sum Finset.univ fun a _ => Moderate.sum Finset.univ fun b _ =>
      Moderate.term (partTwo a b) (outer_symbol D P a b) hu).congr fun z hz => ?_
    refine ((H.unique D.split (p := (z.1,z.2.1)) hz.1.1 (P.ang z.2.2)).1).trans ?_
    have h₂ := (D.split_patch P ⟨z.1,hz.1.1⟩ hu he (x := z.2.1) hz.1.2.2 hz.2).1
    rw [projIcc_of_mem D.pos.le hz.1.1]
    refine h₂.trans ?_
    simp only [frameTwo,D.dualA_eq P]
    rfl
  · refine (Moderate.sum Finset.univ fun a _ => Moderate.term (partOne a)
      (one_symbol D P a) hu).congr fun z hz => ?_
    refine ((H.unique D.split (p := (z.1,z.2.1)) hz.1.1 (P.ang z.2.2)).2).trans ?_
    have h₂ := (D.split_patch P ⟨z.1,hz.1.1⟩ hu he (x := z.2.1) hz.1.2.2 hz.2).2
    rw [projIcc_of_mem D.pos.le hz.1.1]
    refine h₂.trans ?_
    simp only [frameOne,D.dualA_eq P]
    rfl

end Split

end Curvature.Optical.MassiveShear
