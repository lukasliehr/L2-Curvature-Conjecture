import Curvature.Optical.Buffer.Original

/-!
# Buffers depend on the values of the phase on the slab alone

For `st:a19-optical-buffer:original`. A function which agrees with the phase of a buffer input on
`[0,S] × ℝ³ × S²` is again a phase, and gives a buffer input with the same slab, frame, cutoff and
constants. The optical maps, the transported cutoffs, the optical balls and the measures on sections
and faces are the same. For a prepared buffer this applies to `-u₊(t,x,-ω)`.
-/

open Filter Set Manifold MeasureTheory
open scoped ContDiff Manifold Topology ENNReal RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Buffer

open Angular (Space Sphere ChartPlane planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open NormalData (Ψ Family)
open Dispersive (angularD)

namespace BufferSlab

variable {S Λ A ε I₀ t : ℝ} (B : BufferSlab S Λ) {w : Family}
    (hw : ∀ t ∈ Icc 0 S, ∀ (x : Space) (θ : Sphere), w (t,x,θ) = B.u (t,x,θ))

/-- The same buffer slab with the phase written by another function on the slab. -/
def withPhase : BufferSlab S Λ where
  toOpticalSlab := { B.toOpticalSlab with
    phase := {
      isOpen := isOpen_univ
      u := w
      smooth := fun χ hχ ψ hψ t ht x hx θ hθ => by
        refine (B.phase.smooth χ hχ ψ hψ t ht x hx θ hθ).congr ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact (hw z.1 hz.1 _ _).symm
      equation := fun p hp θ hθ => by
        have h1 : B.slab.rate p (fun q => w (q.1,q.2,θ)) =
            B.slab.rate p (fun q => B.u (q.1,q.2,θ)) :=
          congrArg ((B.slab.n p)⁻¹ * ·)
            (derivWithin_congr (fun s hs => hw s hs _ _) (hw p.1 hp _ _))
        have h2 : B.slab.grad p (fun q => w (q.1,q.2,θ)) =
            B.slab.grad p (fun q => B.u (q.1,q.2,θ)) :=
          congrArg (fun f : Space → ℝ => gradient 𝓘(ℝ,Space) (B.slab.h p.1) f p.2)
            (funext fun x => hw p.1 hp x θ)
        rw [h1,h2]
        exact B.phase.equation p hp θ hθ
      positive := fun p hp θ hθ => by
        have h1 : B.slab.rate p (fun q => w (q.1,q.2,θ)) =
            B.slab.rate p (fun q => B.u (q.1,q.2,θ)) :=
          congrArg ((B.slab.n p)⁻¹ * ·)
            (derivWithin_congr (fun s hs => hw s hs _ _) (hw p.1 hp _ _))
        rw [h1]
        exact B.phase.positive p hp θ hθ } }
  S_le := B.S_le
  one_le_Λ := B.one_le_Λ
  vacuum := B.vacuum
  maximal := B.maximal
  lapse := B.lapse
  lower := B.lower
  upper := B.upper

@[simp] theorem withPhase_u : (B.withPhase hw).u = w := rfl

@[simp] theorem withPhase_slab : (B.withPhase hw).slab = B.slab := rfl

variable {p : ℝ × Space} {θ : Sphere}

/-- The optical maps agree at the times of the slab. -/
theorem withPhase_map (ht : t ∈ Icc 0 S) (θ : Sphere) :
    Ψ (B.withPhase hw).u t θ = Ψ B.u t θ := by
  have h : NormalData.slice w t = NormalData.slice B.u t := funext fun z => hw t ht z.1 z.2
  exact congrArg (fun a : Space × Sphere → ℝ => phaseMap a θ) h

theorem withPhase_b (hp : p.1 ∈ Icc 0 S) : (B.withPhase hw).b p = B.b p := funext fun θ =>
  congrArg (fun r : ℝ => ((B.slab.n p)⁻¹ * r)⁻¹)
    (derivWithin_congr (fun s hs => hw s hs p.2 θ) (hw p.1 hp p.2 θ))

theorem withPhase_N (hp : p.1 ∈ Icc 0 S) : (B.withPhase hw).N p = B.N p := funext fun θ => by
  have h1 : (B.withPhase hw).phase.gradU p θ = B.phase.gradU p θ :=
    congrArg (fun f : Space → ℝ => gradient 𝓘(ℝ,Space) (B.slab.h p.1) f p.2)
      (funext fun x => hw p.1 hp x θ)
  change -((B.withPhase hw).b p θ • (B.withPhase hw).phase.gradU p θ) = _
  rw [h1,B.withPhase_b hw hp]
  rfl

theorem withPhase_dN (hp : p.1 ∈ Icc 0 S) : (B.withPhase hw).dN p = B.dN p :=
  funext fun θ => congrArg (fun f : Sphere → Space => angularD f θ) (B.withPhase_N hw hp)

theorem withPhase_db (hp : p.1 ∈ Icc 0 S) : (B.withPhase hw).db p = B.db p :=
  funext fun θ => congrArg (fun f : Sphere → ℝ => angularD f θ) (B.withPhase_b hw hp)

theorem withPhase_G (hp : p.1 ∈ Icc 0 S) : (B.withPhase hw).G p = B.G p := funext fun θ => by
  rw [G,B.withPhase_dN hw hp]
  rfl

variable {B}

theorem Charts.withPhase (h : B.Charts A) : (B.withPhase hw).Charts A := by
  refine ⟨h.one_le,fun t ht θ => ?_,fun t ht θ => ?_,fun t ht θ => ?_,fun t ht x => ?_,
    fun t ht x => ?_,fun t ht x => ?_,fun t ht x => ?_,fun t ht x => ?_⟩
  · rw [B.withPhase_map hw ht]
    exact h.diffeo t ht θ
  · rw [B.withPhase_map hw ht]
    exact h.forward t ht θ
  · rw [B.withPhase_map hw ht]
    exact h.inverse t ht θ
  · rw [B.withPhase_b hw (p := (t,x)) ht]
    exact h.b_mem t ht x
  · rw [B.withPhase_db hw (p := (t,x)) ht]
    exact h.db_le t ht x
  · rw [B.withPhase_G hw (p := (t,x)) ht]
    exact h.G_lower t ht x
  · rw [B.withPhase_G hw (p := (t,x)) ht]
    exact h.G_upper t ht x
  · rw [B.withPhase_N hw (p := (t,x)) ht]
    exact h.chord t ht x

theorem Aligned.withPhase (h : B.Aligned ε I₀) : (B.withPhase hw).Aligned ε I₀ := by
  refine ⟨h.nonneg,fun t ht x => ?_,fun x => ?_⟩
  · rw [B.withPhase_N hw (p := (t,x)) ht,B.withPhase_dN hw (p := (t,x)) ht]
    exact h.frame t ht x
  · have he : (fun z : Space × Sphere => (B.withPhase hw).u (0,z.1,z.2) - ⟪z.1,(z.2 : Space)⟫) =
        fun z => B.u (0,z.1,z.2) - ⟪z.1,(z.2 : Space)⟫ :=
      funext fun z => congrArg (· - ⟪z.1,(z.2 : Space)⟫) (hw 0 (left_mem_Icc.mpr B.pos.le) z.1 z.2)
    rw [he]
    exact h.seed x

variable (B)

private theorem area_congr {D : AngularGeometry.NormalSlab (Time.Domain.closedInterval B.pos)
    Space Space} {f f' : Space → ℝ} (h : Coarea.RegularLevel (D.h t) univ f)
    (h' : Coarea.RegularLevel (D.h t) univ f') (he : f = f') (v : ℝ) :
    (h.area v).map Subtype.val = (h'.area v).map Subtype.val := by
  subst he
  rfl

/-- The section measures agree at every time. -/
theorem withPhase_section (t v : ℝ) (θ : Sphere) :
    PhaseSlab.sectionArea (B.withPhase hw).phase t v θ = PhaseSlab.sectionArea B.phase t v θ := by
  by_cases ht : t ∈ Icc 0 S
  · rw [PhaseSlab.sectionArea_eq (B.withPhase hw).phase ht (mem_univ θ),
      PhaseSlab.sectionArea_eq B.phase ht (mem_univ θ)]
    exact B.area_congr _ _ (funext fun x => hw t ht x θ) v
  · rw [PhaseSlab.sectionArea_outside _ fun h => ht h.1,
      PhaseSlab.sectionArea_outside _ fun h => ht h.1]

/-- The face measures agree. -/
theorem withPhase_face (v : ℝ) (θ : Sphere) :
    PhaseSlab.face (B.withPhase hw).phase v θ = PhaseSlab.face B.phase v θ := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [PhaseSlab.lintegral_face _ hf,PhaseSlab.lintegral_face _ hf]
  simp only [B.withPhase_section hw]

end BufferSlab

namespace BufferInput

variable {S Λ A I₀ C η R t : ℝ} (Q : BufferInput S Λ A I₀ C η R) {w : Family}
    (hw : ∀ t ∈ Icc 0 S, ∀ (x : Space) (θ : Sphere), w (t,x,θ) = Q.u (t,x,θ))

/-- The same buffer input with the phase written by another function on the slab. -/
def withPhase : BufferInput S Λ A I₀ C η R where
  toBufferSlab := Q.toBufferSlab.withPhase hw
  charts := Q.charts.withPhase hw
  aligned := Q.aligned.withPhase hw
  frame := Q.frame
  one_le_C := Q.one_le_C
  eta_nonneg := Q.eta_nonneg
  small := Q.small
  one_le_R := Q.one_le_R
  ι := Q.ι
  ι_smooth := Q.ι_smooth
  ι_radial := Q.ι_radial
  ι_one := Q.ι_one
  ι_zero := Q.ι_zero

/-- The transported cutoffs agree on the slab. -/
theorem withPhase_rayCut (ht : t ∈ Icc 0 S) (θ : Sphere) (x : Space) :
    (Q.withPhase hw).rayCut θ (t,x) = Q.rayCut θ (t,x) := by
  have h1 := Q.toBufferSlab.withPhase_map hw ht θ
  have h0 := Q.toBufferSlab.withPhase_map hw (left_mem_Icc.mpr Q.pos.le) θ
  change profile (‖Ψ w t θ x - Ψ w 0 θ 0‖^2/_) = profile (‖Ψ Q.u t θ x - Ψ Q.u 0 θ 0‖^2/_)
  rw [show Ψ w t θ = _ from h1,show Ψ w 0 θ = _ from h0]

/-- The optical balls agree at the times of the slab. -/
theorem withPhase_ball (ht : t ∈ Icc 0 S) (θ : Sphere) :
    (Q.withPhase hw).opticalBall t θ = Q.opticalBall t θ :=
  congrArg (fun f : Space → PhaseSpace θ => Metric.ball (f 0) _)
    (Q.toBufferSlab.withPhase_map hw ht θ)

end BufferInput

namespace PreparedBuffer

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {P : Preparation p} {S h η I₀ : ℝ}
    (D : PreparedBuffer P S h η I₀)

/-- The function `-u₊(t,x,-ω)`. -/
def reflected : Family := fun z => -D.plus (z.1,z.2.1,-z.2.2)

theorem reflected_eq : ∀ t ∈ Icc 0 S, ∀ (x : Space) (θ : Sphere),
    D.reflected (t,x,θ) = D.input.u (t,x,θ) := fun t ht x θ => (D.pair t ht x θ).symm

/-- The buffer input with the phase `-u₊(t,x,-ω)`. -/
def reflectedInput : BufferInput S P.par.Λ 2 I₀ (2*√2) η P.R := D.input.withPhase D.reflected_eq

/-- The phase `-u₊(t,x,-ω)` gives the same optical charts, transported cutoffs, optical balls and
measures on sections and faces as `u₋`. -/
theorem reflected_same (θ : Sphere) : D.reflectedInput.u = D.reflected ∧
    (∀ t ∈ Icc 0 S, Ψ D.reflected t θ = Ψ D.u t θ ∧
      (∀ x, D.reflectedInput.rayCut θ (t,x) = D.input.rayCut θ (t,x)) ∧
      D.reflectedInput.opticalBall t θ = D.input.opticalBall t θ) ∧
    ∀ v, (∀ t, PhaseSlab.sectionArea D.reflectedInput.phase t v θ =
        PhaseSlab.sectionArea D.phase t v θ) ∧
      PhaseSlab.face D.reflectedInput.phase v θ = PhaseSlab.face D.phase v θ :=
  ⟨rfl,fun _ ht => ⟨D.input.toBufferSlab.withPhase_map D.reflected_eq ht θ,
    fun x => D.input.withPhase_rayCut D.reflected_eq ht θ x,
    D.input.withPhase_ball D.reflected_eq ht θ⟩,
    fun v => ⟨fun t => D.input.toBufferSlab.withPhase_section D.reflected_eq t v θ,
      D.input.toBufferSlab.withPhase_face D.reflected_eq v θ⟩⟩

end PreparedBuffer
end Curvature.Optical.Buffer
