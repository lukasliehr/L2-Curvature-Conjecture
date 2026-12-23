import Curvature.Optical.Buffer.Angular.Prefix
import Curvature.Optical.Buffer.SamePhase

/-!
# The second normalized phase of a prepared buffer

The last assertion of `st:a19-angular-assembly:main`. On the closed slab the functions
`-u₊(t,x,-ω)` and `u₋(t,x,ω)` are equal. A prepared buffer and an angular prefix keep all their
fields when the phase is replaced by a function with the same values on the slab, with the same
slab, frame, cap, labels and constants. Every estimate for angular prefixes therefore holds for both
normalized phases.
-/

open Set Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Buffer

open Angular (Space Sphere)
open NormalData (Ψ Family)

theorem BufferSlab.Normalized.withPhase {S Λ h : ℝ} {B : BufferSlab S Λ} {w : Family}
    (hw : ∀ t ∈ Icc 0 S, ∀ (x : Space) (θ : Sphere), w (t,x,θ) = B.u (t,x,θ))
    (H : B.Normalized h) : (B.withPhase hw).Normalized h := by
  refine ⟨fun t ht θ => ?_,fun t ht θ => ?_,fun t ht θ => ?_,fun t ht x θ => ?_,
    fun t ht x => ?_⟩
  · rw [B.withPhase_map hw ht]
    exact H.diffeo t ht θ
  · rw [B.withPhase_map hw ht]
    exact H.forward t ht θ
  · rw [B.withPhase_map hw ht]
    exact H.inverse t ht θ
  · rw [BufferSlab.gramDefect,B.withPhase_b hw (p := (t,x)) ht,
      B.withPhase_db hw (p := (t,x)) ht,B.withPhase_G hw (p := (t,x)) ht]
    exact H.close t ht x θ
  · rw [B.withPhase_N hw (p := (t,x)) ht]
    exact H.chord t ht x

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A}

namespace PreparedBuffer

variable {P : Preparation p} {S h η I₀ : ℝ} (D : PreparedBuffer P S h η I₀)

/-- The buffer with another function for the increasing phase, which has the same values on the
closed slab. -/
def withPhase {w : Family}
    (hw : ∀ t ∈ Icc 0 S, ∀ (x : Space) (θ : Sphere), w (t,x,θ) = D.u (t,x,θ)) :
    PreparedBuffer P S h η I₀ where
  toBufferSlab := D.toBufferSlab.withPhase hw
  h_mem := D.h_mem
  η_nonneg := D.η_nonneg
  plus := D.plus
  pair t ht x θ := (hw t ht x θ).trans (D.pair t ht x θ)
  frame := D.frame
  normalized := D.normalized.withPhase hw
  aligned := D.aligned.withPhase hw
  cap := D.cap
  cap_size := D.cap_size
  metric₀ := D.metric₀
  second₀ := D.second₀
  seed₀ x θ := (hw 0 (left_mem_Icc.mpr D.pos.le) x θ).trans (D.seed₀ x θ)
  small := D.small
  η_le := D.η_le
  e := D.e
  exterior := ⟨D.exterior.six,D.exterior.dsix,D.exterior.grad,D.exterior.dgrad,D.exterior.energy,
    D.exterior.deviation,D.exterior.log,D.exterior.nonneg,D.exterior.slow,D.exterior.square,
    D.exterior.initial⟩
  curvature := D.curvature
  rough := D.rough
  rough_sub := D.rough_sub

/-- The buffer with the phase `-u₊(t,x,-ω)`. -/
def reflectedBuffer : PreparedBuffer P S h η I₀ := D.withPhase D.reflected_eq

/-- The phase of the second buffer is `-u₊(t,x,-ω)`. It has the same values as `u₋` on the slab,
and the slab, the frame, the cap, the partner and the envelope are the same. -/
theorem reflectedBuffer_spec :
    (∀ z, D.reflectedBuffer.u z = -D.plus (z.1,z.2.1,-z.2.2)) ∧
    (∀ t ∈ Icc 0 S, ∀ (x : Space) (θ : Sphere), D.reflectedBuffer.u (t,x,θ) = D.u (t,x,θ)) ∧
    D.reflectedBuffer.slab = D.slab ∧ D.reflectedBuffer.frame = D.frame ∧
    D.reflectedBuffer.cap = D.cap ∧ D.reflectedBuffer.plus = D.plus ∧ D.reflectedBuffer.e = D.e :=
  ⟨fun _ => rfl,D.reflected_eq,rfl,rfl,rfl,rfl,rfl⟩

end PreparedBuffer

namespace AngularPrefix

variable {P : AngularChoices p} {S h η : ℝ} (D : AngularPrefix P S h η)

/-- The angular prefix with the phase `-u₊(t,x,-ω)`. -/
def reflect : AngularPrefix P S h η where
  time := D.time
  size := D.size
  chart := D.chart
  buffer := D.buffer.reflectedBuffer
  capSize := D.capSize
  angularTest := D.angularTest
  sharp := D.sharp
  broad := D.broad
  product := D.product
  frame := D.frame
  phases t ht x θ := ⟨(D.phases t ht x θ).1.trans (D.buffer.reflected_eq t ht x θ).symm,
    (D.phases t ht x θ).2⟩
  seed := D.seed
  sharpLapse := D.sharpLapse
  sharpMetric := D.sharpMetric
  sharpOrientation := D.sharpOrientation
  sharpPhase := D.sharpPhase
  angularCaps := D.angularCaps

theorem reflect_spec : D.reflect.buffer = D.buffer.reflectedBuffer ∧ D.reflect.broad = D.broad ∧
    D.reflect.sharp = D.sharp := ⟨rfl,rfl,rfl⟩

end AngularPrefix
end Curvature.Optical.Buffer
