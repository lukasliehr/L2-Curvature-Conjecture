import Curvature.Optical.Massive.Correction.Energy.Extra
import Curvature.Optical.Massive.Correction.Energy.Path

/-!
# Passing the time derivative into the included energy

The constant inclusion commutes with weak time differentiation
and every continuous trace. The differentiated projection on the
full mixed tensor list supplies the constrained energy.
-/

open Filter MeasureTheory Set TopologicalSpace Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.Correction.Energy

open Sharp (X Cutoff time slab)
open Sobolev (L2Class Hs Gradient)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open Fourier.TimeSlices (WeakTime)
open EnergySpace (clock clock_eq)
open FaceTraces (H V G Y Encoding)
attribute [local instance] InnerProductSpace.complexToReal

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] {C₀ h η C b m s A : ℝ} {D : Block W}
    {ι : Type*} [Fintype ι] {p q : ι → ℕ} (J : Encoding W p q)

def cost (C₀ : ℝ) (p q : ι → ℕ) := 40 * EnergySpace.cost C₀ p q

theorem cost_pos (C₀ : ℝ) (p q : ι → ℕ) : 0 < cost C₀ p q :=
  mul_pos (by norm_num) (EnergySpace.cost_pos C₀ p q)

omit [CompleteSpace W] in
theorem lift (F : Family C₀ h η s) (χ : Cutoff) {f : ℝ × X → W}
    (d : EnergySpace.Components s f) :
    ∃ e : EnergySpace.Data F (J.bundle F) (J.incl ∘ f),
      (∀ t : Time s, e.components.trace t =
        J.incl.toContinuousLinearMap.compLpL 2 volume (d.trace t)) ∧
      e.components.derivative =ᵐ[slab s] J.incl ∘ d.derivative ∧
      e.size ≤ ENNReal.ofReal (cost C₀ p q) * d.size := by
  obtain ⟨u,hu⟩ := (EnergySpace.components_iff F.time.1).mpr ⟨d⟩
  let T := J.incl.toContinuousLinearMap
  have hn : ‖T‖ ≤ 1 := T.opNorm_le_bound zero_le_one fun w =>
    (J.incl.norm_map w).trans_le (one_mul _).symm.le
  have hf : EnergySpace.fixed F (J.bundle F) (J.incl ∘ f) :=
    .of_forall fun z => (J.range (F.leaf (clock F 0)) 0 _).mpr ⟨f z,rfl⟩
  have he : (EnergySpace.post T u).v =ᵐ[slab s] J.incl ∘ f := hu.symm.fun_comp J.incl
  obtain ⟨e⟩ := (EnergySpace.data_iff F (J.bundle F) (J.fixed F) _).mpr
    ⟨hf,⟨EnergySpace.components (EnergySpace.post T u) he⟩⟩
  obtain ⟨ht,hv,_⟩ := d.agrees hu.symm
  obtain ⟨ht',hv',_⟩ := e.components.agrees he
  refine ⟨e,fun t => ?_,ht'.symm.trans (ht.fun_comp J.incl),?_⟩
  · rw [← hv' t.property,← hv t.property,EnergySpace.post_value T u t.property]
  have hi : ENNReal.ofReal ‖T‖ ≤ 1 :=
    (ENNReal.ofReal_le_ofReal hn).trans_eq ENNReal.ofReal_one
  have hh := (e.components.equivalent he).1.trans (EnergySpace.map_size χ T u)
  have hc := (d.equivalent hu.symm).2
  refine e.upper.trans ((mul_le_mul_right (hh.trans
    (mul_le_mul' (mul_le_of_le_one_right' hi) hc)) _).trans_eq ?_)
  rw [cost,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 40),ENNReal.ofReal_ofNat]
  ring

variable {F : Family C₀ h η s} {M : ∀ t, Graph.Models D (F.slice t) C}
    {Λ : G W →L[ℂ] G W} {z k : FaceTraces.CovectorData s b}
    (S : FaceTraces.System F M Λ z) (d : FaceTraces.Data s W m)
    (χ : Cutoff) {g : ℝ → H (G W)}

include χ in
theorem included (hE : FaceTraces.Estimates S k d A)
    (hg : MemLp g 2 (time s)) (hw : WeakTime 0 s (S.correctedGradient d ∘ clock F) g) :
    ∃ (f : ℝ × X → G W) (e : EnergySpace.Data F (J.extra.bundle F) (J.extra.incl ∘ f)),
      (∀ t : Time s, e.components.trace t =
        J.extra.incl.toContinuousLinearMap.compLpL 2 volume (S.correctedGradient d t)) ∧
      (∀ᵐ t ∂time s, (fun x => e.components.derivative (t,x)) =ᵐ[volume]
        fun x => J.extra.incl (g t x)) ∧
      e.size ≤ ENNReal.ofReal (cost C₀ p (Slot.more q)) *
        (21 * ENNReal.ofReal A + eLpNorm g 2 (time s)) := by
  obtain ⟨f,a,ha,hd,hb⟩ := component S d χ hE hg hw
  obtain ⟨e,ht,he,hn⟩ := lift J.extra F χ a
  refine ⟨f,e,fun t => by rw [ht,ha],?_,hn.trans (mul_le_mul_right hb _)⟩
  filter_upwards [Measure.ae_ae_of_ae_prod he,hd] with t hh h'
  exact EventuallyEq.trans hh (h'.fun_comp J.extra.incl)

end Curvature.Optical.Massive.Correction.Energy
