import Curvature.Optical.Massive.FaceTraces.Reading
import Curvature.Optical.Massive.FaceTraces.Inputs

/-!
# Corrected inverse on fixed spatial spaces

Lemma `st:fd110-1:face-traces`. Choose the common constants before
the optical face. Read the actual ζ and κ̄ in its parallel frame at
all times. Both the solution and the two gradients use the same
operator family for every energy input, including at the caps.
-/

open Filter MeasureTheory Set TopologicalSpace Module Manifold
open scoped ENNReal ContDiff Topology InnerProductSpace Real Manifold
noncomputable section

namespace Curvature.Optical.Massive.FaceTraces

open Sharp (X Cutoff)
open Sobolev (L2Class Hs Gradient)
open Slice (half ChartEstimate)
open Graph (read Models)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open Lists (q₁ q₂)
attribute [local instance] InnerProductSpace.complexToReal

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 650000

universe w u v

variable {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] {C₀ h η C K s b m r B₀ c A : ℝ} {D : Block W}
    {ι : Type} [Fintype ι] {p q : ι → ℕ}
    {E : Type u} {N : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]

theorem Estimates.mono {F : Family C₀ h η s} {M : ∀ t, Models D (F.slice t) C}
    {Λ : G W →L[ℂ] G W} {z z' : CovectorData s b} {S : System F M Λ z}
    {d : Data s W m} (h : Estimates S z' d A) (he : A ≤ B₀) : Estimates S z' d B₀ :=
  ⟨h.solution,h.gradient,h.corrected,fun t => (h.sup t).mono he,h.bulk.mono he⟩

/-- Identify the operator and its estimates on the actual included
tensor energy. The data exposed here also permit the equivalent
Cartesian energy description in applications. -/
structure OnFrame {F : Family C₀ h η s} {M : ∀ t, Models D (F.slice t) C}
    {Λ : G W →L[ℂ] G W} {z : CovectorData s b} (S : System F M Λ z)
    (z' : CovectorData s b) (J : Encoding W p q) (A : ℝ) : Prop where
  component : Conclusion S z' A
  energy : ∀ {f : ℝ × X → Ambient p q} (d : EnergySpace.Data F (J.bundle F) f),
    ∃ U : Data s W (readCost C₀ p q * d.size.toReal),
      (∀ t, U.p t = J.read.compLpL 2 volume (d.components.trace t)) ∧
      (∀ t, (fun x => J.incl (U.p t x)) =ᵐ[volume] d.components.trace t) ∧
      Estimates S z' U (A * d.size.toReal)

theorem frame (χ : Cutoff) {F : Family C₀ h η s} {M : ∀ t, Models D (F.slice t) C}
    {Λ : G W →L[ℂ] G W} {z z' : CovectorData s b} {S : System F M Λ z}
    (J : Encoding W p q) (hS : Conclusion S z' r) (hr : r ≤ A)
    (hJ : r * readCost C₀ p q ≤ A) : OnFrame S z' J A := by
  refine ⟨⟨hS.field.mono hr,hS.inverse.mono hr,hS.shift,fun hm d =>
    (hS.estimates hm d).mono (mul_le_mul_of_nonneg_right hr hm)⟩,?_⟩
  intro f d
  obtain ⟨U,hU,hi,hb⟩ := J.corrected hS χ d
  exact ⟨U,hU,hi,hb.mono (mul_le_mul_of_nonneg_right hJ ENNReal.toReal_nonneg)⟩

def Actual (C₀ c C A : ℝ) (D : Block W) (J : Encoding W p q) : Prop :=
  ∀ {E : Type u} {N : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]
    {h η s : ℝ} (F : Face C₀ h η s E N) (hs : h + η ≤ c) (hle : c ≤ (2*C₀)⁻¹),
    ∃ M : ∀ t, Models D ((F.family (hs.trans hle)).slice t) C,
      ∀ Λ : G W →L[ℂ] G W, ‖Λ‖ ≤ 2 →
        ∃ (z k : CovectorData s (Inputs.faceCost C₀)) (S : System (F.family (hs.trans hle)) M Λ z),
          (∀ t, ⇑(value (z.z t)) =ᵐ[volume] fun x =>
            (WithLp.toLp 2 fun i => CutTrace.first F.toSetting F.zeta i (t,x) : X)) ∧
          (∀ t, ⇑(value (k.z t)) =ᵐ[volume] fun x =>
            (WithLp.toLp 2 fun i => CutTrace.first F.toSetting F.kappaBar i (t,x) : X)) ∧
          OnFrame S k J A

theorem actual (χ : Cutoff) (J : Encoding W p q)
    (H₀ : OnFaces.{w,u,v} C₀ c C (Inputs.faceCost C₀) r D)
    (hr : r ≤ A) (hJ : r * readCost C₀ p q ≤ A) :
    Actual.{w,u,v} C₀ c C A D J := by
  intro E N _ _ _ _ _ _ h η s F hs hle
  obtain ⟨M,hM⟩ := H₀ F (hs.trans hle) hs
  obtain ⟨z,k,hz,hk⟩ := Inputs.fields F (hs.trans hle) χ
  refine ⟨M,fun Λ hΛ => ?_⟩
  obtain ⟨y,y',S,hy,hy',hS⟩ := hM Λ hΛ z k
  exact ⟨y,y',S,hy.symm ▸ hz,hy'.symm ▸ hk,frame χ J hS hr hJ⟩

theorem face_traces (χ : Cutoff) (h₀ : 1 ≤ C₀) :
    ∃ c C A : ℝ, 0 < c ∧ c ≤ (2*C₀)⁻¹ ∧ 1 ≤ C ∧ 1 ≤ A ∧
      Actual.{0,u,v} C₀ c C A block₁ first ∧ Actual.{0,u,v} C₀ c C A block₂ second := by
  obtain ⟨c,C,r,hc,hle,hC,hr,h₁,h₂⟩ := uniform.{u,v} χ h₀ (Inputs.faceCost_one h₀)
  let A := max r (max (r * readCost C₀ (fun _ => 0) q₁) (r * readCost C₀ (fun _ => 0) q₂))
  have ha : r ≤ A := le_max_left _ _
  exact ⟨c,C,A,hc,hle,hC,hr.trans ha,
    actual χ first h₁ ha (le_max_of_le_right (le_max_left _ _)),
    actual χ second h₂ ha (le_max_of_le_right (le_max_right _ _))⟩

end Curvature.Optical.Massive.FaceTraces
