import Curvature.ProductSlab.RadialCap.Paired

/-!
# Signed derivative operators on a compact cylinder

Lemma `st:fd161-2:radial-cap`. The first statement gives the operators `P_{Y,j,σ}` and `M_{Y,j,σ}`
on `Y = [0,S] × [-L,L]³` with their formulas for every version of the transform and one bound. The
second one gives the splitting of the four first derivatives of `Ph` for graph impulse data.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal LineDeriv Real Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open Atoms.Radial (W product transform)
open Impulse (Slab along openCylinder)
open Restart.Completed (mulDist ofFunction)
open Wave (Point)
open Wave.Normal

/-- Lemma `st:fd161-2:radial-cap`, the operators. For every version g of `𝒫f` the class
`P_{Y,j,σ}f` is `i(e_ju_{σ,ω})(y) g(ω,u_{σ,ω}(y))`, its angular integral converges absolutely almost
everywhere and is `M_{Y,j,σ}f`, and one finite constant bounds both for all j and σ. Here
`P.legD 0 = n⁻¹∂_t` and `P.legD i = e_i` for `i = 1,2,3`. -/
theorem radial_cap {S : ℝ} {P : Product S} (H : P.Eikonal) (L : ℝ) :
    (∀ (j : Fin 4) (ε : Sign) (f : W) (g : Sphere × ℝ → ℂ), transform f =ᵐ[product] g →
      H.cap ε L j f =ᵐ[(P.volumeOn (Impulse.cylinder S L)).prod Angular.σ]
        (fun z => Complex.I * ((P.legD j (P.u ε z.2) z.1 : ℝ) : ℂ) * g (z.2,P.u ε z.2 z.1)) ∧
      (∀ᵐ y ∂P.volumeOn (Impulse.cylinder S L), Integrable (fun θ =>
        Complex.I * ((P.legD j (P.u ε θ) y : ℝ) : ℂ) * g (θ,P.u ε θ y)) Angular.σ) ∧
      H.capIntegral ε L j f =ᵐ[P.volumeOn (Impulse.cylinder S L)] fun y =>
        ∫ θ, Complex.I * ((P.legD j (P.u ε θ) y : ℝ) : ℂ) * g (θ,P.u ε θ y) ∂Angular.σ) ∧
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (j : Fin 4) (ε : Sign) (f : W),
      eLpNorm (fun y => ∫⁻ θ, ‖H.cap ε L j f (y,θ)‖ₑ ∂Angular.σ) 2
          (P.volumeOn (Impulse.cylinder S L)) ≤ ENNReal.ofReal (√(4 * π) * ‖H.cap ε L j f‖) ∧
        √(4 * π) * ‖H.cap ε L j f‖ ≤ D * ‖f‖ :=
  ⟨fun j ε _ _ h => ⟨H.cap_ae ε L j h,H.cap_integrable ε L j h,H.capIntegral_ae ε L j h⟩,
    H.exists_cap_bound L⟩

variable {S Λ : ℝ} {G : Slab S Λ} {η : Ioc (0:ℝ) 1} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] [SeparableSpace X]

/-- The position `Ph` is a function on the open slab, with the class of the path on the cylinder. -/
theorem position_function (D : Impulse.Data G η X) (L : ℝ) (h : X) : ∃ F : Point 3 → ℂ,
    LocallyIntegrableOn F (openStrip 0 S) volume ∧ D.P h = ofFunction volume (openStrip 0 S) F ∧
      F =ᵐ[(volume : Measure (Point 3)).restrict (openCylinder S L)]
        G.restriction L .position (D.path h) := by
  have hu := Impulse.position_curve G.lt.le (D.path h)
  obtain ⟨f,hf⟩ := hu.joint
  refine ⟨f,(hu.source.locally hf).mono_set openStrip_subset,
    (D.position h).trans (stripDist_eq hf (hu.source.locally hf)),G.ae_open ?_⟩
  refine G.ext_slices L hf.measurable.aestronglyMeasurable (Lp.aestronglyMeasurable _) ?_
  filter_upwards [hf.slices,G.restriction_slices L .position (D.path h)] with t h₁ h₂
  exact EventuallyEq.trans (ae_restrict_of_ae h₁) h₂.symm

/-- Lemma `st:fd161-2:radial-cap`, the paired identity `e_jPh = Σ_σ M_{Y,j,σ}(λ⁻¹h_σ)` in `L²(μ)`
for every h, with the inputs `pairedInput D σ h = λ⁻¹h_σ` in W. The left side is the frame field of
the path. On the open cylinder it is the weak derivative of `Ph`, with `e₀Ph` the weak normal
derivative. -/
theorem radial_cap_paired (D : Impulse.Data G η X) {L : ℝ} (hL : 0 < L) (h : X) :
    let H := G.product_regular.eikonal G.lt
    let v := G.restriction L .position (D.path h)
    let e (j : Fin 4) := ∑ ε, H.capIntegral ε L j (pairedInput D ε h)
    (∀ j, G.frameMap L (legField j) (D.path h) = e j) ∧
    (∃ F : Point 3 → ℂ, LocallyIntegrableOn F (openStrip 0 S) volume ∧
      D.P h = ofFunction volume (openStrip 0 S) F ∧
        F =ᵐ[(volume : Measure (Point 3)).restrict (openCylinder S L)] v) ∧
    (mulDist G.smooth_inv_lapse (∂_{direction (d := 3) 0} (ofFunction volume (openCylinder S L) v) :
      𝓓'(openCylinder S L, ℂ)) = ofFunction volume (openCylinder S L) (e 0)) ∧
    ∀ i : Fin 3, along (G.smooth_frame i) (ofFunction volume (openCylinder S L) v) =
      ofFunction volume (openCylinder S L) (e i.succ) := by
  intro H v e
  have he (j : Fin 4) : G.frameMap L (legField j) (D.path h) = e j := frame_paired D H L j h
  refine ⟨he,position_function D L h,?_,fun i => ?_⟩
  · rw [← he 0]
    exact G.frame_normal (D.path h) ((congrArg _ (D.position h)).symm.trans (D.velocity h))
  · rw [← he i.succ]
    exact G.frame_first hL.le (D.path h) i

end Curvature.ProductSlab.FixedPhase
