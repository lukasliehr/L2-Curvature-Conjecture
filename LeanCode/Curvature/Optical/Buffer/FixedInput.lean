import Curvature.Optical.Buffer.Angular.PhaseBox
import Curvature.Optical.Buffer.Basic
import Curvature.Optical.PhaseSlab.AngularObjects
import Curvature.Optical.PhaseSlab.CutWeights
import Curvature.Optical.PhaseSlab.ScreenFields

/-!
# Physical fixed-cap inputs

Definition `st:fm136-5:fixed-input`. The quantitative choices are a separate record, made before the
slab and before spectral data. An input consists of a buffer input at `A = 2`, `C_𝒜 = 2√2`, the cut
weights on the same phase and cutoff, and the bounds for `c = b⁻¹τ`, `b⁻¹` and `N` with Borel maps
`J_ν` which linearize the increments of the normal on the inner region.
-/

open MeasureTheory Set Manifold
open scoped ENNReal ContDiff Manifold
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Buffer

open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open Dispersive (angularD)
open Initial.SelectedAngular (roundSize)
open PhaseSlab (amplitude roundH length₁ length₂ normalD normalH)
open Sobolev (axis)

/-- The quantitative choices of a fixed-cap input: the seed size `I₀`, the comparison constant
`Λ_g`, the radius `R_*`, the cutoff ι, the constants `C₀,C_K` of the cut weights, `H ≥ 1` and
`0 < c_F ≤ 1/2`. -/
structure FixedChoices where
  I₀ : ℝ
  Λ : ℝ
  R : ℝ
  ι : Space → ℝ
  C₀ : ℝ
  CK : ℝ
  H : ℝ
  cF : ℝ
  one_le_H : 1 ≤ H
  cF_mem : cF ∈ Ioc (0:ℝ) (1/2)

/-- The inner region `D_in = [0,S] × {|x| ≤ 2R}`. -/
def innerRegion (S R : ℝ) : Set (ℝ × Space) := Icc 0 S ×ˢ Metric.closedBall 0 (2*R)

/-- A fixed-cap input for the choices `q` on `[0,S] × ℝ³` with smallness `η`. The norms `ownNorm`
and `secNorm` are the suprema of the `L²(dt dA_t)` norms over the faces and of the `L²(dA_t)` norms
over the sections at the first angle. The bound `|b-1| ≤ κ₀/2` with `κ₀ = 1/64` is part of `cut`,
and `c = b⁻¹τ = -□u` holds for every increasing phase, see `wave`. -/
structure FixedInput (q : FixedChoices) (S η : ℝ) extends
    BufferInput S q.Λ 2 q.I₀ (2*√2) η q.R where
  η_mem : η ∈ Ioc (0:ℝ) 1
  cutoff : ι = q.ι
  /-- Field (W). -/
  cut : PhaseSlab.CutInput toOpticalSlab q.Λ q.ι q.C₀ q.CK q.cF η
  /-- Field (A). The supremum and the face norm of `c`. -/
  amplitude_le : ∀ t ∈ Icc 0 S, ∀ x θ, |amplitude phase (t,x) θ| ≤ q.H*η
  amplitude_face : ∀ θ, toOpticalSlab.ownNorm 2 θ (fun p => ‖amplitude phase p θ‖ₑ) ≤
    ENNReal.ofReal (q.H*η)
  /-- The first two round angular derivatives of `b⁻¹` and `N` off the inner region. -/
  outside : ∀ t ∈ Icc 0 S, ∀ x : Space, 2*q.R < ‖x‖ → ∀ θ : Sphere,
    (length₁ (.mul ℝ ℝ) (angularD (fun ν => (toBufferSlab.b (t,x) ν)⁻¹) θ) ≤ q.H ∧
      length₂ (.mul ℝ ℝ) (roundH (fun ν => (toBufferSlab.b (t,x) ν)⁻¹) θ) ≤ q.H) ∧
    length₁ (slab.slice (t,x)) (normalD phase (t,x) θ) ≤ q.H ∧
      length₂ (slab.slice (t,x)) (normalH phase (t,x) θ) ≤ q.H
  chord : ∀ t ∈ Icc 0 S, ∀ x (θ ν : Sphere),
    slab.length (t,x) (toBufferSlab.N (t,x) θ - toBufferSlab.N (t,x) ν) ≤
      q.H * ‖(θ : Space) - ν‖
  /-- The Borel maps `J_ν` from `ℝ³` to the slice tangent spaces. -/
  J : Sphere → ℝ × Space → Space →L[ℝ] Space
  J_borel : ∀ ν, Measurable ((Icc (0:ℝ) S ×ˢ (univ : Set Space)).restrict (J ν))
  J_le : ∀ ν, ∀ t ∈ Icc 0 S, ∀ x,
    √(∑ i, slab.slice (t,x) (J ν (t,x) (axis i)) (J ν (t,x) (axis i))) ≤ q.H
  /-- The linearized chord on the inner region. -/
  linearized : ∀ (θ ν : Sphere) (δ : ℝ), 0 < δ → ‖(θ : Space) - ν‖ ≤ δ → δ ≤ q.cF →
    toOpticalSlab.secNorm 2 θ ((innerRegion S q.R).indicator fun p => ENNReal.ofReal
      (slab.length p (toBufferSlab.N p θ - toBufferSlab.N p ν - J ν p ((θ : Space) - ν)))) ≤
        ENNReal.ofReal (q.H*η*δ^2)
  /-- The increments of `b⁻¹` on the inner region and of `c`. -/
  increments : ∀ (θ ν : Sphere) (δ : ℝ), 0 < δ → ‖(θ : Space) - ν‖ ≤ δ → δ ≤ q.cF →
    toOpticalSlab.secNorm 2 θ ((innerRegion S q.R).indicator fun p =>
        ‖(toBufferSlab.b p θ)⁻¹ - (toBufferSlab.b p ν)⁻¹‖ₑ) +
      toOpticalSlab.secNorm 2 θ (fun p => ‖amplitude phase p θ - amplitude phase p ν‖ₑ) ≤
        ENNReal.ofReal (q.H*η*δ)

namespace FixedInput

variable {q : FixedChoices} {S η : ℝ} (D : FixedInput q S η)

theorem H_pos (q : FixedChoices) : 0 < q.H := zero_lt_one.trans_le q.one_le_H

/-- `|b-1| ≤ κ₀/2` with `κ₀ = 1/64`. -/
theorem b_near {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) (θ : Sphere) :
    |D.b (t,x) θ - 1| ≤ (1/64)/2 := D.cut.β_le t ht x θ

include D in
/-- The cutoff is one for `|x| ≤ R_*` and zero for `|x| ≥ 2R_*`. -/
theorem cutoff_spec (x : Space) : (‖x‖ ≤ q.R → q.ι x = 1) ∧ (2*q.R ≤ ‖x‖ → q.ι x = 0) :=
  D.cutoff ▸ ⟨D.ι_one x,D.ι_zero x⟩

/-- `c = -□_g u` for `c = b⁻¹τ`. -/
theorem wave {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (θ : Sphere) :
    amplitude D.phase p θ = -SlabCalculus.box D.slab (D.phase.phase θ) p := by
  rw [box_phase D.phase θ hp,neg_neg]

/-- The initial seed is `I₀`-close to `x·ω` in `C²(𝕊²)`. -/
theorem seed (x : Space) : roundSize (fun z : Space × Sphere => D.u (0,z.1,z.2) -
    inner ℝ z.1 (z.2 : Space)) x ≤ ENNReal.ofReal q.I₀ := D.aligned.seed x

end FixedInput
end Curvature.Optical.Buffer
