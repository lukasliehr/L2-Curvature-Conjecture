import Curvature.Optical.Buffer.AngularCap
import Curvature.Optical.MassiveShear.Estimates.Split

/-!
# Localized shear estimates of a prepared angular cap

Definition `st:fd115-2:shear-estimates`. The split `(X,V) = (𝔻₂+i)⁻¹F_τ` exists on every cut of the
slab, and the cut fields `X° = ιX + (1-ι)χ̂` and `Y° = ιY` with `Y = χ̂ - X` satisfy the bounds with
a constant `C` which is an argument. Only the prepared buffer enters. So one split serves every
frequency, aperture and power list. Tensors of an angle are extended by zero on `T` and on the
normal of that angle, and their observer length is the spatial Hilbert length.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Buffer

open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open NormalFoliation.OrientedVolume (PositiveAtlas single)
open PhaseSlab (chiHat size slabVolume)

namespace BufferSlab

variable {S Λ : ℝ} (B : BufferSlab S Λ)

/-- The slab and the phase of a buffer with the standard orientation of `ℝ³`. -/
def geometry : MassiveShear.Geometry S where
  toOpticalSlab := B.toOpticalSlab
  le_one := B.S_le
  o := .ofAtlas B.slab (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (single (chart_mem_maximalAtlas (0 : Space)) rfl)
  vacuum := B.vacuum
  maximal := B.maximal

variable (ι : Space → ℝ) (U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ)

/-- The field `X° = ιX + (1-ι)χ̂`. -/
def innerShear (p : ℝ × Space) (θ : Sphere) : (ℝ × Space) [×2]→L[ℝ] ℝ :=
  ι p.2 • U p θ + (1 - ι p.2) • two (chiHat B.phase p θ)

/-- The field `Y° = ιY` with `Y = χ̂ - X`. -/
def restShear (p : ℝ × Space) (θ : Sphere) : (ℝ × Space) [×2]→L[ℝ] ℝ :=
  ι p.2 • (two (chiHat B.phase p θ) - U p θ)

/-- `X° + Y° = χ̂` at every point and angle. -/
theorem innerShear_add_restShear (p : ℝ × Space) (θ : Sphere) :
    B.innerShear ι U p θ + B.restShear ι U p θ = two (chiHat B.phase p θ) := by
  rw [innerShear,restShear]
  module

/-- The split on every cut and the bounds of `st:fd115-2:shear-estimates` for the real fields
`X = U` and `Z = iV`. The angles `α,σ` and the exponents `4,6` are arbitrary, and the constant
does not depend on them. -/
structure ShearBounds (η C : ℝ) (Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ) : Prop where
  split : B.geometry.ShearSplit U Z
  /-- `‖X°‖_∞ + ‖X°_α‖_{own,α,2} + ‖X°_α‖_{own,α,6} ≤ Cη`. -/
  inner : ∀ α : Sphere,
    (⨆ p ∈ Icc 0 S ×ˢ (univ : Set Space), ⨆ σ, ‖size B.slab p (B.innerShear ι U p σ)‖ₑ) +
      B.ownNorm 2 α (fun p => ‖size B.slab p (B.innerShear ι U p α)‖ₑ) +
        B.ownNorm 6 α (fun p => ‖size B.slab p (B.innerShear ι U p α)‖ₑ) ≤ ENNReal.ofReal (C*η)
  /-- The own-face bounds of `Y°_α`. -/
  rest_two : ∀ α : Sphere,
    B.ownNorm 2 α (fun p => ‖size B.slab p (B.restShear ι U p α)‖ₑ) ≤ ENNReal.ofReal (C*η)
  rest_six : ∀ α : Sphere,
    B.ownNorm 6 α (fun p => ‖size B.slab p (B.restShear ι U p α)‖ₑ) ≤ ENNReal.ofReal (C*η)
  /-- The bound of `Y°_α` in `L⁶(dV)`. -/
  rest_volume : ∀ α : Sphere,
    eLpNorm (fun p => size B.slab p (B.restShear ι U p α)) 6 (slabVolume B.slab) ≤
      ENNReal.ofReal (C*η)
  /-- `‖Y°_α - Y°_σ‖_{L^q(dV)} ≤ Cη|α - σ|` for `q = 4,6`. -/
  rest_increment : ∀ q : ℝ≥0∞, q = 4 ∨ q = 6 → ∀ α σ : Sphere,
    eLpNorm (fun p => size B.slab p (B.restShear ι U p α - B.restShear ι U p σ)) q
      (slabVolume B.slab) ≤ ENNReal.ofReal (C*η*‖(α : Space) - σ‖)

/-- The estimates hold for the split, with a constant `C > 0`. -/
def ShearEstimates (η C : ℝ) : Prop := 0 < C ∧ ∃ U Z, B.ShearBounds ι U η C Z

variable {B ι U} {η C C' : ℝ} {Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ}

/-- The bounds are monotone in the constant. -/
theorem ShearBounds.mono (H : B.ShearBounds ι U η C Z) (hη : 0 ≤ η) (hC : C ≤ C') :
    B.ShearBounds ι U η C' Z := by
  have h := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC hη)
  exact ⟨H.split,fun α => (H.inner α).trans h,fun α => (H.rest_two α).trans h,
    fun α => (H.rest_six α).trans h,fun α => (H.rest_volume α).trans h,
    fun q hq α σ => (H.rest_increment q hq α σ).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hη) (norm_nonneg _)))⟩

theorem ShearEstimates.mono (H : B.ShearEstimates ι η C) (hη : 0 ≤ η) (hC : C ≤ C') :
    B.ShearEstimates ι η C' := by
  obtain ⟨h₀,U,Z,hb⟩ := H
  exact ⟨h₀.trans_le hC,U,Z,hb.mono hη hC⟩

end BufferSlab

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p₀ : Initial.Annulus.Parameters A} {P : Preparation p₀}

/-- Definition `st:fd115-2:shear-estimates` on a record of `st:fd115-2:notation`, with its cutoff
ι and its size η. -/
def AngularCap.ShearEstimates {F : CapChoices} {S h η I₀ cs : ℝ} {j : ℕ}
    (D : AngularCap P F S h η I₀ cs j) (C : ℝ) : Prop :=
  D.toBufferSlab.ShearEstimates P.ι η C

/-- Records formed from one buffer have the same estimates, for all frequencies, apertures and
power lists. -/
theorem AngularCap.shearEstimates_iff {F F' : CapChoices} {S h h' η I₀ I₀' cs cs' : ℝ} {j j' : ℕ}
    {D : AngularCap P F S h η I₀ cs j} {D' : AngularCap P F' S h' η I₀' cs' j'}
    (he : D.toBufferSlab = D'.toBufferSlab) (C : ℝ) :
    D.ShearEstimates C ↔ D'.ShearEstimates C := by
  rw [ShearEstimates,ShearEstimates,he]

end Curvature.Optical.Buffer
