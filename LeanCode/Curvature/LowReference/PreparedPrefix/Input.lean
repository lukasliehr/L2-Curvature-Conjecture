import Curvature.Aggregation.PrefixData.Initial
import Curvature.Aggregation.PrefixData.Sections
import Curvature.LowReference.Choices.Guarantees

/-!
# The input of a normal record in the bases of its charts

For `st:fd180-5:prepared`. The exterior bounds of a normal record contain the `C¹` path of `1 - n`
in the sum norm. So every normal record has the inputs of `st:fd152-2:inputs` with the sizes
`(m,η,β)`, without a further hypothesis. The projection bases of transported charts on these inputs
are positive in the spatial frame of the product. The bases of the minus sign define an input of
`st:zp-s147:prefix-data` on the same product. If the charts have common bases for the pairs
`(+,-ω)` and `(-,ω)`, the projection bases of this input are those of the charts for both signs.
-/

open Set
noncomputable section
set_option synthInstance.maxSize 2048

universe u

namespace Curvature.LowReference.PreparedPrefix

open Aggregation.PrefixData
open Angular (Space Sphere)
open Initial.Annulus (Parameters)
open NormalRecord (Low Multipliers Record)
open Optical.NormalData (Sign plus minus)
open Strategy.NormalGraph (prefixConstant)
open Strategy.Provisional

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

section Record
variable {L : Low p} {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε)

/-- `1 - n` is a `C¹` path in the sum of the `L⁶` and gradient norms on `[0,S]`, with one-sided
derivatives at the caps. -/
theorem lapse_path : N.datum.LapsePath := by
  obtain ⟨w,hw,hv,-⟩ := N.outputs.path
  exact ⟨w,hw,hv⟩

/-- The inputs of `st:fd152-2:inputs` on the product of the record, with the sizes `(m,η,β)`. -/
abbrev inputs : Inputs L.choices N.datum.input N.datum.threshold N.S μ.d (N.q.sizes N.unit) :=
  N.datum.inputs N.unit N.exteriorData (lapse_path N)

/-- The transported charts of `st:fd152-4:paths` on the product of the record, for its normal
comparison `2e^{2d_*}`. -/
abbrev Charts := (inputs N).Qualitative (Λ := prefixConstant μ.d) N.datum.compared

variable {N} (R : Charts N)

/-- The projection bases of the minus sign are positive in the spatial frame of the product. -/
theorem basis_positive (θ : Sphere) :
    0 < planeSign N.datum.framed θ (R.plane minus θ 0) (R.plane minus θ 1) := by
  have h : UniformDatum N.datum.geometry.transported (prefixConstant μ.d) :=
    (inputs N).uniformDatum N.datum.compared
  refine (positive_iff_sign N.datum.geometry h (σ := minus) (ν := θ.val) (fun x hx => ?_)
    (R.plane minus θ) (R.graphChart minus θ) fun x => ?_).mp (R.positive minus θ)
  · have h₁ := N.datum.cap_values.v minus x θ
    rw [(L.choices.U_graph N.datum.input N.datum.threshold).2.2.1 x hx] at h₁
    refine h₁.trans (congrArg (fun ν : Sphere => -inner ℝ x ν.val) ?_)
    exact seedArgument_minus θ
  · exact (R.graph_symm minus θ 0 (zero_time N.datum.geometry.transported) x).trans
      (congrArg (graphLabels N.datum.geometry.transported minus (R.plane minus θ))
        (h.back_zero minus θ x))

end Record

section Input
variable {C : BaseChoices p} {μ : Multipliers C.low} {ε : ℝ} {N : Record.{u} μ ε} (R : Charts N)
    (h₁ : μ.d ≤ C.tolerance) (h₂ : N.q.η ≤ C.optical) (h₃ : N.q.β ≤ C.energy)

/-- The input on the product of the record, with the projection bases of the charts for the minus
sign. -/
def input : Base.{u} C μ ε where
  record := N
  distortion := h₁
  optical := h₂
  energy := h₃
  basis θ := R.plane minus θ
  oriented := basis_positive R

/-- With common bases of the reflected pairs the projection bases of the input are those of the
charts, for both signs. -/
theorem input_plane (h : R.CommonBases) : (input R h₁ h₂ h₃).plane = R.plane := by
  funext σ θ
  refine DFunLike.ext _ _ fun i => Subtype.ext ?_
  refine (signedBasis_apply _ σ θ i).trans ?_
  change ((R.plane minus (seedArgument σ θ) i : Angular.planeAt (seedArgument σ θ)) : Space) = _
  rcases Optical.NormalData.signs σ with rfl | rfl
  · rw [seedArgument_plus]
    exact (h θ i).symm
  · rw [seedArgument_minus]

end Input

end Curvature.LowReference.PreparedPrefix
