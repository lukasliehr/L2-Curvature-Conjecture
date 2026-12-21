import Curvature.Regional.Norms
import Curvature.Regional.Atoms

/-!
# The volume bound on either unit slab

For `st:global-maximal:regional-estimate`, restrict the tensor length
to D before coarea. Every time slice, even a cap, is bounded by the
supremum defining the energy. The passage to volume uses n ≤ 1 and
the actual interval of length one.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Regional

open Registration
local notation "b₄" => (EuclideanSpace.basisFun (Fin 4) ℝ)
local notation "b₃" => (EuclideanSpace.basisFun (Fin 3) ℝ)
variable {terminal : Bool} (R : UnitSlab terminal) {m : ℕ}

local instance sliceCountable (s : R.J) : SecondCountableTopology (R.Slice s) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

abbrev slice (s : ℝ) : Measure R.M := R.cartan.slab.slice b₃ s

theorem unit_volume : volume R.J.carrier = 1 := by
  rw [R.cartan.interval,Real.volume_Icc]
  cases terminal <;> norm_num [UnitTime.first,UnitTime.left,UnitTime.right]

theorem volume_bound {f : R.M → ℝ≥0∞} (hf : Measurable f) {B : ℝ → ℝ≥0∞}
    (hs : ∀ s : R.J, (∫⁻ p, f p ∂slice R s.val) ≤ B s.val) :
    (∫⁻ p, f p ∂R.dV) ≤ ∫⁻ s in R.J.carrier, B s := by
  have he : R.dV = R.cartan.slab.dV b₄ := rfl
  rw [he,R.cartan.slab.coarea b₄ b₃ hf]
  refine setLIntegral_mono' R.J.connected.measurableSet fun s ht => ?_
  refine le_trans (lintegral_mono ?_) (hs ⟨s,ht⟩)
  intro p
  apply mul_le_of_le_one_right'
  exact (ENNReal.ofReal_le_ofReal (R.cartan.lapse_le p)).trans_eq ENNReal.ofReal_one

variable {R} {D : Set R.M} {W : Field R (m+1)}

theorem slice_bound (hw : ContinuousFieldOn R W D) (hd : MeasurableSet D) (s : R.J) :
    (∫⁻ p, ‖D.indicator (length R W) p‖ₑ ^ 2 ∂slice R s.val) ≤ energy R W D ^ 2 := by
  have hm := measurable_mask hd hw.norm
  rw [slice,R.cartan.slab.lintegral_slice b₃ s (hm.enorm.pow_const 2)]
  have he : D.indicator (length R W) ∘ R.j s =
      (R.j s ⁻¹' D).indicator (length R W ∘ R.j s) := rfl
  change (∫⁻ p, ‖(D.indicator (length R W) ∘ R.j s) p‖ₑ ^ 2 ∂R.μ s) ≤ _
  rw [he,← two_square,eLpNorm_indicator_eq_eLpNorm_restrict (show MeasurableSet (R.j s ⁻¹' D) from hd.preimage measurable_subtype_coe)]
  have hle : eLpNorm (length R W ∘ R.j s) 2 ((R.μ s).restrict (R.j s ⁻¹' D)) ≤ energy R W D :=
    le_iSup_of_le s le_rfl
  exact pow_le_pow_left₀ zero_le hle 2

theorem bulk_le (hw : ContinuousFieldOn R W D) (hd : MeasurableSet D) :
    bulk R W D ≤ energy R W D := by
  apply le_of_square
  rw [bulk,← eLpNorm_indicator_eq_eLpNorm_restrict hd,two_square]
  refine (volume_bound R ((measurable_mask hd hw.norm).enorm.pow_const 2)
    (B := fun _ => energy R W D ^ 2) (slice_bound hw hd)).trans_eq ?_
  rw [setLIntegral_const,unit_volume R,mul_one]

end Curvature.Regional
