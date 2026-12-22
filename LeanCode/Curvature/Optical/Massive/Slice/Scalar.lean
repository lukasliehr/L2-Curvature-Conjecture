import Curvature.Optical.Planar.Multiplier.Tests
import Curvature.Initial.PlanarMultipliers.First

/-!
# Multiplication of continuous negative-order data by a bounded rough field

The curvature term in `st:a16-massive:slice` has a continuous coefficient
whose global L² norm need not be finite. Transpose the multiplier at
positive order. A compact scalar test moves to the other factor,
where it makes the curvature square integrable. The two duality
formulas then identify the transpose with the ordinary product.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Slice

open Sharp (X Cutoff)
open Sobolev (Hs Gradient HasWeakGradient)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply L1Loc Test schwartz)
open Initial.PlanarMultipliers
open Initial.ForcedStrip.Norms (Horizontal Represents testProduct testProduct_apply)
open Initial.ForcedStrip.Measurable (testMap)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {m k : X → ℂ} {s A B : ℝ} {g : X → Gradient 2 ℂ}

theorem compact_action (φ : Test 2 ℂ) (hs : s ∈ Ioo (0:ℝ) 1) :
    ∃ B, Nonempty (Action (⇑φ) s B) := by
  have ht : ContDiff ℝ 1 (⇑φ) := φ.contDiff.of_le (by simp)
  have hφ : First (⇑φ) :=
    ⟨ht,φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport,
      Sobolev.classicalGradient_memLp ht φ.hasCompactSupport 4⟩
  exact ⟨_,hφ.action ((abs_of_pos hs.1).trans_le hs.2.le)⟩

theorem compact_transpose {w : Horizontal (-s)} (hw : Represents k w)
    (φ : Test 2 ℂ) (T : Action (⇑φ) s B) :
    Represents (⇑φ * k) (T.transpose w) := by
  have hi : LocallyIntegrable (⇑φ * k) volume := by
    obtain ⟨h,_⟩ := hw
    exact locallyIntegrable_iff.mpr fun K hK =>
      IntegrableOn.continuousOn_mul φ.continuous.continuousOn (h.integrableOn_isCompact hK) hK
  refine ⟨hi,Subtype.ext (funext fun ψ => ?_)⟩
  rw [complexInjection_apply,L1Loc.injection_ofFunction,← Hs.bilinearDuality_action]
  let ξ := testProduct φ φ.contDiff ψ
  have he : T.op (testMap s ψ) = testMap s ξ := (T.test ψ).unique (core_rep s ξ)
  change Hs.bilinearDuality s 2 (T.transpose w) (testMap s ψ) = _
  rw [T.dual,he]
  change Hs.bilinearDuality s 2 w (Hs.ofSchwartz s (schwartz ξ)) = _
  rw [Hs.bilinearDuality_action,hw.action]
  apply integral_congr_ae
  exact .of_forall fun x => by
    simp only [ξ,testProduct_apply,smul_eq_mul,Pi.mul_apply]
    ring

theorem transpose_product (hs : s ∈ Ioo (0:ℝ) 1) {w : Horizontal (-s)}
    (hk : Continuous k) (hw : Represents k w) (T : Action m s A)
    {v : Horizontal s} (hv : Represents m v) : Represents (m * k) (T.transpose w) := by
  have hi : LocallyIntegrable (m * k) volume := by
    rw [mul_comm]
    obtain ⟨h,_⟩ := hv
    exact locallyIntegrable_iff.mpr fun K hK =>
      IntegrableOn.continuousOn_mul hk.continuousOn (h.integrableOn_isCompact hK) hK
  refine ⟨hi,Subtype.ext (funext fun φ => ?_)⟩
  obtain ⟨_,⟨U⟩⟩ := compact_action φ hs
  have hφ : MemLp (⇑φ * k) 2 volume :=
    (φ.continuous.mul hk).memLp_of_hasCompactSupport φ.hasCompactSupport.mul_right
  have he : T.op (testMap s φ) = U.op v := by
    have hu := U.positive hs.1.le hv
    rw [mul_comm] at hu
    exact (T.test φ).unique hu
  rw [complexInjection_apply,L1Loc.injection_ofFunction,← Hs.bilinearDuality_action]
  change Hs.bilinearDuality s 2 (T.transpose w) (testMap s φ) = _
  rw [T.dual,he,← U.dual,dual_integral hs.1.le hφ (compact_transpose hw φ U)]
  apply integral_congr_ae
  filter_upwards [physical hs.1.le hv] with x hx
  rw [hx,Pi.mul_apply,Pi.mul_apply,smul_eq_mul]
  ring

open Sharp.Fractional (cost cost_pos)

theorem rough_product (χ : Cutoff) (hs : s ∈ Ioo (0:ℝ) 1)
    (hm : MemLp m ⊤ volume) (hg : MemLp g 2 volume) (hD : HasWeakGradient ⊤ m g)
    {v : Horizontal s} (hv : Represents m v) (hk : Continuous k)
    {w : Horizontal (-s)} (hw : Represents k w) :
    ∃ u : Horizontal (-s), Represents (m * k) u ∧
      ‖u‖ ≤ cost s * ((eLpNorm m ⊤ volume).toReal + (eLpNorm g 2 volume).toReal) * ‖w‖ := by
  let L := cost s * ((eLpNorm m ⊤ volume).toReal + (eLpNorm g 2 volume).toReal)
  have hl : 0 ≤ L := mul_nonneg (cost_pos hs).le (by positivity)
  have ht : Nonempty (Action m s L) := by
    refine extend hm hs.1.le hl ?_
    intro φ
    obtain ⟨u,hu,hn⟩ := Sharp.multiplier_Hs χ hs hm hg hD (testMap s φ)
    exact ⟨u,represents hs.1.le (hu.trans ((physical hs.1.le (core_rep s φ)).mono fun x h =>
      congrArg (m x * ·) h)),hn⟩
  obtain ⟨T⟩ := ht
  exact ⟨_,transpose_product hs hk hw T hv,T.transpose_bound w⟩

end Curvature.Optical.Massive.Slice
