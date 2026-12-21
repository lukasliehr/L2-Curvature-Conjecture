import Curvature.Registration.Family.Member.Terminal
import Curvature.Registration.Family.Member.Tilt
import Curvature.Regional.Interior

/-!
# Joint energy and flux of one registered member

Lemma 125.16 (`st:fd188-2:member`). By `FamilyGeometry.physicalJet`
at order zero the ambient field in `fullFlux` is the pullback of
the rescaled physical curvature, also on the two caps. The graph
volume is the same one as in the absorbed balance. The factor of r
enters only when returning to the physical volume and observer.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Family.Base

open Harmonic (X)
open Regional (length energy flux)
open Extension.Classical (Choices Setup)

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η} (I : Base W F A)

theorem graph_energy :
    24 * ENNReal.ofReal I.belRegion.initialEnergy ≤
      ENNReal.ofReal F.CE * ENNReal.ofReal W.r *
        ∫⁻ p in I.G.U, W.ambientSq W.a p ∂W.dev.volume W.a := by
  have hc : ENNReal.ofReal I.belRegion.initialEnergy ≤ ENNReal.ofReal (F.CE/24) *
      ∫⁻ x in I.G.graphBase, I.G.graphSq 0 x ∂I.G.inducedA := by
    rw [I.bel_integral,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono_ae ((ae_restrict_mem I.G.graph_base_compact.measurableSet).mono
      fun _ hx => I.current_bound hx)
  have he : (24:ℝ≥0∞) * ENNReal.ofReal (F.CE/24) = ENNReal.ofReal F.CE := by
    rw [← ENNReal.ofReal_ofNat (n := 24),
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 24),mul_div_cancel₀ _ (by norm_num : (24:ℝ) ≠ 0)]
  have hh := (I.G.caps 0).2.trans_eq (W.scaled_integral W.a I.G.U)
  refine (mul_le_mul_right (hc.trans (mul_le_mul_right hh _)) _).trans_eq ?_
  rw [← mul_assoc,he,mul_assoc]

theorem member (hs : 2*M*η ≤ 1/2) (hb : 36 * Regional.bulkConstant (2*M) * η ≤ 1) :
    (1/2 : ℝ≥0∞) * I.fullFlux ^ 2 +
      (∫⁻ p in I.G.inner, W.leafSq W.b 0 p ∂W.leafVolume W.b) ≤
      ENNReal.ofReal F.CE * ENNReal.ofReal W.r *
        ∫⁻ p in I.G.U, W.ambientSq W.a p ∂W.dev.volume W.a :=
  I.joint.trans ((I.absorbed_extended hs hb).trans I.graph_energy)

theorem member_finite (hs : 2*M*η ≤ 1/2) (hb : 36 * Regional.bulkConstant (2*M) * η ≤ 1) :
    I.fullFlux < ⊤ ∧ (∫⁻ p in I.G.inner, W.leafSq W.b 0 p ∂W.leafVolume W.b) < ⊤ := by
  have h := (I.member hs hb).trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    ((W.ambientSq_bound _ W.left I.G.U).trans_lt ENNReal.ofReal_lt_top))
  refine ⟨?_,le_add_self.trans_lt h⟩
  by_contra! hh
  have ht := le_self_add.trans_lt h
  rw [top_le_iff.mp hh,ENNReal.top_pow (by decide),ENNReal.mul_top (by norm_num)] at ht
  exact lt_irrefl _ ht

end Curvature.Registration.Family.Base
