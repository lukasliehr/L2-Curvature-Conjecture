import Curvature.Regional.Balance.Basic
import Curvature.ScalarRegion.ClosedCuts.Germs

/-!
# Pullback of a full reference phase to a comparison chart

Lemma 120.15 (`st:a20-low-transfer-masks:balance`). The generator
is obtained by raising the pulled-back differential and multiplying
by the given null lapse. The metric identity takes this vector to
the prescribed generator also on the upper time face.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Regional.Balance.Chart
open Registration ScalarRegion
open Bel (ChartPoint ChartSpace Region ChartSmooth)
open Angular (Sphere)
local notation "L₄" => 𝓡∂ 4
local notation "D₄" => 𝓘(ℝ,ChartPoint)

variable {terminal : Bool} {R : UnitSlab terminal} {B : Region}
    (A : Chart R B) (P : UnitPhase R) (θ : Sphere) {z : ChartPoint}

theorem scalar_pull {f : R.M → ℝ} (hf : SmoothScalar L₄ f) : ChartSmooth B.O (f ∘ A.Y) := by
  intro p hp
  let a := A.Y p
  have ha := mem_extChartAt_source (I := L₄) a
  obtain ⟨g,U,hg⟩ := hf a a ha
  obtain ⟨G,V,hV,hv,hG,he⟩ := A.germs p hp a ha
  have hw : A.Y ⁻¹' (extChartAt L₄ a).source ∈ 𝓝[B.O] p :=
    A.smooth.continuousOn p hp |>.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds a)
  obtain ⟨W,hW,hp',hs⟩ := mem_nhdsWithin.mp hw
  refine ⟨g ∘ G,(V ∩ G ⁻¹' U) ∩ W,
    (hG.continuousOn.isOpen_inter_preimage hV hg.isOpen).inter hW,⟨⟨hv,?_⟩,hp'⟩,
    (hg.smooth.comp (hG.mono inter_subset_left) inter_subset_right).mono inter_subset_left,?_⟩
  · rw [mem_preimage,he ⟨hp,hv⟩]
    exact hg.mem
  · intro q hq
    have H : G q = extChartAt L₄ a (A.Y q) := he ⟨hq.1,hq.2.1.1⟩
    rw [Function.comp_apply,H]
    exact hg.agrees _ (hs ⟨hq.2.2,hq.1⟩) (H ▸ hq.2.1.2)

def generator (p : ChartPoint) :=
  P.b θ (A.Y p) • (B.g p).inverse (fderivWithin ℝ (P.u θ ∘ A.Y) B.O p)

theorem generator_push (hz : z ∈ B.O) :
    A.dY z (A.generator P θ z) = P.L θ (A.Y z) := by
  have hd := mfderiv_comp_mfderivWithin z ((P.setting θ).smooth_u.mdifferentiable _)
    ((A.smooth z hz).mdifferentiableWithinAt (by simp)) (B.unique z hz).uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin] at hd
  apply R.C.metric.nondegenerate
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := (A.invertible hz).surjective v
  have hh : fderivWithin ℝ (P.u θ ∘ A.Y) B.O z w =
      (P.b θ (A.Y z))⁻¹ * R.g (A.Y z) (P.L θ (A.Y z)) (A.dY z w) :=
    (DFunLike.congr_fun hd w).trans (P.differential _ _ _)
  change R.g (A.Y z) (A.dY z (A.generator P θ z)) (A.dY z w) = _
  erw [A.metric z hz]
  rw [generator,map_smul,smul_apply,smul_eq_mul,(B.invertible hz).self_apply_inverse,hh,
    mul_inv_cancel_left₀ (P.positive θ _).ne']

def phase : Bel.Phase B where
  u := P.u θ ∘ A.Y
  b := P.b θ ∘ A.Y
  L := A.generator P θ
  smoothu := A.scalar_pull (P.setting θ).smooth_u
  smoothb := A.scalar_pull (P.setting θ).smooth_b
  smoothL := by
    intro p hp
    have hi : Germ B.O p (fun q => (B.g q).inverse) := by
      obtain ⟨U,G,hu,hG,he,_⟩ := B.metric p hp
      exact ⟨fun q => (G q).inverse,U,hG.isOpen,hu,hG.smooth_inverse,
        fun _ h => congrArg ContinuousLinearMap.inverse (he h)⟩
    exact Germ.smul (A.scalar_pull (P.setting θ).smooth_b p hp)
      (Germ.apply hi (Germ.derivative (A.scalar_pull (P.setting θ).smooth_u p hp) B.unique))
  positive := fun _ _ => P.positive θ _
  null := by
    intro p hp
    change B.g p (A.generator P θ p) (A.generator P θ p) = 0
    rw [← A.metric p hp]
    change R.g (A.Y p) (A.dY p (A.generator P θ p)) (A.dY p (A.generator P θ p)) = 0
    rw [A.generator_push P θ hp,P.null]
  differential := by
    intro p hp X
    change fderivWithin ℝ (P.u θ ∘ A.Y) B.O p X =
      (P.b θ (A.Y p))⁻¹ * B.g p (A.generator P θ p) X
    rw [generator,map_smul,smul_apply,smul_eq_mul,(B.invertible hp).self_apply_inverse,
      inv_mul_cancel_left₀ (P.positive θ _).ne']
  normalized := by
    intro p hp
    change -B.g p (B.T p) (A.generator P θ p) = 1
    rw [B.symm hp,← A.metric p hp,A.observer p hp]
    change -R.g (A.Y p) (A.dY p (A.generator P θ p)) (R.T (A.Y p)) = 1
    rw [A.generator_push P θ hp,P.normalized,neg_neg]

theorem phase_push (hz : z ∈ B.O) :
    A.dY z ((A.phase P θ).L z) = P.L θ (A.Y z) := A.generator_push P θ hz

end Curvature.Regional.Balance.Chart
