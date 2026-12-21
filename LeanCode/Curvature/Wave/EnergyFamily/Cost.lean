import Curvature.Wave.SobolevEnergy.Basic

/-!
# The supremum of the half divergence

In `st:fd029-1:energy-family`, time continuity in the spatial supremum
norm bounds the combined coefficient over the entire slab.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace BoundedContinuousFunction
noncomputable section

namespace Curvature.Wave

variable {d : ℕ} {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def familyCorrection (a' : ℝ → E) (b' : Fin d → ℝ → E) (t : ℝ) : E :=
  (1/2 : ℝ) • (a' t + ∑ j, b' j t)

def familyCost (T : ℝ) (a' : ℝ → Eucl d →ᵇ E) (b' : Fin d → ℝ → Eucl d →ᵇ E) : ℝ :=
  sSup ((fun p : Point d => ‖familyCorrection a' b' p.1 p.2‖) '' slab T)

private theorem correction_continuous
    {A : ℝ → E} {B : Fin d → ℝ → E}
    (ha : ContinuousOn A (Icc 0 T)) (hb : ∀ j, ContinuousOn (B j) (Icc 0 T)) :
    ContinuousOn (fun t => ‖(1/2 : ℝ) • (A t + ∑ j, B j t)‖) (Icc 0 T) :=
  (continuousOn_const.smul (ha.add (continuousOn_finsetSum _ fun j _ => hb j))).norm

variable {a' : ℝ → Eucl d →ᵇ E} {b' : Fin d → ℝ → Eucl d →ᵇ E}

theorem familyCorrection_le (ha : ContinuousOn a' (Icc 0 T))
    (hb : ∀ j, ContinuousOn (b' j) (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖familyCorrection a' b' t‖ ≤ familyCost T a' b' := by
  have hc : ContinuousOn (fun t => ‖familyCorrection a' b' t‖) (Icc 0 T) :=
    correction_continuous (E := Eucl d →ᵇ E) (A := a') (B := b') ha hb
  obtain ⟨C,hC⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  have hs : BddAbove ((fun p : Point d => ‖familyCorrection a' b' p.1 p.2‖) '' slab T) := by
    refine ⟨C,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    exact ((familyCorrection a' b' p.1).norm_coe_le_norm p.2).trans
      (hC (mem_image_of_mem _ hp))
  have h (x : Eucl d) : ‖familyCorrection a' b' t x‖ ≤ familyCost T a' b' :=
    le_csSup hs (mem_image_of_mem _ (show (t,x) ∈ slab T from ht))
  exact (BoundedContinuousFunction.norm_le ((norm_nonneg _).trans (h 0))).mpr h

end Curvature.Wave
