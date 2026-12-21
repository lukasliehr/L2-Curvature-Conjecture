import Curvature.Restart.WeightedData.Norms
import Curvature.Restart.WeightedData.Comparison

/-!
# Compact exterior energy and comparison

Work pointwise before applying the comparison to the two real
integrals on the full exterior. No time derivatives are required.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {R A Λ : ℝ} {g k : X → Mat} {m : X → ℝ} {x : X}

theorem continuous_density (hg : ContDiffOn ℝ ∞ g (exterior R))
    (hk : ContDiffOn ℝ ∞ k (exterior R)) (hp : ∀ x ∈ exterior R, (g x).PosDef)
    (hm : Multiplier R A m) : ContinuousOn (density g k m) (exterior R) := by
  have ha : RicciCoordinates.Metric₂ g (exterior R) :=
    ⟨(exterior R).isOpen,hg.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2),
      fun x hx => Matrix.isHermitian_iff_isSymm.mp (hp x hx).isHermitian,
      fun x hx => (hp x hx).det_pos.ne'⟩
  have hI (i j) := (RicciCoordinates.coord_regular ha.inverse_regular i j).continuousOn
  have hh (i : Idx × Idx × Idx × Idx) : ContinuousOn (fun x => Harray g x i) (exterior R) :=
    (Transport.smooth_H hg _ _ _ _).continuousOn
  have hK (i : Idx × Idx × Idx) : ContinuousOn (fun x => Karray k x i) (exterior R) :=
    (Transport.smooth_K hk _ _ _).continuousOn
  have hz : ContinuousOn (ζ m) (exterior R) :=
    hm.smooth.continuousOn.div Weighted.weight_smooth.continuous.continuousOn
      fun x _ => (Weighted.weight_pos x).ne'
  refine ((hm.smooth.continuousOn.pow 2).mul (ContinuousOn.add ?_ ?_)).add
    ((hz.pow 2).mul (continuous_Usq hg hk))
  · unfold pairK
    repeat' refine continuousOn_finsetSum _ fun _ _ => ?_
    exact ((((hI _ _).mul (hI _ _)).mul (hK _)).mul (hK _))
  · unfold pairH
    repeat' refine continuousOn_finsetSum _ fun _ _ => ?_
    exact (((((hI _ _).mul (hI _ _)).mul (hI _ _)).mul (hh _)).mul (hh _))

theorem integrable_density (hg : ContDiffOn ℝ ∞ g (exterior R))
    (hk : ContDiffOn ℝ ∞ k (exterior R)) (hp : ∀ x ∈ exterior R, (g x).PosDef)
    (hm : Multiplier R A m) : Integrable (density g k m) (vol (exterior R)) := by
  refine integrable_supported (continuous_density hg hk hp hm)
    ⟨tsupport m,hm.compact,hm.support,fun y _ hy => ?_⟩
  simp [density,ζ,image_eq_zero_of_notMem_tsupport hy]

theorem energy_comparison (hg : ContDiffOn ℝ ∞ g (exterior R))
    (hk : ContDiffOn ℝ ∞ k (exterior R)) (hp : RicciCoordinates.Comparable (exterior R) Λ g)
    (hm : Multiplier R A m) :
    Λ⁻¹ ^ 3 * sizeSq R g k m ≤ energy R g k m ∧ energy R g k m ≤ Λ^3 * sizeSq R g k m := by
  have hh := integrable_density hg hk hp.positive hm
  have hi := integrable_sizeSq hg hk hm
  unfold energy sizeSq
  rw [← integral_const_mul,← integral_const_mul]
  exact ⟨integral_mono_ae (hi.const_mul _) hh ((ae_restrict_mem (exterior R).isOpen.measurableSet).mono
    fun _ hx => (energy_density_bounds hp k m hx).1),integral_mono_ae hh (hi.const_mul _)
      ((ae_restrict_mem (exterior R).isOpen.measurableSet).mono fun _ hx =>
        (energy_density_bounds hp k m hx).2)⟩

end Curvature.Restart.Exterior
