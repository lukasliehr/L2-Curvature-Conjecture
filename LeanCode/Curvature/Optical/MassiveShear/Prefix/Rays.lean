import Curvature.Optical.Buffer.Angular.Ordinary
import Curvature.Optical.MassiveShear.Estimates.FaceMeasure
import Curvature.Optical.MassiveShear.Prefix.Selected

/-!
# Norms on a face in the two charts

For Theorem `st:fd115-2:massive`. A face of the massive shear setting has the parallel graph chart
and the buffer has the optical chart of the same level. The norms for the area measures are the
norms on the level, so they do not depend on the chart. For the norm `L²_yL^∞_t` the graph chart is
a second chart of the face, whose rays are those of the optical chart, and the density at time zero
is at least `K⁻¹`. So this norm is at most `2√K` times the one in the optical chart.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear.Prefix

open AngularGeometry AngularGeometry.NormalSlab
open Angular (Sphere Space)
open Buffer (BufferSlab OrdinaryLength ordinaryLength)
open Sharp (X time slab)

/-- The face of the buffer at the label `v` and the angle θ. -/
def bufferFace (v : ℝ) (θ : Sphere) : Buffer.Face := ⟨v,θ,PhaseSlab.planeBasis θ⟩

variable {S Λ K v : ℝ} {B : BufferSlab S Λ} {o : B.slab.Oriented} {θ : Sphere}
    (F : Face (geometry B o) v θ) {g : ℝ × Space → ℝ}

local notation "f₀" => bufferFace v θ

section Chart

variable (hc : (geometry B o).Coordinates) (hK : 0 < K) (hJ : ∀ y, K⁻¹ ≤ F.setting.J (0,y))
include hc hK hJ

/-- The graph chart is a second chart of the face. -/
theorem secondChart : (f₀).SecondChart B univ F.Φ K where
  measurable := .univ
  continuous := (F.slice_contDiff (left_mem_Icc.mpr B.pos.le)).continuous.continuousOn
  time _ _ _ _ := rfl
  initial z _ := (F.slice_covers (left_mem_Icc.mpr B.pos.le)).mapsTo (mem_univ z)
  velocity t ht y _ := by
    have hz : ((t,y) : ℝ × X) ∈ ClosedData.cylinder 0 S X := ⟨ht,mem_univ _⟩
    have h₁ : HasFDerivWithinAt F.Φ (fderivWithin ℝ F.Φ (ClosedData.cylinder 0 S X) (t,y))
        (ClosedData.cylinder 0 S X) (t,y) :=
      ((F.along hz).chart.differentiableWithinAt (by simp)).hasFDerivWithinAt
    have h₂ : HasDerivWithinAt (fun s : ℝ => ((s,y) : ℝ × X)) (1,0) (Icc 0 S) t :=
      (hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ y)
    have h₃ := h₁.comp_hasDerivWithinAt t h₂ fun s hs =>
      (⟨hs,mem_univ _⟩ : ((s,y) : ℝ × X) ∈ ClosedData.cylinder 0 S X)
    rw [F.tangent_time hz] at h₃
    exact h₃
  density := by
    refine Buffer.Face.density_lower _ .univ (J := fun y => ENNReal.ofReal (F.setting.J (0,y)))
      (F.slice_contDiff (left_mem_Icc.mpr B.pos.le)).continuous.measurable.aemeasurable hK
      (fun y _ => ?_) ?_
    · rw [← ENNReal.ofReal_inv_of_pos hK]
      exact ENNReal.ofReal_le_ofReal (hJ y)
    · rw [Measure.restrict_univ]
      exact (F.area_section (left_mem_Icc.mpr B.pos.le) hc).symm

end Chart

/-- The ray norm of the graph chart is bounded by the one of the optical chart. -/
theorem rayMax_le (hB : B.Charts 2) (hK : 1 ≤ K) (hJ : ∀ y, K⁻¹ ≤ F.setting.J (0,y))
    {G₀ : ℝ × Space → ℝ≥0∞} (hm : Measurable (((f₀).sheet B).restrict G₀))
    (h : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ‖g p‖ₑ ≤ G₀ p) :
    F.rayMax g ≤ ENNReal.ofReal (2*√K) * (f₀).normT B G₀ := by
  have h₁ := (f₀).second_two hB hK hm
    (secondChart F (coordinates B o hB) (zero_lt_one.trans_le hK) hJ)
  rw [Measure.restrict_univ] at h₁
  refine le_trans ?_ h₁
  refine (ChartNorm.S_field (w := 1) (s := S) (g ∘ F.Φ)).symm.trans_le ?_
  exact ChartNorm.mono .S fun z hz => h (F.Φ z) hz.1

section Level

variable (hc : (geometry B o).Coordinates) {m : OrdinaryLength}
    (h : ∀ p, |g p| ≤ ordinaryLength B.phase θ m p)
include hc h

theorem leaf_le {t : ℝ} (ht : t ∈ Icc 0 S) (q : ℝ≥0∞) :
    F.leaf q g t ≤ (f₀).sectionPower B q ((f₀).ordinary B m) t := by
  rw [F.leaf_eq ht hc]
  refine eLpNorm_mono_enorm fun x => ?_
  rw [enorm_eq_self,Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (h _)

theorem bulk_le : F.bulk 2 g ≤ (f₀).norm₂ B ((f₀).ordinary B m) := by
  rw [F.bulk_eq hc]
  refine eLpNorm_mono_enorm fun x => ?_
  rw [enorm_eq_self,Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (h _)

end Level

end Curvature.Optical.MassiveShear.Prefix
