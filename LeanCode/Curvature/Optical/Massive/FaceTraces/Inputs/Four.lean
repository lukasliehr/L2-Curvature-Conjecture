import Curvature.Optical.Massive.FaceTraces.Inputs
import Curvature.Optical.CutTrace.Transport

/-!
# Uniform fourth norms on the face

The literal slice traces of all three geometric fields represent
the classical transported lists. Use the same bound at every time,
without excluding either endpoint.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold Real
noncomputable section

namespace Curvature.Optical.Massive.FaceTraces.Inputs

open Sharp (X time slab Cutoff)
open Sharp.Frame (Leaf ListSpace SlabField Slab Smooth)
open Sharp.Euclidean (energy)
open Planar (Base strip)
open Heat.Parameter (Time)
open EnergySpace (smoothCost smoothCost_pos)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s C₀ h η : ℝ} (D : Face C₀ h η s E M) (hc : h + η ≤ (2*C₀)⁻¹)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

open Correction.Bilinear (read_list read_apply second_list)

include hc in
theorem fourth (χ : Cutoff) {r : ℕ} {u : Base → ListSpace r}
    (hu : ContDiffOn ℝ ∞ u (strip s)) (he : D.energy u ≤ ENNReal.ofReal (C₀*η))
    (t : Time s) (w : Sharp.Frame.Word r) :
    eLpNorm (fun x => u (t,x) w) 4 volume ≤ ENNReal.ofReal (cost * inputCost C₀ r * η) := by
  have hb := energy_bound D hc hu he
  obtain ⟨d⟩ := (EnergySpace.components_iff D.time.1).mp
    ((Sharp.Euclidean.energy_finite_iff _).mp (hb.trans_lt ENNReal.ofReal_lt_top))
  obtain ⟨_,_,_,hz⟩ := d.half_trace D.time.1 χ
  have hv := (hz t t.property).2
  rw [eLpNorm_congr_ae (d.value.classical D.time.1 hu.continuousOn t.property)] at hv
  refine (eLpNorm_mono fun x => PiLp.norm_apply_le (u (t,x)) w).trans ?_
  have h₀ := zero_le_one.trans cost_one
  rw [mul_assoc,ENNReal.ofReal_mul h₀]
  exact (le_add_self.trans hv).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal cost_le) hb)

def fourCost (C₀ : ℝ) := max (cost * inputCost C₀ 1) (cost * inputCost C₀ 2)

theorem fourCost_nonneg (h₀ : 1 ≤ C₀) : 0 ≤ fourCost C₀ :=
  le_max_of_le_left (mul_nonneg (zero_le_one.trans cost_one) (inputCost_nonneg h₀ _))

include hc in
theorem four_first (χ : Cutoff) {F : SlabField 0 1} (hf : Smooth s F)
    (he : D.energy (D.list F) ≤ ENNReal.ofReal (C₀*η)) (t : Time s) (i : Fin 2) :
    eLpNorm (fun x => CutTrace.first D.toSetting F i (t,x)) 4 volume ≤
      ENNReal.ofReal (fourCost C₀ * η) := by
  simp_rw [← read_list,read_apply]
  exact (fourth D hc χ (Commutator.list_smooth D.toSetting hf) he t ![i]).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (eta_nonneg D)))

include hc in
theorem four (χ : Cutoff) :
    (∀ (t : Time s) i j, eLpNorm (fun x => CutTrace.second D.toSetting D.χ i j (t,x)) 4 volume ≤
      ENNReal.ofReal (fourCost C₀ * η)) ∧
    (∀ (t : Time s) i, eLpNorm (fun x => CutTrace.first D.toSetting D.zeta i (t,x)) 4 volume ≤
      ENNReal.ofReal (fourCost C₀ * η)) ∧
    (∀ (t : Time s) i, eLpNorm (fun x => CutTrace.first D.toSetting D.kappaBar i (t,x)) 4 volume ≤
      ENNReal.ofReal (fourCost C₀ * η)) := by
  refine ⟨fun t i j => ?_,four_first D hc χ D.zeta_smooth (zeta_size D),
    four_first D hc χ D.kappaBar_smooth (kappa_size D)⟩
  simp_rw [← second_list]
  exact (fourth D hc χ (Commutator.list_smooth D.toSetting (CutTrace.chi_smooth D.toSetting))
    (chi_size D) t ![i,j]).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (eta_nonneg D)))

end Curvature.Optical.Massive.FaceTraces.Inputs
