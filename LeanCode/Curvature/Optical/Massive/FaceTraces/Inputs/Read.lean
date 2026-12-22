import Curvature.Optical.Massive.FaceTraces.Inputs.Path
import Curvature.Optical.Massive.EnergySpace
import Curvature.Optical.Massive.Commutator.Parallel
import Curvature.Optical.Bootstrap.Low.Linear

/-!
# Reading smooth covectors from a massive face

The connection is controlled on each slice. The smooth energy
comparison on faces gives the flat input without interchanging
the fourth norm and the time supremum.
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

def inputCost (C₀ : ℝ) (r : ℕ) := smoothCost (4*C₀) r * C₀

theorem inputCost_nonneg (h₀ : 1 ≤ C₀) (r : ℕ) : 0 ≤ inputCost C₀ r :=
  mul_nonneg (smoothCost_pos _ _).le (zero_le_one.trans h₀)

include hc in
theorem energy_bound {r : ℕ} {u : Base → ListSpace r}
    (hu : ContDiffOn ℝ ∞ u (strip s)) (he : D.energy u ≤ ENNReal.ofReal (C₀*η)) :
    energy s u ≤ ENNReal.ofReal (inputCost C₀ r * η) := by
  refine (EnergySpace.face D hc hu).1.trans ((mul_le_mul_right he _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (smoothCost_pos _ _).le,inputCost,mul_assoc]

include D in
theorem eta_nonneg : 0 ≤ η :=
  (D.slices ⟨0,left_mem_Icc.mpr D.time.1.le⟩).size.1

theorem zeta_size : D.energy (D.list D.zeta) ≤ ENNReal.ofReal (C₀*η) :=
  le_trans (le_trans le_add_self le_self_add) D.energy_bound

theorem kappa_size : D.energy (D.list D.kappaBar) ≤ ENNReal.ofReal (C₀*η) :=
  le_trans le_add_self D.energy_bound

theorem chi_size : D.energy (D.list D.χ) ≤ ENNReal.ofReal (C₀*η) :=
  le_trans (le_trans (le_trans le_add_self le_self_add) le_self_add) D.energy_bound

def covectorCost (C₀ : ℝ) (A : ListSpace (0+1) →L[ℝ] X) :=
  1 + 20 * ‖A‖ * inputCost C₀ (0+1)

theorem covectorCost_one (h₀ : 1 ≤ C₀) (A : ListSpace (0+1) →L[ℝ] X) :
    1 ≤ covectorCost C₀ A :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (inputCost_nonneg h₀ _))

include hc in
theorem read_field (χ : Cutoff) (A : ListSpace (0+1) →L[ℝ] X)
    {F : SlabField 0 1} (hf : Smooth s F)
    (he : D.energy (D.list F) ≤ ENNReal.ofReal (C₀*η)) :
    ∃ Z : CovectorData s (cost * covectorCost C₀ A * η), ∀ t,
      ⇑(value (Z.z t)) =ᵐ[volume] fun x => A (D.list F (t,x)) := by
  have hh := Commutator.list_smooth D.toSetting hf
  have hv := energy_bound D hc hh he
  have ht := eta_nonneg D
  have h₀ := zero_le_one.trans (covectorCost_one D.one A)
  have h₁ := Bootstrap.Low.energy_map χ A (hv.trans_lt ENNReal.ofReal_lt_top)
  have ha : energy s (A ∘ D.list F) ≤ ENNReal.ofReal (covectorCost C₀ A * η) := by
    refine h₁.trans ((mul_le_mul_right hv _).trans ?_)
    rw [← ENNReal.ofReal_ofNat (n := 20),← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 20),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) ht
  obtain ⟨d⟩ := (EnergySpace.components_iff D.time.1).mp
    ((Sharp.Euclidean.energy_finite_iff _).mp (ha.trans_lt ENNReal.ofReal_lt_top))
  have hs : ContDiffOn ℝ ∞ (A ∘ D.list F) (strip s) := A.contDiff.comp_contDiffOn hh
  rw [mul_assoc]
  refine covector χ D.time.1 d (mul_nonneg h₀ ht) ha hs.continuousOn ?_
  intro t
  exact contDiffOn_univ.mp (hs.comp (f := fun x => (t.val,x))
    (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨t.property,hx⟩)

end Curvature.Optical.Massive.FaceTraces.Inputs
