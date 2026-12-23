import Curvature.Coulomb.TimeRecord.SpatialInput
import Curvature.Coulomb.TimeRecord.SpatialPaths
import Curvature.Coulomb.Window.Inclusions.Metric
import Curvature.LowReference.CrossingCoefficients
import Curvature.LowReference.Words

/-!
# Cartesian norms of the spatial connection and curvature

Lemma `st:fd198-1:spatial-record`. The full lowered matrices `A_i` and the entries
`a_i = e_i(log n)` have smooth paths into every `H^m(dx)`, and the spatial regularity fields of a
framed window hold on `[0,a]` for every `a > 0`. The derivatives `T = n⁻¹∂_t` and `e_i = E_i^p∂_p`
of scalar entries keep the Sobolev class. The density `√(det g)` is a smooth function of g on the
compact set of all metric matrices of the window. The bounds follow from the continuity of the paths
on `[0,a]`.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal NNReal ContDiff Matrix Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section

namespace Curvature.Coulomb.TimeRecord

open Bel (ChartPoint)
open Coulomb.Window (MetricPath SobolevPath)
open Harmonic (X)
open LowReference
open Optical.Lapse (Framed slab)
open Sobolev (axis)
open Strategy.NormalGraph (metricArray)

namespace SpatialInput

variable {a Λ ν : ℝ} {B : Framed a} (h : SpatialInput B Λ ν)
include h

/-- One derivative `T` or `e_i` of a scalar field keeps the Sobolev class. -/
theorem letter_class {f : ChartPoint → ℝ} (hf : ClassH 0 a f) (μ : Fin 4) :
    ClassH 0 a (letter B μ f) := by
  induction μ using Fin.cases with
  | zero =>
    exact (ClassH.mul h.reciprocal_class (hf.time B.length)).congr fun _ hz =>
      letter_time B hf.smooth hz
  | succ i =>
    exact (ClassH.sum Finset.univ fun p _ => ClassH.mul (h.frame_entry p i).bounded
      (hf.space B.length p)).congr fun _ hz => letter_space B hf.smooth i hz

/-- The arrays of the spatial connection and of all its frame derivatives. -/
theorem array_classes :
    ClassH 0 a (arrayField fun k : Fin 3 × Fin 4 × Fin 4 => B.conn k.1.succ k.2.1 k.2.2) ∧
    ClassH 0 a (arrayField B.pairs) ∧ ClassH 0 a (arrayField (B.full B.pairs)) ∧
    ClassH 0 a (arrayField (B.d B.pairs)) ∧ ClassH 0 a (arrayField B.R) ∧
    ClassH 0 a (arrayField fun k : Fin 3 × Fin 3 => B.kk k.1 k.2) ∧
    ClassH 0 a (arrayField fun (i : Fin 3) z =>
      fderivWithin ℝ (fun y => Real.log (B.n y)) (slab a) z (B.e i.succ z)) := by
  have hA (k : Fin 3 × Strategy.Pair) : ClassH 0 a (B.pairs k) := h.connection_entry _ _ _
  exact ⟨ClassH.array_iff.mpr fun k => h.connection_entry _ _ _, ClassH.array_iff.mpr hA,
    ClassH.array_iff.mpr fun k => h.letter_class (hA k.2) k.1,
    ClassH.array_iff.mpr fun k => h.letter_class (hA k.2) k.1.succ,
    ClassH.array_iff.mpr h.curvature_entry, ClassH.array_iff.mpr fun k => h.second_entry k.1 k.2,
    ClassH.array_iff.mpr h.acceleration_entry⟩

/-- The metric matrices of the window with their uniform comparison. -/
theorem metric_path : MetricPath 0 a Λ⁻¹ Λ (metricArray B) where
  lower := inv_pos.mpr (zero_lt_one.trans_le h.one_le)
  order := (inv_le_one_of_one_le₀ h.one_le).trans h.one_le
  smooth t ht := slice_smooth (smooth_metric B) ht
  symm t ht x := by
    ext p q
    exact B.symmetric (t,x) ⟨ht, mem_univ _⟩ _ _
  bounds t ht x v := by
    have he : v.ofLp ⬝ᵥ metricArray B t x *ᵥ v.ofLp = B.g (t,x) v v := by
      rw [metric_sum B (t,x)]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [he]
    exact h.comparison (t,x) ⟨ht, mem_univ _⟩ v
  bounded := h.metric
  gradient := h.metric_gradient

/-- Field (1) of the regularity record holds for every `a > 0`. -/
theorem record : SpatialRecord B := by
  obtain ⟨-, hA, hF, hD, hR, hk, -⟩ := h.array_classes
  have ha := B.length
  have hg : ClassB 0 a (arrayField fun (k : Fin 3 × Fin 3) z => B.g z (axis k.1) (axis k.2)) :=
    ClassB.array_iff.mpr fun k => h.metric_entry k.1 k.2
  refine ⟨⟨Λ, h.one_le, h.comparison⟩, bounded_path ha (hg.bounded.path 0),
    bounded_path ha (h.metric_path.density_path ha.le 0), classH_path ha hR 2 le_rfl, ?_,
    classC_uniform ha hk.toC, classC_uniform ha hA.toC, classH_path ha hA 2 le_rfl,
    classH_path ha hF 2 le_rfl, ?_⟩
  · obtain ⟨C₀, h₀⟩ := lpPath_bound isCompact_Icc (classH_path ha hR 2 le_rfl)
    borelize (Sobolev.Gradient 3 (EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4 × Fin 4)))
    obtain ⟨C₁, h₁⟩ := lpPath_bound isCompact_Icc (classH_path ha (hR.gradient ha) 2 le_rfl)
    refine ⟨C₀ ^ 2 + C₁ ^ 2, fun t ht => ?_⟩
    rw [ENNReal.coe_add, ENNReal.coe_pow, ENNReal.coe_pow]
    exact add_le_add (pow_le_pow_left' (h₀ t ht) 2) (pow_le_pow_left' (h₁ t ht) 2)
  · obtain ⟨C₀, h₀⟩ := lpPath_bound isCompact_Icc (classH_path ha hD 2 le_rfl)
    obtain ⟨C₁, h₁⟩ := lpPath_bound isCompact_Icc (classH_path ha hD ⊤ le_top)
    refine ⟨C₀ + C₁, fun t ht => ?_⟩
    rw [ENNReal.coe_add]
    exact add_le_add (h₀ t ht) (h₁ t ht)

/-- **Lemma** `st:fd198-1:spatial-record`. On `[0,a]`, `a > 0`, the full lowered matrices `A_i` and
the entries `a_i = e_i(log n)` are paths in `C^r([0,a];H^m(dx))` for all r and m, and field (1) of
the regularity record of a framed window holds. The frame is adapted and smooth. The proof does not
use that it is a Coulomb frame, and neither the maximality nor the vacuum equation. -/
theorem spatial_record :
    (∀ m r : ℕ, SobolevPath 0 a r m fun t x =>
      arrayField (fun k : Fin 3 × Fin 4 × Fin 4 => B.conn k.1.succ k.2.1 k.2.2) (t,x)) ∧
    (∀ m r : ℕ, SobolevPath 0 a r m fun t x => arrayField (fun (i : Fin 3) z =>
      fderivWithin ℝ (fun y => Real.log (B.n y)) (slab a) z (B.e i.succ z)) (t,x)) ∧
    SpatialRecord B :=
  ⟨fun m => (sobolevPath_orders B.length).mp (h.array_classes.1.path m),
    fun m => (sobolevPath_orders B.length).mp (h.array_classes.2.2.2.2.2.2.path m), h.record⟩

end SpatialInput

end Curvature.Coulomb.TimeRecord
