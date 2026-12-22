import Curvature.Optical.Planar.Bands.Mixed
import Curvature.Optical.Planar.Bands.Fourier
import Curvature.Optical.Planar.Bands.Energy

/-!
# Planar heat and Fourier conventions

Definition `st:planar:norms` (N4), (N5), (N7). The slab is read
on the same closed interval as the heat comparison, without a change
of measure or of the Fourier projection on good slices. The comparison
constant is chosen before the slab and the geometric data.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Optical.Planar.Bands
open Sharp (X Cutoff slab time)
open Sharp.Frame (Leaf Slab SlabField basis)
open Sharp.Frame.Slab (field)
open Sharp.Interface (dt)
open Heat.Parameter (Time completed Lists)
open Heat (Profiles)
open Sharp.HeatComparison (timeNorm_eq mixedFourier mixedHeat)
open Fourier.ProductL2 (slice)

variable {T K : ℝ} {a b : ℕ} (p : Profiles) (C : Cutoff) (q : ℝ≥0∞)
    (A : Slab K T) {F G : SlabField a b}

theorem restrict_measure (T : ℝ) :
    MeasurePreserving (fun z : Time T × X => ((z.1:ℝ),z.2)) (Sharp.Interface.measure T) (slab T) :=
  (show MeasurePreserving Subtype.val (dt T) (time T) from
    ⟨measurable_subtype_coe,map_dt T⟩).prod (MeasurePreserving.id volume)

theorem measurableField_of_slab
    (h : ∀ i j, NullMeasurable (fun z => Tensor.components basis a b (F z) (i,j)) (slab T)) :
    MeasurableField T F := by
  intro i s hs
  exact (h i.1 i.2 hs).preimage (restrict_measure T).quasiMeasurePreserving

theorem admissible_iff :
    Admissible A F ↔ ∀ᵐ t ∂time T, MemLp (fun x => A.entries F (t,x)) 2 volume := by
  rw [← map_dt,(MeasurableEmbedding.subtype_coe measurableSet_Icc).ae_map_iff]
  exact eventually_congr (.of_forall fun t =>
    Sharp.Interface.admissible_iff A.leaves (field F) t)

theorem component_ae (F : SlabField a b) :
    ∀ᵐ t ∂dt T, (A.leaves t).read (a+b) (sample A F t) = slice volume (A.entries F) t.val := by
  filter_upwards [sample_eq A F] with t ht
  rw [ht,Sharp.Interface.read_input]
  rfl

theorem mixedFourier_eq (hF : MeasurableField T F) :
    mixedFourier C q A.leaves (sample A F) = realFourier C q T (A.entries F) := by
  refine tsum_congr fun j => ?_
  have hd : Measurable[completed T,_] (fun t => Sharp.Bands.d (A.leaves t) C
      (sample A F t) j) :=
    ((Sharp.realProject C j).continuous.comp_stronglyMeasurable (sample_measurable A hF)).enorm
  rw [timeNorm_eq hd,norm_time]
  refine eLpNorm_congr_enorm_ae ?_
  filter_upwards [component_ae A F] with t ht
  rw [enorm_eq_self,Sharp.Bands.d,Sharp.Bands.fourier,ht]

theorem fixedFourier_bridge {r : ℕ} (L : Leaf K) (x : L.Pivot r) :
    Sharp.realSpatialBesov C (Sharp.realL2 (Sharp.Frame.ListSpace r) (L.read r x)) =
      fixedRealFourier C (L.read r x) :=
  (fixedRealFourier_eq C _).symm

def comparisonCost (K : ℝ) (r : ℕ) (p : Profiles) :=
  √K * Sharp.HeatComparison.cost K r p

theorem comparisonCost_ge_one (hK : 1 ≤ K) (r : ℕ) : 1 ≤ comparisonCost K r p :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hK)
    (Sharp.HeatComparison.one_le_cost K r p)

end Curvature.Optical.Planar.Bands
