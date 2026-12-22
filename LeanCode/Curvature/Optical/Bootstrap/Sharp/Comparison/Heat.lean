import Curvature.Optical.Bootstrap.Sharp.Comparison.Operator
import Curvature.Optical.Bootstrap.Sharp.Comparison.Decode
import Curvature.Optical.Massive.Besov.Bulk
import Curvature.Optical.Massive.EnergyProduct.Bulk

/-!
# The common heat operators on the remainder

For `st:a16-sharp:main`, compare each heat output after reading
the list with Lebesgue measure. The chosen planar representative
and the prescribed Borel list give identical classes for almost
every time. No summability of the heat blocks is assumed.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.SharpEstimate

open Sharp (X Cutoff slab time)
open Sharp.Frame (Leaf ListSpace)
open Heat (Profiles)
open Heat.Parameter (Time Lists)
open Planar.Bands (P₂ Pq_extend extend_norm Admissible MeasurableField sample sample_ae)
open Massive.EnergyProduct (restrict)
open Fourier.ProductL2 (slice slice_of_ae slice_mem)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {q r : ℕ} {u : PlaneEvent → ListSpace (0+q)}

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 550000

local notation "S" => A.planar.toSlab A.coordinates.density

theorem admissible (hb : StronglyMeasurable u) (hm : MemLp u 2 (slab s)) :
    Admissible S (decode A u) := by
  refine (Planar.Bands.admissible_iff _).mpr ?_
  filter_upwards [slice_mem hb hm,ae_restrict_mem measurableSet_Icc] with t ht ht'
  exact ht.ae_eq (.of_forall fun x =>
    (decode_entries A u (z := (t,x)) (ClosedData.mem ht')).symm)

theorem sample_eq (ha : Admissible S (decode A u)) :
    ∀ᵐ t ∂Sharp.Interface.dt s, ((S).leaves t).read (0+q) (sample S (decode A u) t) =
      slice volume (restrict s u) t := by
  filter_upwards [sample_ae S ha] with t ht
  let L := (S).leaves t
  have hh := (L.read_ae (0+q) (sample S (decode A u) t)).trans (L.P.ae_iff.mp ht)
  refine (slice_of_ae ?_).symm
  exact EventuallyEq.trans (.of_forall fun x =>
    (decode_entries A u (z := (t,x)) (ClosedData.mem t.property)).symm) hh.symm

theorem output_eq (ha : Admissible S (decode A u)) (j : ℕ) :
    Planar.Bands.output p S (decode A u) j =ᵐ[Sharp.Interface.dt s]
      A.family.block p (slice volume (restrict s u)) j := by
  filter_upwards [sample_eq A ha] with t ht
  have hg : ((S).leaves t).P.g = (A.family.leaf t).P.g :=
    funext fun x => A.metric (t,x) (ClosedData.mem t.property)
  exact (read_heat ((S).leaves t) (A.family.leaf t) hg rfl p j ht).trans
    (A.family.block_eq p _ j t).symm

theorem heat_eq (hb : StronglyMeasurable u) (hm : MemLp u 2 (slab s)) :
    P₂ p S (decode A u) = A.comparison.P0 p (restrict s u) := by
  have ha := admissible A hb hm
  have hd : MeasurableField s (decode A u) :=
    fun ij => (decode_borel A hb ij).nullMeasurable
  have hu : Massive.Admissible .two (restrict s u) (slice volume (restrict s u)) :=
    Massive.Besov.mem_admissible (hm.comp_measurePreserving (Planar.Bands.restrict_measure s))
  have hv : StronglyMeasurable (restrict s u) :=
    hb.comp_measurable (Planar.Bands.restrict_measure s).measurable
  rw [P₂,Pq_extend p 2 S hd ha,← A.bulk hu hv,A.family.Y_eq p hu,A.family.Yq_two]
  refine tsum_congr fun j => ?_
  rw [extend_norm]
  exact eLpNorm_congr_ae (output_eq A ha j)

end Curvature.Optical.Bootstrap.SharpEstimate
