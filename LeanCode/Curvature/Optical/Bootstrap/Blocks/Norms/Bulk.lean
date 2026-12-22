import Curvature.Optical.Bootstrap.Face
import Curvature.Optical.Bootstrap.Fourier
import Curvature.Optical.Massive.Besov.Inclusion
import Curvature.Optical.Massive.EnergyProduct.Bulk
import Curvature.Optical.Massive.Products.Heat

/-!
# Bulk reconstruction in the included lists

Step 3 of `st:fd112-2:blocks`. A finite Fourier sum includes the
almost-everywhere slice condition. Apply Tonelli before imposing
finiteness on the bulk norm. The resulting bound is valid for real
lists, split complex lists and the images of the fixed projections.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Blocks

open Sharp (X Cutoff slab realProject)
open Sharp.Frame (ListSpace)
open Sobolev (L2Class)
open Heat (Profiles)
open Heat.Parameter (Time completed)
open Hodge (intervalMeasure)
open Massive (Admissible Xq Xq_eq Xq_admissible Full)
open Massive.EnergyProduct (restrict)
open Fourier.ProductL2 (slice norm_eq)

variable {s : ℝ} {E : Type*} [NormedAddCommGroup E]
    {f : Time s × X → E} {u : Time s → L2Class 2 E}

theorem mixed_eq (hu : Admissible .two f u) :
    eLpNorm f 2 ((intervalMeasure s).prod volume) = eLpNorm u 2 (intervalMeasure s) := by
  obtain ⟨g,hg,he,_⟩ := hu.borel
  rw [eLpNorm_congr_ae he]
  refine norm_eq hg ?_
  filter_upwards [hu.eq_ae,Measure.ae_ae_eq_curry_of_prod he]
    with t ht ht' using (ht.trans ht').symm

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (C : Cutoff)

theorem reconstruction (hu : Admissible .two f u) :
    eLpNorm f 2 ((intervalMeasure s).prod volume) ≤ Xq C .two f := by
  rw [mixed_eq hu,Xq_eq C hu]
  have hm (j : ℕ) : AEStronglyMeasurable (fun t => realProject C j (u t)) (intervalMeasure s) :=
    aestronglyMeasurable_of_completion (μ := intervalMeasure s)
      (hu.real_project C j).aestronglyMeasurable
  have hr (t : Time s) := Sharp.realProject_hasSum C (u t)
  refine (eLpNorm_congr_ae (.of_forall fun t => (hr t).tsum_eq.symm)).trans_le
    ((eLpNorm_tsum_le_tsum (by norm_num : (1:ℝ≥0∞) ≤ 2) hm
      (.of_forall fun t => (hr t).summable)).trans_eq ?_)
  exact tsum_congr fun j => (eLpNorm_enorm (fun t => realProject C j (u t))).symm

theorem bulk_le (f : Time s × X → E) :
    eLpNorm f 2 ((intervalMeasure s).prod volume) ≤ Xq C .two f := by
  by_cases h : Xq C .two f = ⊤
  · rw [h]; exact le_top
  exact reconstruction C (Xq_admissible C h)

theorem bulk (hf : Xq C .two f < ⊤) :
    MemLp f 2 ((intervalMeasure s).prod volume) ∧
    AEStronglyMeasurable (slice volume f) (intervalMeasure s) ∧
    eLpNorm f 2 ((intervalMeasure s).prod volume) ≤ Xq C .two f := by
  have hu := Xq_admissible C hf.ne
  have hb := reconstruction C hu
  exact ⟨⟨hu.joint,hb.trans_lt hf⟩,aestronglyMeasurable_of_completion (μ := intervalMeasure s)
    hu.stronglyMeasurable.aestronglyMeasurable,hb⟩

theorem slab_le {v : PlaneEvent → E} (hv : AEStronglyMeasurable v (slab s)) :
    eLpNorm v 2 (slab s) ≤ Xq C .two (restrict s v) :=
  (eLpNorm_comp_measurePreserving hv (Planar.Bands.restrict_measure s)).symm.trans_le
    (bulk_le C (restrict s v))

section Complex

attribute [local instance] InnerProductSpace.complexToReal

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] [FiniteDimensional ℂ W]

theorem complex_bulk {g : Time s × X → W} (hg : Xq C .two g < ⊤) :
    Xq C .two g = Massive.complexX C .two (slice volume g) ∧
    AEStronglyMeasurable (slice volume g) (intervalMeasure s) ∧
    eLpNorm g 2 ((intervalMeasure s).prod volume) ≤ Xq C .two g :=
  ⟨Massive.Besov.Xq_complex C (Xq_admissible C hg.ne),(bulk C hg).2⟩

end Complex

variable {C} {K₀ h η : ℝ} {p : Profiles} (A : SmallFace C p K₀ h η s)

theorem tensor_bulk {ι : Type*} [Fintype ι] {a b : ι → ℕ}
    (R : A.family.Bundle a b) {G : Time s × X → Full a b}
    (hG : A.family.productNorm C R G < ⊤) :
    let g := A.family.entries G
    MemLp g 2 ((intervalMeasure s).prod volume) ∧
    AEStronglyMeasurable (slice volume g) (intervalMeasure s) ∧
    eLpNorm g 2 ((intervalMeasure s).prod volume) ≤ A.family.productNorm C R G := by
  have ha := A.family.projectedX_valid C hG.ne
  rw [A.family.productNorm_eq C R G ha] at hG ⊢
  exact bulk C hG

theorem P0_le {r : ℕ} {g : Time s × X → ListSpace r} (hg : StronglyMeasurable g)
    (hp : Xq C .two g < ⊤) :
    A.comparison.P0 p g ≤ ENNReal.ofReal (Massive.heatCost (massiveCost K₀) r p) *
      Xq C .two g := by
  have ha := Xq_admissible C hp.ne
  rw [← A.bulk ha hg]
  exact (A.family.heat_comparison p C ha).2

theorem full_real {a b : ℕ} {G : Sharp.Interface.Field s a b} (hG : Sharp.Interface.Borel G)
    (hp : Xq C .two (Sharp.Interface.entries A.family.leaf G) < ⊤) :
    let g := Sharp.Interface.entries A.family.leaf G
    StronglyMeasurable (slice volume g) ∧
    eLpNorm g 2 ((intervalMeasure s).prod volume) ≤ Xq C .two g ∧
    A.comparison.P0 p g ≤ ENNReal.ofReal (Massive.heatCost (massiveCost K₀) (a+b) p) *
      Xq C .two g := by
  letI : SeparableSpace (Lp ℝ 2 (volume : Measure X)) :=
    (Fourier.separable_euclidean_L2 2 ℝ).1
  have hm := ((Sharp.Bands.continuous_fields A.family.joint).measurable_entries hG).stronglyMeasurable
  exact ⟨Fourier.ProductL2.stronglyMeasurable_slice volume hm,bulk_le C _,P0_le A hm hp⟩

end Curvature.Optical.Bootstrap.Blocks
