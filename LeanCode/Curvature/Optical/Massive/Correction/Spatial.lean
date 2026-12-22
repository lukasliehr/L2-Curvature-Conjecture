import Curvature.Optical.Massive.FaceTraces.Inputs.Block
import Curvature.Optical.Massive.Besov.Bulk

/-!
# Real spatial energy of a complex Sobolev path

The order-one norm is the same for the complex block and its
underlying real list. The total time representative is extended
by the endpoint projection, which preserves the restricted time
measure. The joint representative is chosen after this extension.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Correction

open Sharp (X time slab Cutoff)
open Sobolev (L2Class Hs Gradient)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open Fourier.ProductL2 (slice slice_of_ae)
open Besov (Bulk mem_admissible)
attribute [local instance] InnerProductSpace.complexToReal

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

open FaceTraces.Inputs (one one_physical measure)

variable {s : ℝ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] [FiniteDimensional ℂ W]

theorem one_onto : Function.Surjective (one (W := W)) := by
  intro u
  have aux (a : ℝ) (ha : 0 ≤ a) (he : a = (1:ℕ)) (v : Hs a 2 W) :
      ∃ w : Hs.realSpace a 2 W, Hs.realPhysical ha w = Hs.physical ha v := by
    subst a
    exact (Hs.mem_real_integer_iff 1 _).mpr ((Hs.mem_integer_iff 1 _).mp ⟨v,rfl⟩)
  obtain ⟨w,hw⟩ := aux 1 zero_le_one Nat.cast_one.symm u
  exact ⟨w,Hs.physical_injective zero_le_one ((one_physical w).trans hw)⟩

def splitOne : Hs 1 2 W ≃ₗᵢ[ℝ] Hs.realSpace 1 2 W :=
  (LinearIsometryEquiv.ofSurjective one one_onto).symm

theorem splitOne_physical (u : Hs 1 2 W) :
    Hs.realPhysical zero_le_one (splitOne u) = Hs.physical zero_le_one u := by
  rw [← one_physical,show one (splitOne u) = u from splitOne.symm_apply_apply u]

theorem project_time (hs : 0 ≤ s) :
    MeasurePreserving (Set.projIcc 0 s hs) (time s) (intervalMeasure s) := by
  have hp := (continuous_projIcc (h := hs)).measurable
  refine ⟨hp,?_⟩
  rw [← (measure s).map_eq,Measure.map_map hp (measure s).measurable]
  have he : Set.projIcc 0 s hs ∘ (Subtype.val : Time s → ℝ) = id := by
    funext t
    exact Set.projIcc_val hs t
  rw [he,Measure.map_id]

theorem spatial (hs : 0 ≤ s) {U : Time s → Hs 1 2 W} (hU : MemLp U 2 (intervalMeasure s)) :
    ∃ (f : ℝ × X → W) (v : ℝ → Hs.realSpace 1 2 W),
      StronglyMeasurable f ∧ EnergySpace.Spatial s f v ∧
      eLpNorm v 2 (time s) = eLpNorm U 2 (intervalMeasure s) ∧
      ∀ᵐ t : Time s ∂intervalMeasure s,
        (fun x => f (t,x)) =ᵐ[volume] Hs.physical zero_le_one (U t) := by
  let v := splitOne ∘ U
  have hm := splitOne.continuous.comp_aestronglyMeasurable hU.1
  have hn : eLpNorm v 2 (intervalMeasure s) = eLpNorm U 2 (intervalMeasure s) :=
    eLpNorm_congr_norm_ae (.of_forall fun t => splitOne.norm_map (U t))
  have hv : MemLp v 2 (intervalMeasure s) := ⟨hm,hn.trans_lt hU.2⟩
  let w := v ∘ Set.projIcc 0 s hs
  have hw : MemLp w 2 (time s) := hv.comp_measurePreserving (project_time hs)
  letI : TopologicalSpace.SeparableSpace (Lp ℝ 2 (volume : Measure X)) := (Fourier.separable_euclidean_L2 2 ℝ).1
  obtain ⟨f,hf,he⟩ := Fourier.ProductL2.joint_ae
    ((Hs.realPhysical zero_le_one).continuous.comp_aestronglyMeasurable hw.1)
  refine ⟨f,w,hf,⟨hw,he.mono fun _ hx => hx.symm⟩,
    (eLpNorm_comp_measurePreserving hv.1 (project_time hs)).trans hn,?_⟩
  filter_upwards [(measure s).quasiMeasurePreserving.ae he] with t ht
  change (fun x => f (t.val,x)) =ᵐ[volume] Hs.realPhysical zero_le_one (w t.val) at ht
  simp only [w,v,Function.comp_apply,Set.projIcc_val,splitOne_physical] at ht
  exact ht

end Curvature.Optical.Massive.Correction
