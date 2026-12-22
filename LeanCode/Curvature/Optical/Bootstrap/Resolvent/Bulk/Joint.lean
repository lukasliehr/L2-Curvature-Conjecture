import Curvature.Optical.Massive.Besov.Bulk
import Curvature.Optical.Massive.EnergyProduct.Bulk

/-!
# Identifying the two bulk pivots

For `st:fd112-2:resolvent` restriction to the interval subtype is
an onto isometry. Transport all fields with this one map. Its
inverse preserves the joint Borel version up to product null sets,
and both descriptions give the same spatial classes a.e. in time.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Resolvent

open Sharp (X Cutoff slab)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open Massive (Xq Xq_eq realX_congr)
open Massive.EnergyProduct (restrict)
open Massive.Besov (Bulk mem_admissible)
open Fourier.ProductL2 (slice)
open Planar.Bands (restrict_measure)

abbrev Slab (s : ℝ) (V : Type*) [NormedAddCommGroup V] := Lp V 2 (slab s)

variable {s : ℝ} {V Y : Type*} [NormedAddCommGroup V] [NormedAddCommGroup Y]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

local notation "μ" => Measure.prod (intervalMeasure s) (volume : Measure X)

omit [NormedAddCommGroup V] in
theorem restrict_ae_iff {f g : ℝ × X → V} :
    restrict s f =ᵐ[μ] restrict s g ↔ f =ᵐ[slab s] g := by
  have he : MeasurableEmbedding (fun z : Time s × X => (z.1.val,z.2)) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).prodMap MeasurableEmbedding.id
  change _ ↔ ∀ᵐ z ∂slab s, f z = g z
  rw [← (restrict_measure s).map_eq,he.ae_map_iff]
  rfl

section Real
variable [NormedSpace ℝ V] [NormedSpace ℝ Y]

def joint (s : ℝ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Slab s V ≃ₗᵢ[ℝ] Bulk s V := by
  classical
  apply LinearIsometryEquiv.ofSurjective
    (Lp.compMeasurePreservingₗᵢ ℝ _ (restrict_measure s))
  intro u
  let f (z : ℝ × X) := if ht : z.1 ∈ Icc 0 s then u (⟨z.1,ht⟩,z.2) else 0
  have he : MeasurableEmbedding (fun z : Time s × X => (z.1.val,z.2)) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).prodMap MeasurableEmbedding.id
  have h : f ∘ (fun z : Time s × X => (z.1.val,z.2)) = ⇑u :=
    funext fun z => dif_pos z.1.property
  have hf : MemLp f 2 (slab s) := by
    rw [← (restrict_measure s).map_eq,he.memLp_map_measure_iff,h]
    exact Lp.memLp _
  refine ⟨hf.toLp f,Lp.ext ?_⟩
  refine (Lp.coeFn_compMeasurePreserving _ (restrict_measure s)).trans ?_
  exact ((restrict_measure s).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp).trans
    (EventuallyEq.of_eq h)

theorem joint_ae (u : Slab s V) : ⇑(joint s V u) =ᵐ[μ] restrict s u :=
  Lp.coeFn_compMeasurePreserving u (restrict_measure s)

theorem joint_symm_ae (u : Bulk s V) : restrict s ((joint s V).symm u) =ᵐ[μ] u := by
  have h := (joint_ae ((joint s V).symm u)).symm
  rwa [LinearIsometryEquiv.apply_symm_apply] at h

theorem joint_toLp_ae {f : ℝ × X → V} (hf : MemLp f 2 (slab s)) :
    ⇑(joint s V (hf.toLp f)) =ᵐ[μ] restrict s f :=
  (joint_ae _).trans (restrict_ae_iff.mpr hf.coeFn_toLp)

theorem joint_slice (u : Slab s V) :
    slice volume (joint s V u) =ᵐ[intervalMeasure s] fun t => slice volume u t.val :=
  (mem_admissible (Lp.memLp (joint s V u))).version (joint_ae u)

theorem joint_toLp_slice {f : ℝ × X → V} (hf : MemLp f 2 (slab s)) :
    slice volume (joint s V (hf.toLp f)) =ᵐ[intervalMeasure s] fun t => slice volume f t.val :=
  (mem_admissible (Lp.memLp (joint s V (hf.toLp f)))).version (joint_toLp_ae hf)

theorem joint_compLpL (J : V →L[ℝ] Y) (u : Slab s V) :
    joint s Y (J.compLpL 2 _ u) = J.compLpL 2 _ (joint s V u) := by
  apply Lp.ext
  exact (joint_ae (J.compLpL 2 _ u)).trans (((restrict_measure s).quasiMeasurePreserving.ae_eq_comp
    (J.coeFn_compLpL u)).trans (((joint_ae u).symm.fun_comp J).trans
      (J.coeFn_compLpL _).symm))

end Real

section Complex

attribute [local instance] InnerProductSpace.complexToReal

variable [InnerProductSpace ℂ V] [InnerProductSpace ℂ Y]

def slabR (R : Bulk s V →L[ℂ] Bulk s Y) : Slab s V →L[ℝ] Slab s Y :=
  (joint s Y).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((R.restrictScalars ℝ).comp (joint s V).toContinuousLinearEquiv.toContinuousLinearMap)

theorem joint_slabR (R : Bulk s V →L[ℂ] Bulk s Y) (u : Slab s V) :
    joint s Y (slabR R u) = R (joint s V u) :=
  (joint s Y).apply_symm_apply _

end Complex

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem bulk_Xq_congr (χ : Cutoff) {f g : Time s × X → V} (hf : MemLp f 2 μ)
    (he : f =ᵐ[μ] g) : Xq χ .two f = Xq χ .two g := by
  have hu := mem_admissible hf
  rw [Xq_eq χ hu,Xq_eq χ (mem_admissible (hf.ae_eq he))]
  exact realX_congr χ (hu.version he)

theorem joint_Xq (χ : Cutoff) (u : Slab s V) :
    Xq χ .two (joint s V u) = Xq χ .two (restrict s u) :=
  bulk_Xq_congr χ (Lp.memLp (joint s V u)) (joint_ae u)

theorem joint_toLp_Xq (χ : Cutoff) {f : ℝ × X → V} (hf : MemLp f 2 (slab s)) :
    Xq χ .two (joint s V (hf.toLp f)) = Xq χ .two (restrict s f) :=
  bulk_Xq_congr χ (Lp.memLp (joint s V (hf.toLp f))) (joint_toLp_ae hf)

end Curvature.Optical.Bootstrap.Resolvent
