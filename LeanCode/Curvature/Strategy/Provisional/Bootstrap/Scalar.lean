import Curvature.Optical.Bootstrap.GraphPair
import Curvature.Optical.FixedFace.Traces.Primitive
import Curvature.Parabolic.Fourier.Components.Physical

/-!
# The first components of the scalar pair

For `st:fd152-4:bootstrap`. The scalar pair of `st:a16-sharp:main` solves `∂_tW + E = (nρ,nσ)` with
five norms. Its first components are the primitive data of `st:fd149-2:curvature-data` for `nρ`:
the same bulk versions, the same path in `H¹`, and four norms whose sum is at most the five norms.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphPair

open FixedFace.Traces (Primitive Sections)
open Heat (Profiles)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open Massive.Slice (half)
open Parabolic (disassemble)
open Planar.Bands (extend extend_mem extend_norm)
open Sharp (X Cutoff slab openSlab)
open Sobolev (L2Class Hs)

variable {C : Cutoff} {p : Profiles} {K₀ h η s B : ℝ} {A : SmallFace C p K₀ h η s}
  {W : Time s → Hs.realSpace 1 2 X} {D : Time s → L2Class 2 X} {w₀ : Hs.realSpace (1/2) 2 X}
  {E : Time s → Hs.realSpace (1/2) 2 X} {w d e : PlaneEvent → X}

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

private theorem component_path {r : ℝ} {hr : 0 ≤ r} {U : Time s → Hs.realSpace r 2 X}
    (hU : Continuous U) {u : PlaneEvent → X}
    (hu : BulkVersion (fun a => Hs.realPhysical hr (U a)) u) (i : Fin 2) :
    Sections hr s (fun z => u z i) (extend fun a => disassemble r 2 (Fin 2) (U a) i) where
  path := (extend_memLp ((Parabolic.map r 2 (EuclideanSpace.proj i)).continuous.comp hU)).1
  joint := ((EuclideanSpace.proj i : X →L[ℝ] ℝ).continuous.comp_stronglyMeasurable
    hu.borel).aestronglyMeasurable
  ae := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [show extend (fun a => disassemble r 2 (Fin 2) (U a) i) t =
      disassemble r 2 (Fin 2) (U ⟨t,ht⟩) i from extend_mem _ ⟨t,ht⟩]
    refine (Parabolic.disassemble_physical hr (U ⟨t,ht⟩) i).trans ?_
    exact (hu.slices ⟨t,ht⟩).mono fun x hx => congrArg (fun v : X => v i) hx

private theorem component_le {r : ℝ} (U : Time s → Hs.realSpace r 2 X) (i : Fin 2) :
    eLpNorm (extend fun a => disassemble r 2 (Fin 2) (U a) i) 2 (Sharp.time s) ≤
      eLpNorm U 2 (intervalMeasure s) := by
  refine (extend_norm 2 _).trans_le (eLpNorm_mono fun a => ?_)
  refine ((Parabolic.map r 2 (EuclideanSpace.proj i)).le_opNorm (U a)).trans ?_
  refine mul_le_of_le_one_left (norm_nonneg _) ((Parabolic.map_norm r 2 _).trans ?_)
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]
    exact PiLp.norm_apply_le v i

namespace Solution

/-- The primitive data of `nρ` given by the first components of a scalar pair. -/
def first (H : Solution A B W D w₀ E w d e) : Primitive s (fun z => scalarDatum A z 0) where
  W z := w z 0
  path := extend fun a => disassemble 1 2 (Fin 2) (W a) 0
  sections := component_path H.continuous H.value 0
  G z := d z 0
  measurable := ((EuclideanSpace.proj 0 : X →L[ℝ] ℝ).continuous.comp_stronglyMeasurable
    H.rate.borel).aestronglyMeasurable
  E z := e z 0
  error := extend fun a => disassemble (1/2) 2 (Fin 2) (E a) 0
  half := component_path H.error H.correction 0
  transport := H.weak.weak.postcomp (EuclideanSpace.proj 0 : X →L[ℝ] ℝ)
  split φ := by
    have h₁ := (Sobolev.weakDeriv_nil_iff.mp H.weak.equation).2
    exact Sobolev.test_integral_congr φ (h₁.symm.mono fun z hz =>
      congrArg (fun v : X => v 0) hz)

/-- The four norms of the first components are at most the five norms of the pair. -/
theorem first_size (H : Solution A B W D w₀ E w d e) :
    H.first.size ≤ ENNReal.ofReal (B*η) := by
  have h₁ : eLpNorm H.first.path 2 (Sharp.time s) ≤ eLpNorm W 2 (intervalMeasure s) :=
    component_le W 0
  have h₂ : eLpNorm H.first.G 2 (slab s) ≤ eLpNorm D 2 (intervalMeasure s) := by
    refine le_trans (eLpNorm_mono fun z => ?_) H.rate.norm_eq.le
    exact PiLp.norm_apply_le (d z) 0
  have h₃ : Sharp.tx s ⊤ 4 H.first.W ≤
      ⨆ t, eLpNorm (Hs.realPhysical zero_le_one (W t)) 4 volume := by
    rw [Sharp.tx,eLpNorm_exponent_top]
    refine eLpNormEssSup_le_of_ae_enorm_bound ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    refine le_trans ?_ (le_iSup (fun t : Time s =>
      eLpNorm (Hs.realPhysical zero_le_one (W t)) 4 volume) ⟨t,ht⟩)
    rw [enorm_eq_self,eLpNorm_congr_ae (H.value.slices ⟨t,ht⟩)]
    exact eLpNorm_mono fun x => PiLp.norm_apply_le (w (t,x)) 0
  have h₄ : eLpNorm H.first.error 2 (Sharp.time s) ≤ eLpNorm E 2 (intervalMeasure s) :=
    component_le E 0
  refine le_trans ?_ H.bound
  refine (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄).trans ?_
  exact add_le_add_left (add_le_add_left le_self_add _) _

end Solution
end Curvature.Optical.Bootstrap.GraphPair
