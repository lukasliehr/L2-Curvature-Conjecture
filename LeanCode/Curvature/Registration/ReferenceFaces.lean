import Curvature.Registration.ReferenceFaces.Plane

/-!
# Full optical faces and restrictions in time

Lemma `st:fd188-1:faces`. The rotated phase coordinates have the
original clock in the first factor and the phase value in spatial
coordinate zero. Both directions have smooth representatives even
at the time faces. The measures in the disintegration are the ones
used by the reference flux estimates.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Registration.UnitPhase

open Harmonic (X)
open Temporal (Model)
open Angular (Sphere)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "B" => 𝓘(ℝ,ℝ × X)
variable {terminal : Bool} {R : UnitSlab terminal}
    (P : UnitPhase R) (θ : Sphere)

theorem spatial_smooth : ContMDiff A S ∞ (P.spatial θ) := by
  intro p
  obtain ⟨F,U,ho,hm,hf,he⟩ := P.spatial_extension θ p p (mem_extChartAt_source _)
  have hc := (hf.contDiffAt (ho.mem_nhds hm)).contMDiffAt
  refine (hc.comp p contMDiffAt_extChartAt).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := A) p,
    (continuousAt_extChartAt (I := A) p).preimage_mem_nhds (ho.mem_nhds hm)] with q hq hu
  exact (he _ hq hu).symm

theorem parameter_smooth :
    ContMDiffOn B A ∞ (P.parameter θ) (R.J.carrier ×ˢ (univ : Set X)) := by
  let D := R.J.carrier ×ˢ (univ : Set X)
  rintro ⟨r,x⟩ hx
  let p := P.parameter θ (r,x)
  obtain ⟨F,U,ho,hm,hf,he⟩ :=
    P.inverse_extension θ ⟨r,hx.1⟩ x p (mem_extChartAt_source _)
  have hmap : MapsTo F (D ∩ U) (extChartAt A p).target := by
    intro z hz
    obtain ⟨h,h'⟩ := he z hz.2 hz.1.1
    rw [h']
    exact (extChartAt A p).map_source h
  have hc := (contMDiffOn_extChartAt_symm (I := A) (n := ∞) p).comp
    (hf.contMDiffOn.mono inter_subset_right) hmap
  have hh : ContMDiffOn B A ∞ (P.parameter θ) (D ∩ U) := by
    apply hc.congr
    intro z hz
    obtain ⟨h,h'⟩ := he z hz.2 hz.1.1
    rw [Function.comp_apply,h',(extChartAt A p).left_inv h]
  exact (hh (r,x) ⟨hx,hm⟩).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin _ (ho.mem_nhds hm))

theorem global_coordinates :
    ContMDiff A B ∞ (fun p => (R.τ p,rotate θ (P.spatial θ p))) ∧
    ContMDiffOn B A ∞ (fun z : Model => P.parameter θ (z.1,(rotate θ).symm z.2))
      (R.J.carrier ×ˢ (univ : Set X)) ∧
    (∀ p, (P.rotated θ p).1.val = R.τ p ∧ (P.rotated θ p).2 0 = P.u θ p) ∧
    ∀ v, P.rotated θ '' {p | P.u θ p = v} = {z | z.2 0 = v} := by
  have hf : ContMDiff S S ∞ (rotate θ) :=
    (rotate θ).toContinuousLinearEquiv.contDiff.contMDiff
  have hi : ContDiff ℝ ∞ (rotate θ).symm := (rotate θ).symm.toContinuousLinearEquiv.contDiff
  have hm : ContDiff ℝ ∞ (fun z : Model => (z.1,(rotate θ).symm z.2)) :=
    contDiff_fst.prodMk (hi.comp contDiff_snd)
  exact ⟨R.slab.clock_smooth.prodMk_space (hf.comp (P.spatial_smooth θ)),
    (P.parameter_smooth θ).comp hm.contMDiff.contMDiffOn (fun _ hz => ⟨hz.1,trivial⟩),
    P.rotated_apply θ,P.plane θ⟩

theorem rotated_parameter (r : R.J) (x : X) :
    P.parameter θ (r.val,(rotate θ).symm x) = (P.rotated θ).symm (r,x) :=
  P.parameter_eq θ r _

def globalHomeomorph : R.M ≃ₜ R.J × X where
  toEquiv := P.rotated θ
  continuous_toFun := by
    have hc := (P.global_coordinates θ).1.continuous
    exact (hc.fst.subtype_mk R.slab.values).prodMk hc.snd
  continuous_invFun := by
    have hc : Continuous (fun z : R.J × X => (z.1.val,z.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have hm : MapsTo (fun z : R.J × X => (z.1.val,z.2)) univ
        (R.J.carrier ×ˢ (univ : Set X)) := fun z _ => ⟨z.1.property,trivial⟩
    refine continuousOn_univ.mp (((P.global_coordinates θ).2.1.continuousOn.comp
      hc.continuousOn hm).congr ?_)
    exact fun z _ => (P.rotated_parameter θ z.1 z.2).symm

theorem cut_disintegration {I : Set ℝ} (hi : I.OrdConnected) :
    Coarea.SheetDisintegration (R.dV.restrict (R.τ ⁻¹' I))
      (fun v => (P.μL θ v).restrict {p | R.τ p.val ∈ interior I}) (P.b θ) ∧
    R.dV.restrict (R.τ ⁻¹' I) = R.dV.restrict (R.τ ⁻¹' interior I) ∧
    ∀ v, (P.μL θ v).restrict {p | R.τ p.val ∈ I} =
      (P.μL θ v).restrict {p | R.τ p.val ∈ interior I} := by
  have hv := P.volume_ends θ hi
  refine ⟨?_,hv,fun v => Measure.restrict_congr_set (P.face_ends θ hi v)⟩
  rw [hv]
  exact P.restrict θ isOpen_interior.measurableSet

theorem degenerate {I : Set ℝ} (hi : I.OrdConnected) (he : interior I = ∅) :
    R.dV.restrict (R.τ ⁻¹' I) = 0 ∧
    ∀ v, (P.μL θ v).restrict {p | R.τ p.val ∈ I} = 0 := by
  obtain ⟨_,hv,ha⟩ := P.cut_disintegration θ hi
  constructor
  · rw [hv,he,preimage_empty,Measure.restrict_empty]
  · intro v
    rw [ha v,he]
    simp

theorem single_time (r : ℝ) :
    R.dV.restrict (R.τ ⁻¹' {r}) = 0 ∧
    ∀ v, (P.μL θ v).restrict {p | R.τ p.val = r} = 0 :=
  P.degenerate θ ordConnected_singleton (interior_singleton r)

end Curvature.Registration.UnitPhase
