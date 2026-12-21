import Curvature.Registration.Family.Scalar.Cut

/-!
# Scalar arrays in the normal labels of the registered strip

For `st:fm195-2:strip-energy`, only local smooth representatives
near the region and its graph are used. The coordinate differential
equals the original spacetime differential on every vector, including
the two temporal endpoints.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Model)
open Extension.Classical (Choices Setup)
open ScalarRegion (CutData Germ Field)
local notation "L" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "Z" => 𝓘(ℝ,Model)

namespace UnitSlab

variable (R : UnitSlab true) {f : R.M → ℝ} {p : Model}

theorem scalar_germ (hp : p ∈ SpatialCap.slab)
    (h : ∀ a, R.Y p ∈ (extChartAt L a).source → ∃ τ U, ScalarRepresentative L f a (R.Y p) τ U) :
    Germ SpatialCap.slab p (f ∘ R.Y) := by
  obtain ⟨B,hB⟩ := R.patch_at hp
  have he (z : Model) (hz : z ∈ SpatialCap.slab) (hw : z ∈ B.W) :
      R.Y z ∈ (extChartAt L B.a).source ∧ B.R.f z = extChartAt L B.a (R.Y z) :=
    ⟨B.R.maps _ hz.1 z.2 (mem_univ _) (B.sub hw),B.R.agrees _ hz.1 z.2 (mem_univ _) (B.sub hw)⟩
  obtain ⟨τ,U,hτ⟩ := h B.a (he p hp hB).1
  have hc := B.R.smooth.mono B.sub
  refine ⟨τ ∘ B.R.f,B.W ∩ B.R.f ⁻¹' U,
    hc.continuousOn.isOpen_inter_preimage B.pull.source.isOpen hτ.isOpen,
    ⟨hB,?_⟩,hτ.smooth.comp (hc.mono inter_subset_left) inter_subset_right,fun z hz => ?_⟩
  · rw [mem_preimage,(he p hp hB).2]
    exact hτ.mem
  · obtain ⟨hm,he'⟩ := he z hz.1 hz.2.1
    rw [Function.comp_apply,he']
    exact hτ.agrees _ hm (he' ▸ hz.2.2)

end UnitSlab

namespace Family.Base

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A) {ι : Type*} (z : ι → I.cap.R.M → ℝ) (hz : I.Smooth z)

include hz in
theorem scalar_extension (i : ι) {p : Model} (hp : p ∈ I.cut.Ω ∪ I.cut.Γ) :
    ∀ a, I.cap.R.Y p ∈ (extChartAt L a).source →
      ∃ τ U, ScalarRepresentative L (z i) a (I.cap.R.Y p) τ U := by
  obtain ⟨V,_,hs,hh⟩ := hz
  exact hh i _ (hs (I.image_eq ▸ mem_image_of_mem I.cap.R.Y hp))

include hz in
theorem scalar_smooth (i : ι) {p : Model} (hp : p ∈ I.cut.Ω ∪ I.cut.Γ) :
    ContMDiffAt L 𝓘(ℝ,ℝ) ∞ (z i) (I.cap.R.Y p) := by
  let q := I.cap.R.Y p
  obtain ⟨τ,U,h⟩ := I.scalar_extension z hz i hp q (mem_extChartAt_source _)
  have hc := (h.smooth.contDiffAt (h.isOpen.mem_nhds h.mem)).contMDiffAt
  refine (hc.comp q contMDiffAt_extChartAt).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := L) q,
    (continuousAt_extChartAt (I := L) q).preimage_mem_nhds (h.isOpen.mem_nhds h.mem)]
      with r hr hu
  exact (h.agrees r hr hu).symm

def field (hz : I.Smooth z) : Field I.cut ι where
  z i := z i ∘ I.cap.R.Y
  smooth i _ hp := Germ.restrict
    (I.cap.R.scalar_germ (I.cut_sub (I.cut.union_subset hp)) (I.scalar_extension z hz i hp))
    I.cut_sub

theorem d_eq (i : ι) {p : Model} (hp : p ∈ I.cut.Ω ∪ I.cut.Γ) (v : Model) :
    (I.field z hz).d i p v =
      mvfderiv L (z i) (I.cap.R.Y p) (I.cap.R.frame p.1 p.2 v) := by
  have hm := I.cut.union_subset hp
  have hd : MDifferentiableWithinAt Z L I.cap.R.Y I.cut.O p :=
    ((I.cap.R.Y_smooth.mono I.cut_sub) p hm).mdifferentiableWithinAt (by simp)
  have hh := mfderiv_comp_mfderivWithin p
    ((I.scalar_smooth z hz i hp).mdifferentiableAt (by simp)) hd
    (I.cut.unique p hm).uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin] at hh
  rw [I.cap.R.frame_eq_on I.cut.unique I.cut_sub hm]
  exact DFunLike.congr_fun hh v

end Family.Base
end Curvature.Registration
