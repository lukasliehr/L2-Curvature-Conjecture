import Curvature.Exterior.PhysicalRays.Differential

/-!
# Transport of the physical momentum through both caps

Lemma 70.28 (`st:fd094-2:physical-rays`). On a fixed slice the time
derivative of a smooth extension agrees with the Hamiltonian on a
whole spatial neighbourhood. This also applies to the bottom and
top time faces, by uniqueness of the one-sided derivative.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Exterior.PhysicalRays

open Angular (Sphere Space)
open Optical.NormalData (Event column)
open Optical.Slab (side)

variable {Λ R R₀ S t : ℝ} (d : ScaledPhase Λ R R₀ S)
    {F : Event → ℝ} {U : Set Event}

private theorem column_eq (w : Sphere) (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ F U)
    (he : EqOn F (fun z => d.ψ z.1 z.2 w) (side d.J Space ∩ U))
    (ht : t ∈ d.J) {Y : Space} (hy : (t,Y) ∈ U) :
    spatialColumn (fderiv ℝ F (t,Y)) = d.p t Y w := by
  have ha := hasFDerivAt_prodMk_right (𝕜 := ℝ) t Y
  have h : F ∘ (fun y => (t,y)) =ᶠ[𝓝 Y] (fun y => d.ψ t y w) := by
    filter_upwards [ha.continuousAt (ho.mem_nhds hy)] with y h
    exact he ⟨⟨ht,mem_univ _⟩,h⟩
  have hd := ((hf.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  change _ = column (fderiv ℝ (fun y => d.ψ t y w) Y)
  rw [← h.fderiv_eq,(hd.comp Y ha).fderiv]
  rfl

private theorem time_eq (w : Sphere) (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ F U)
    (he : EqOn F (fun z => d.ψ z.1 z.2 w) (side d.J Space ∩ U))
    (ht : t ∈ d.J) {Y : Space} (hy : (t,Y) ∈ U) :
    fderiv ℝ F (t,Y) (1,0) = d.H t Y (spatialColumn (fderiv ℝ F (t,Y))) := by
  have ha := (hasDerivAt_id' t).prodMk (hasDerivAt_const t Y)
  have hd := ((hf.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hh : HasDerivWithinAt (fun v => d.ψ v Y w) (fderiv ℝ F (t,Y) (1,0)) d.J t := by
    refine (hd.comp_hasDerivAt t ha).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ ht
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ha.continuousAt (ho.mem_nhds hy))] with v hv hv'
    exact (he ⟨⟨hv,mem_univ _⟩,hv'⟩).symm
  rw [column_eq d w ho hf he ht hy]
  exact (uniqueDiffOn_Icc d.end_pos t ht).eq_deriv _ hh (d.ψ_time ht Y w)

theorem transport_within (ht : t ∈ d.J) (Y : Space) (w : Sphere) :
    ∃ L : Event →L[ℝ] Space, HasFDerivWithinAt (fun z => d.p z.1 z.2 w) L
      (side d.J Space) (t,Y) ∧ L (1,d.V t Y (d.p t Y w)) = d.W t Y (d.p t Y w) := by
  obtain ⟨U,F,ho,hy,hf,he⟩ := (d.ψ_fixed w (t,Y) ⟨ht,mem_univ _⟩).open_extension
  have hp := column_eq d w ho hf he ht hy
  have hn := d.p_ne_zero ht Y w
  rw [← hp] at hn
  have heq : (fun y => fderiv ℝ F (t,y) (1,0)) =ᶠ[𝓝 Y]
      (fun y => d.H t y (spatialColumn (fderiv ℝ F (t,y)))) := by
    filter_upwards [(hasFDerivAt_prodMk_right (𝕜 := ℝ) t Y).continuousAt
      (ho.mem_nhds hy)] with y h
    exact time_eq d w ho hf he ht h
  obtain ⟨L,hL,h⟩ := differentiate d ht Y (hf.contDiffAt (ho.mem_nhds hy)) hn heq
  rw [hp] at h
  refine ⟨L,hL.hasFDerivWithinAt.congr_of_eventuallyEq ?_ hp.symm,h⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hy)] with z hz hz'
  exact (column_eq d w ho hf he hz.1 hz').symm

theorem transport (ht : t ∈ Ioo 0 (S/R)) (Y : Space) (w : Sphere) :
    deriv (fun v => d.q v Y w) t +
      fderiv ℝ (fun y => d.q t y w) Y (d.V t Y (d.p t Y w)) =
        d.W t Y (d.p t Y w) := by
  obtain ⟨L,hL,h⟩ := transport_within d (Ioo_subset_Icc_self ht) Y w
  have hu := hL.hasFDerivAt
    (prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) univ_mem)
  have h₁ : HasDerivAt (fun v => d.p v Y w) (L (1,0)) t := by
    have hh := hu.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t Y))
    exact hh
  have h₂ : HasFDerivAt (fun y => d.p t y w) (L.comp (ContinuousLinearMap.inr ℝ ℝ Space)) Y :=
    hu.comp Y (hasFDerivAt_prodMk_right (𝕜 := ℝ) t Y)
  unfold ScaledPhase.q
  rw [deriv_sub_const,fderiv_sub_const,h₁.deriv,h₂.fderiv,ContinuousLinearMap.comp_apply,
    ← map_add]
  simpa using h

theorem along {I : Set ℝ} (hI : I ⊆ d.J) (ht : t ∈ I) {X : ℝ → Space} (w : Sphere)
    (hd : HasDerivWithinAt X (d.V t (X t) (d.p t (X t) w)) I t) :
    HasDerivWithinAt (fun v => d.p v (X v) w) (d.W t (X t) (d.p t (X t) w)) I t := by
  obtain ⟨L,hL,h⟩ := transport_within d (hI ht) (X t) w
  rw [← h]
  have hm : MapsTo (fun v => (v,X v)) I (side d.J Space) :=
    fun _ hv => ⟨hI hv,mem_univ _⟩
  have hh := hL.comp_hasDerivWithinAt t ((hasDerivAt_id' t).hasDerivWithinAt.prodMk hd) hm
  exact hh

end Curvature.Exterior.PhysicalRays
