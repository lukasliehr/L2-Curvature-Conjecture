import Curvature.Optical.NormalRays.Momentum.Regular
import Curvature.Exterior.PhysicalRays.Differential

/-!
# Transport of a phase gradient at nonzero momenta

Lemma `st:fd031-1:phase-momentum`. The time equation on a whole
spatial slice determines the mixed derivative of an open extension.
Symmetry of its Hessian then cancels the velocity of the Hamiltonian
characteristic at the momentum of the phase.
-/

open Filter Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.NormalData

open Angular (Sphere Space)
open Slab (side)
open Exterior.PhysicalRays (spatialColumn spatialColumn_inner)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 550000

variable {B : NormalBounds} {D : NormalData B} {σ : Sign} {I : Set ℝ} {u : Family}
    {t : ℝ} {x : Space} {w : Sphere} {F : Event → ℝ} {U : Set Event}

theorem symbol_derivative (ht : t ∈ Icc 0 B.L) {p : Space} (hp : p ≠ 0)
    (v q : Space) :
    fderiv ℝ (fun z : State => D.H σ t z.1 z.2) (x,p) (v,q) =
      ⟪D.Hx σ t x p,v⟫ + ⟪D.Hp σ t x p,q⟫ := by
  obtain ⟨h₁,h₂⟩ := D.state_partials σ ht x hp v q
  rw [h₁,h₂,← map_add]
  simp

private theorem differentiate (ht : t ∈ Icc 0 B.L) (hf : ContDiffAt ℝ ∞ F (t,x))
    (hp : spatialColumn (fderiv ℝ F (t,x)) ≠ 0)
    (he : (fun y => fderiv ℝ F (t,y) (1,0)) =ᶠ[𝓝 x]
      (fun y => D.H σ t y (spatialColumn (fderiv ℝ F (t,y))))) :
    let p := spatialColumn (fderiv ℝ F (t,x))
    ∃ L : Event →L[ℝ] Space, HasFDerivAt (spatialColumn ∘ fderiv ℝ F) L (t,x) ∧
      L (1,-D.Hp σ t x p) = D.Hx σ t x p := by
  intro p
  let A := fderiv ℝ (fderiv ℝ F) (t,x)
  let L := spatialColumn.comp A
  have hA : HasFDerivAt (fderiv ℝ F) A (t,x) :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hL : HasFDerivAt (spatialColumn ∘ fderiv ℝ F) L (t,x) :=
    spatialColumn.hasFDerivAt.comp (t,x) hA
  refine ⟨L,hL,?_⟩
  have hx := hasFDerivAt_prodMk_right (𝕜 := ℝ) t x
  have h₁ := (Chart.hasFDerivAt_eval hA (1,0)).comp x hx
  have h₂ := ((D.H_smooth σ ht x hp).differentiableAt
    (by simp)).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hL.comp x hx))
  have hd := h₁.unique (h₂.congr_of_eventuallyEq he)
  have hs := (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).isSymmSndFDerivAt
    (by simp)
  apply ext_inner_right ℝ
  intro v
  have hh : A (0,v) (1,0) =
      fderiv ℝ (fun z : State => D.H σ t z.1 z.2) (x,p) (v,L (0,v)) :=
    DFunLike.congr_fun hd v
  rw [symbol_derivative ht (p := p) hp] at hh
  change ⟪spatialColumn (A (1,-D.Hp σ t x p)),v⟫ = _
  rw [spatialColumn_inner,show A (1,-D.Hp σ t x p) (0,v) = A (0,v) (1,-D.Hp σ t x p)
    from hs.eq _ _,show (1,-D.Hp σ t x p) = ((1:ℝ),(0:Space)) + (0,-D.Hp σ t x p)
      from by simp,map_add,hh,← spatialColumn_inner,inner_neg_right,
      real_inner_comm (D.Hp σ t x p)]
  exact add_neg_cancel_right _ _

private theorem column_eq (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ F U)
    (he : EqOn F (fun z => u (z.1,z.2,w)) (side I Space ∩ U)) (ht : t ∈ I)
    (hx : (t,x) ∈ U) :
    spatialColumn (fderiv ℝ F (t,x)) = momentum u t x w :=
  congrArg column (Slab.spatial_extension ho hf he ⟨⟨ht,mem_univ _⟩,hx⟩)

private theorem time_eq (hu : D.Phase σ I u) (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ F U)
    (he : EqOn F (fun z => u (z.1,z.2,w)) (side I Space ∩ U)) (ht : t ∈ I)
    (hx : (t,x) ∈ U) :
    fderiv ℝ F (t,x) (1,0) = D.H σ t x (spatialColumn (fderiv ℝ F (t,x))) := by
  have ha := (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  have hd := ((hf.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hh : HasDerivWithinAt (fun r => u (r,x,w)) (fderiv ℝ F (t,x) (1,0)) I t := by
    refine (hd.comp_hasDerivAt t ha).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ ht
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ha.continuousAt (ho.mem_nhds hx))] with r hr hr'
    exact (he ⟨⟨hr,mem_univ _⟩,hr'⟩).symm
  rw [column_eq ho hf he ht hx]
  exact (hu.window.unique t ht).eq_deriv _ hh (hu.equation t ht x w)

theorem Phase.momentum_transport (hu : D.Phase σ I u) (ht : t ∈ I)
    (hn : momentum u t x w ≠ 0) :
    ∃ L : Event →L[ℝ] Space, HasFDerivWithinAt (fun z => momentum u z.1 z.2 w) L
      (side I Space) (t,x) ∧
      L (1,-D.Hp σ t x (momentum u t x w)) = D.Hx σ t x (momentum u t x w) := by
  obtain ⟨U,F,ho,hx,hf,he⟩ := (fixed_angle hu.smooth w (t,x) ⟨ht,mem_univ _⟩).open_extension
  have hp := column_eq ho hf he ht hx
  rw [← hp] at hn
  have heq : (fun y => fderiv ℝ F (t,y) (1,0)) =ᶠ[𝓝 x]
      (fun y => D.H σ t y (spatialColumn (fderiv ℝ F (t,y)))) := by
    filter_upwards [(hasFDerivAt_prodMk_right (𝕜 := ℝ) t x).continuousAt
      (ho.mem_nhds hx)] with y hy
    exact time_eq hu ho hf he ht hy
  obtain ⟨L,hL,h⟩ := differentiate (hu.window.subset ht) (hf.contDiffAt (ho.mem_nhds hx)) hn heq
  rw [hp] at h
  refine ⟨L,hL.hasFDerivWithinAt.congr_of_eventuallyEq ?_ hp.symm,h⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx)] with z hz hz'
  exact (column_eq ho hf he hz.1 hz').symm

end Curvature.Optical.NormalData
