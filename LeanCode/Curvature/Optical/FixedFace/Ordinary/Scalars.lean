import Curvature.Optical.FixedFace.Ordinary.Sizes
import Curvature.Optical.FixedFace.Ordinary.TraceRows

/-!
# Derivatives of scalars on the face, and the first inequalities

For `st:first-optical:fixed-ordinary:energy`. On scalars the connection of the plane energy is the
derivative over the slab. The Riccati, torsion and trace rows then give the pointwise bounds of
`∇_L^Pχ`, `∇_L^Pζ` and `Lτ` used in the first step. All constants are numerical.
-/

open Filter Function Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.FixedFace.Charts

open AngularGeometry (one one_apply two two_apply)
open AngularGeometry.NormalSlab
open Bel (ChartPoint ChartSpace)
open Cylinder (Base domain)
open Heat.Plane (X)
open NormalizedPhase.Interval
open PlaneEnergy (form)
open Projection
open Sharp.Frame (Smooth)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K)

theorem nablaP_zeroth {g : ChartPoint → ℝ} (hg : ContDiffOn ℝ ∞ g (Lapse.slab S)) {p : ChartPoint}
    (hp : p ∈ Lapse.slab S) (W : ChartPoint) (w : Fin 0 → ChartSpace) :
    C.nablaP (fun y => zeroth (g y)) p W w = fderivWithin ℝ g (Lapse.slab S) p W := by
  have h := C.nablaP_rule (R := fun y => zeroth (g y)) hp
    ((zeroth.contDiff.comp_contDiffOn hg p hp).differentiableWithinAt (by simp))
    (Y := fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) W
  rw [Finset.univ_eq_empty,Finset.sum_empty,add_zero] at h
  rw [Subsingleton.elim w fun i => (fun i : Fin 0 => i.elim0 : Fin 0 → ChartPoint → ChartSpace) i p]
  exact h.symm

variable (v : ℝ) {s : ℝ} (hs : s ∈ Ioc 0 S) {z : Base}

local notation "𝔭" => C.faceIn v z
local notation "φ" => screenFrame C v hs z

theorem DL_onFace {g : ChartPoint → ℝ} (hg : ContDiffOn ℝ ∞ g (Lapse.slab S)) (hz : z ∈ domain s) :
    (C.plane v hs).DL (C.onFace v g) z =
      C.onFace v (fun p => fderivWithin ℝ g (Lapse.slab S) p (L B C.U p)) z := by
  refine (C.DL_face v hs (zeroth.contDiff.comp_contDiffOn hg) hz).trans (form_ext fun w => ?_)
  rw [onFace,form_faceField,form_faceField]
  exact C.nablaP_zeroth hg (C.faceIn_maps v hs hz) _ _

theorem gradient_onFace {g : ChartPoint → ℝ} (hg : ContDiffOn ℝ ∞ g (Lapse.slab S))
    (hz : z ∈ domain s) :
    (C.plane v hs).gradient (C.onFace v g) z = C.sectionGradient v g z := by
  refine form_ext fun w => ?_
  have hw : w = Fin.cons (w 0) Fin.elim0 := funext fun i => by fin_cases i; rfl
  rw [hw]
  refine (C.gradient_face v hs (zeroth.contDiff.comp_contDiffOn hg) hz (w 0) Fin.elim0).trans ?_
  rw [sectionGradient,form_faceField]
  exact C.nablaP_zeroth hg (C.faceIn_maps v hs hz) _ _

include hs in
/-- The screen frame over the open time interval belongs to an interior point of the slab. -/
theorem interior_frame (hz : z.1 ∈ Ioo 0 s) : ∃ q : Interior B, slabPoint q = 𝔭 ∧
    ScreenPair (B.g (slabPoint q)) (V B C.U (slabPoint q)) φ := by
  obtain ⟨q,hq,-,-⟩ := C.exists_interior v hs hz
  exact ⟨q,hq,by rw [hq]; exact screenFrame_pair C v hs ⟨Ioo_subset_Icc_self hz,mem_univ _⟩⟩

private theorem closed (hz : z.1 ∈ Ioo 0 s) : z ∈ domain s :=
  ⟨Ioo_subset_Icc_self hz,mem_univ _⟩

/-- The Riccati row on the face. -/
theorem riccati_le : ∀ z ∈ domain s, (C.plane v hs).length ((C.plane v hs).DL (C.shear v)) z ≤
    12 * (C.raySize v hs z * (C.plane v hs).length (C.shear v) z) +
      4 * C.curvatureSize v hs z := by
  have hF := C.shear_smooth v hs
  have hc := (C.plane v hs).length_continuous hF
  refine le_strip hs.1 ((C.plane v hs).length_continuous ((C.plane v hs).DL_smooth hF))
    ((((C.raySize_continuous v hs).mul hc).const_mul 12).add
      ((C.curvatureSize_continuous v hs).const_mul 4)) fun z hz => ?_
  obtain ⟨q,hq,hf⟩ := C.interior_frame v hs hz
  have hz' := closed hz
  rw [C.shear_eq,C.length_DL v hs hz' (two_smooth C.nullForm_smooth),← C.shear_eq]
  refine (C.bound_two v hs hz' (M := 3 * (C.raySize v hs z *
    (C.plane v hs).length (C.shear v) z) + C.curvatureSize v hs z) fun i j => ?_).trans
      (by linarith only)
  have h := C.row_riccati q hf i j
  rw [hq] at h
  have hχ (i j) := C.chi_entry v hs hz' i j
  have hq' (i j) := C.ray_entries v hs hz' i j
  have h₁ (l) := product_bounds (hq' i l).1 (hχ l j)
  have h₂ := product_bounds (hq' i j).2.2.2 (hχ i j)
  have h₃ := abs_le.mp (C.curvature_entries v hs hz' i j).1
  rw [h,Fin.sum_univ_two]
  exact abs_le.mpr ⟨by linarith only [h₁ 0,h₁ 1,h₂,h₃],by linarith only [h₁ 0,h₁ 1,h₂,h₃]⟩

/-- The torsion row on the face. -/
theorem torsion_le : ∀ z ∈ domain s, (C.plane v hs).length ((C.plane v hs).DL (C.torsion v)) z ≤
    8 * (C.raySize v hs z * (C.plane v hs).length (C.shear v) z) +
      2 * C.curvatureSize v hs z := by
  have hF := C.torsion_smooth v hs
  have hc := (C.plane v hs).length_continuous (C.shear_smooth v hs)
  refine le_strip hs.1 ((C.plane v hs).length_continuous ((C.plane v hs).DL_smooth hF))
    ((((C.raySize_continuous v hs).mul hc).const_mul 8).add
      ((C.curvatureSize_continuous v hs).const_mul 2)) fun z hz => ?_
  obtain ⟨q,hq,hf⟩ := C.interior_frame v hs hz
  have hz' := closed hz
  rw [torsion,C.length_DL v hs hz' (one_smooth C.zeta_smooth)]
  refine (C.bound_one v hs hz' (M := 4 * (C.raySize v hs z *
    (C.plane v hs).length (C.shear v) z) + C.curvatureSize v hs z) fun i => ?_).trans
      (by linarith only)
  have h := C.row_torsion q hf i
  rw [hq] at h
  have hχ (i j) := C.chi_entry v hs hz' i j
  have hq' (i j) := C.ray_entries v hs hz' i j
  have h₁ (l) := product_bounds (hq' l l).2.1 (hχ i l)
  have h₂ (l) := product_bounds (hq' l l).2.2.1 (hχ i l)
  have h₃ := abs_le.mp (C.curvature_entries v hs hz' i i).2.1
  rw [h,Fin.sum_univ_two]
  exact abs_le.mpr ⟨by linarith only [h₁ 0,h₁ 1,h₂ 0,h₂ 1,h₃],
    by linarith only [h₁ 0,h₁ 1,h₂ 0,h₂ 1,h₃]⟩

/-- The traced row on the face. -/
theorem trace_le : ∀ z ∈ domain s,
    (C.plane v hs).length ((C.plane v hs).DL (C.onFace v C.tau)) z ≤
      20 * (C.raySize v hs z * (C.plane v hs).length (C.shear v) z) := by
  have hF := C.onFace_smooth v hs C.tau_smooth
  have hc := (C.plane v hs).length_continuous (C.shear_smooth v hs)
  refine le_strip hs.1 ((C.plane v hs).length_continuous ((C.plane v hs).DL_smooth hF))
    (((C.raySize_continuous v hs).mul hc).const_mul 20) fun z hz => ?_
  obtain ⟨q,hq,hf⟩ := C.interior_frame v hs hz
  have hz' := closed hz
  rw [PlaneEnergy.length,C.DL_onFace v hs C.tau_smooth hz',← PlaneEnergy.length,
    C.length_value v hs hz']
  have h := C.row_trace q hf
  rw [hq] at h
  have hl := C.shear_le v hs z
  have ht (i j) := C.trace_entries v hs hz' i j
  have h₁ := product_bounds ((ht 0 0).2.2.1.trans (mul_le_mul_of_nonneg_left hl zero_le_two))
    (ht 0 0).2.2.1
  have h₂ (i j) := product_bounds
    ((ht i j).2.2.2.trans (mul_le_mul_of_nonneg_left hl zero_le_two)) (ht i j).2.2.2
  have h₃ := product_bounds (C.ray_entries v hs hz' 0 0).2.2.2 (ht 0 0).2.2.1
  rw [h]
  simp only [Fin.sum_univ_two]
  exact abs_le.mpr ⟨by linarith only [h₁,h₂ 0 0,h₂ 0 1,h₂ 1 0,h₂ 1 1,h₃],
    by linarith only [h₁,h₂ 0 0,h₂ 0 1,h₂ 1 0,h₂ 1 1,h₃]⟩

end Curvature.Optical.FixedFace.Charts
