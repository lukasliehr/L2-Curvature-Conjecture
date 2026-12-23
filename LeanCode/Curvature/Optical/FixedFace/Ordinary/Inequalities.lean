import Curvature.Optical.FixedFace.Ordinary.Hodge

/-!
# Pointwise inequalities from the section and incoming rows

For `st:first-optical:fixed-ordinary:energy`. The incoming shear, the Codazzi, torsion and Gauss
rows and the mass row on the face, with every quadratic term bounded by the square of the size of
the zero order fields and one factor of small ray norm kept in the mass row.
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
open Projection
open Sharp.Frame (Smooth)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (v : ℝ) {s : ℝ}
  (hs : s ∈ Ioc 0 S) {z : Base}

local notation "𝔭" => C.faceIn v z
local notation "φ" => screenFrame C v hs z

theorem square_continuous : ContinuousOn (fun z => C.totalSize v hs z ^ 2) (domain s) :=
  (C.totalSize_continuous v hs).pow 2

private theorem closed (hz : z.1 ∈ Ioo 0 s) : z ∈ domain s :=
  ⟨Ioo_subset_Icc_self hz,mem_univ _⟩

theorem slope_entry (hz : z ∈ domain s) (i : Fin 2) :
    |B.dx C.tau 𝔭 (φ i)| ≤ (C.plane v hs).length (C.sectionGradient v C.tau) z :=
  C.entry_one v hs hz (fun p => one (B.dx C.tau p)) i

theorem torsion_entry (hz : z ∈ domain s) (i j : Fin 2) :
    |C.nablaP (fun y => one (C.zeta y)) 𝔭 (0,φ i) ![φ j]| ≤
      (C.plane v hs).length ((C.plane v hs).gradient (C.torsion v)) z :=
  C.gradient_one v hs hz C.zeta_smooth i j

/-- All zero order entries in terms of the total size. -/
theorem total_entries (hz : z ∈ domain s) (i j : Fin 2) :
    |C.nullForm 𝔭 (φ i) (φ j)| ≤ C.totalSize v hs z ∧ |C.zeta 𝔭 (φ i)| ≤ C.totalSize v hs z ∧
    |C.tau 𝔭| ≤ 2 * C.totalSize v hs z ∧
    |C.shearHat 𝔭 (φ i) (φ j)| ≤ 2 * C.totalSize v hs z := by
  have h := C.ray_entries v hs hz i j
  have ht := (C.trace_entries v hs hz i j).2.2
  have hl := C.raySize_le v hs z
  have hc := C.shear_le v hs z
  exact ⟨h.1.trans hl,h.2.1.trans hl,by linarith only [ht.1,hl,hc],by linarith only [ht.2,hl,hc]⟩

/-- The incoming shear row on the face. -/
theorem incoming_le : ∀ z ∈ domain s, (C.plane v hs).length (C.incomingField v) z ≤
    16 * (C.plane v hs).length ((C.plane v hs).gradient (C.torsion v)) z +
      56 * C.totalSize v hs z ^ 2 := by
  have hF := (C.plane v hs).gradient_smooth (C.torsion_smooth v hs)
  refine le_strip hs.1 ((C.plane v hs).length_continuous (C.incomingField_smooth v hs))
    ((((C.plane v hs).length_continuous hF).const_mul 16).add
      ((C.square_continuous v hs).const_mul 56)) fun z hz => ?_
  obtain ⟨q,hq,hf⟩ := C.interior_frame v hs hz
  have hz' := closed hz
  refine (C.bound_two v hs hz' (M := 4 * (C.plane v hs).length
    ((C.plane v hs).gradient (C.torsion v)) z + 14 * C.totalSize v hs z ^ 2) fun i j => ?_).trans
      (by linarith only)
  have h := C.row_incoming q hf i j
  rw [hq] at h
  have hT (i j) := C.total_entries v hs hz' i j
  have hE (i j) := C.field_entries v hs hz' i j
  have hZ (i j) := abs_le.mp (C.torsion_entry v hs hz' i j)
  have hδ : |(if i = j then 1 else 0 : ℝ)| ≤ 1 := by split_ifs <;> norm_num
  have p₁ := product_bounds (hE i j).2.2.1 (hT i j).2.2.2
  have p₂ (l) := product_bounds (hE l l).2.2.2 (hT i j).2.2.2
  have p₃ := product_bounds (hT i j).2.2.1 (hE i j).2.2.2
  have p₄ (l) := product_bounds (abs_le.mpr (product_bounds (hT i j).2.2.1 (hE l l).2.2.2)) hδ
  have p₅ := product_bounds (hT i j).2.1 (hT j i).2.1
  have p₆ (l) := product_bounds (abs_le.mpr (product_bounds (hT l l).2.1 (hT l l).2.1)) hδ
  have p₇ (l) := product_bounds (C.torsion_entry v hs hz' l l) hδ
  refine (congrArg abs h).trans_le ?_
  simp only [Fin.sum_univ_two]
  refine abs_le.mpr ⟨?_,?_⟩ <;> linarith only [p₁,p₂ 0,p₂ 1,p₃,p₄ 0,p₄ 1,p₅,p₆ 0,p₆ 1,p₇ 0,p₇ 1,
    hZ i j,hZ j i]

/-- The Codazzi row on the face. -/
theorem codazzi_le : ∀ z ∈ domain s,
    (C.plane v hs).length ((C.plane v hs).div (C.shearFree v)) z ≤
      (C.plane v hs).length (C.sectionGradient v C.tau) z + 2 * C.curvatureSize v hs z +
        8 * C.totalSize v hs z ^ 2 := by
  refine le_strip hs.1 ((C.plane v hs).length_continuous
    ((C.plane v hs).div_smooth (C.shearFree_smooth v hs)))
      ((((C.plane v hs).length_continuous (C.sectionGradient_smooth v hs C.tau_smooth)).add
        ((C.curvatureSize_continuous v hs).const_mul 2)).add
          ((C.square_continuous v hs).const_mul 8)) fun z hz => ?_
  obtain ⟨q,hq,hf⟩ := C.interior_frame v hs hz
  have hz' := closed hz
  refine (C.div_two v hs hz' C.shearHat_smooth (M := (C.plane v hs).length
    (C.sectionGradient v C.tau) z / 2 + C.curvatureSize v hs z + 4 * C.totalSize v hs z ^ 2)
      fun i => ?_).trans (by linarith only)
  have h := C.row_codazzi q hf i
  rw [hq] at h
  have hT (i j) := C.total_entries v hs hz' i j
  have hE (i j) := C.field_entries v hs hz' i j
  have hθ := abs_le.mp (C.slope_entry v hs hz' i)
  have hG := abs_le.mp (C.curvature_entries v hs hz' i i).2.1
  have p₁ := product_bounds (hT i i).2.2.1 (hE i i).1
  have p₂ (l) := product_bounds (hT i l).1 (hE l l).1
  rw [h,Fin.sum_univ_two]
  refine abs_le.mpr ⟨?_,?_⟩ <;> linarith only [p₁,p₂ 0,p₂ 1,hθ,hG]

/-- The torsion divergence row on the face. -/
theorem divergence_le : ∀ z ∈ domain s,
    (C.plane v hs).length ((C.plane v hs).div (C.torsion v)) z ≤
      (C.plane v hs).length (C.onFace v C.mass) z + C.curvatureSize v hs z +
        6 * C.totalSize v hs z ^ 2 := by
  refine le_strip hs.1 ((C.plane v hs).length_continuous
    ((C.plane v hs).div_smooth (C.torsion_smooth v hs)))
      ((((C.plane v hs).length_continuous (C.onFace_smooth v hs C.mass_smooth)).add
        (C.curvatureSize_continuous v hs)).add
          ((C.square_continuous v hs).const_mul 6)) fun z hz => ?_
  obtain ⟨q,hq,hf⟩ := C.interior_frame v hs hz
  have hz' := closed hz
  refine (C.div_one v hs hz' C.zeta_smooth).trans ?_
  have h := C.row_divergence q hf
  rw [hq] at h
  have hT (i j) := C.total_entries v hs hz' i j
  have hE (i j) := C.field_entries v hs hz' i j
  have hG := abs_le.mp (C.curvature_entries v hs hz' 0 0).2.2.1
  have p₁ (i j) := product_bounds (hT i j).1 (hE i j).2.2.2
  have p₂ (l) := product_bounds (hT l l).2.1 (hT l l).2.1
  have hm := abs_le.mp (C.length_value v hs hz' C.mass).ge
  have hn := C.length_nonneg v hs (C.onFace v C.mass) z
  rw [h]
  simp only [Fin.sum_univ_two]
  refine abs_le.mpr ⟨?_,?_⟩ <;> linarith only [p₁ 0 0,p₁ 0 1,p₁ 1 0,p₁ 1 1,p₂ 0,p₂ 1,hG,hm,hn]

/-- The torsion curl row on the face. -/
theorem curl_le : ∀ z ∈ domain s,
    (C.plane v hs).length ((C.plane v hs).ext (C.torsion v)) z ≤
      4 * C.curvatureSize v hs z + 16 * C.totalSize v hs z ^ 2 := by
  refine le_strip hs.1 ((C.plane v hs).length_continuous
    ((C.plane v hs).ext_smooth (C.torsion_smooth v hs)))
      (((C.curvatureSize_continuous v hs).const_mul 4).add
        ((C.square_continuous v hs).const_mul 16)) fun z hz => ?_
  obtain ⟨q,hq,hf⟩ := C.interior_frame v hs hz
  have hz' := closed hz
  refine (C.ext_one v hs hz' C.zeta_smooth).trans ?_
  have h := C.row_curl q hf 0 1
  rw [hq] at h
  have hT (i j) := C.total_entries v hs hz' i j
  have hE (i j) := C.field_entries v hs hz' i j
  have hG := abs_le.mp (C.curvature_entries v hs hz' 0 0).2.2.2
  have p (i j l) := product_bounds (hE i l).2.2.2 (hT l j).1
  simp only [Fin.sum_univ_two] at h
  refine (mul_le_mul_of_nonneg_left ((abs_le (b := C.curvatureSize v hs z +
    4 * C.totalSize v hs z ^ 2)).mpr ⟨?_,?_⟩) (by norm_num : (0:ℝ) ≤ 4)).trans
      (by linarith only) <;> linarith only [h,p 0 1 0,p 0 1 1,p 1 0 0,p 1 0 1,hG]

/-- The Gauss row on the face. -/
theorem gauss_le : ∀ z ∈ domain s, |(C.plane v hs).gauss z| ≤
    C.curvatureSize v hs z + 18 * C.totalSize v hs z ^ 2 := by
  refine le_strip hs.1 (C.plane v hs).gauss_smooth.continuousOn.abs
    ((C.curvatureSize_continuous v hs).add ((C.square_continuous v hs).const_mul 18)) fun z hz => ?_
  obtain ⟨q,hq,hf⟩ := C.interior_frame v hs hz
  have hz' := closed hz
  have h := C.row_gauss v hs hq hz'.1 hf
  rw [hq] at h
  have hT (i j) := C.total_entries v hs hz' i j
  have hE (i j) := C.field_entries v hs hz' i j
  have hG := abs_le.mp (C.curvature_entries v hs hz' 0 0).2.2.1
  have p₁ (l) := product_bounds (hT l l).2.2.1 (hE l l).2.2.2
  have p₂ (i j) := product_bounds (hT i j).2.2.2 (hE i j).2.2.2
  have p₃ (i l) := product_bounds (hT i i).2.2.2 (hE l l).2.2.2
  rw [h]
  simp only [Fin.sum_univ_two,Fin.isValue,↓reduceIte,zero_ne_one,one_ne_zero]
  refine abs_le.mpr ⟨?_,?_⟩ <;> linarith only [hG,p₁ 0,p₁ 1,p₂ 0 0,p₂ 0 1,p₂ 1 0,p₂ 1 1,p₃ 0 0,
    p₃ 0 1,p₃ 1 0,p₃ 1 1]

end Curvature.Optical.FixedFace.Charts
