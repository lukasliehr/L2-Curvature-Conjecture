import Curvature.Optical.FixedFace.NullLapse
import Curvature.Optical.FixedFace.Ordinary.Transport

/-!
# The mass row, the trace part of the gradient and the rows of the null lapse

For `st:first-optical:fixed-ordinary:energy`. The mass row keeps one factor of small ray norm in
every term. The section gradient of χ is controlled by its trace free part and `d_Pτ`. The rows
for b and `B b-bν` only use the bounds of b given by the comparison of the charts.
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

private theorem closed (hz : z.1 ∈ Ioo 0 s) : z ∈ domain s :=
  ⟨Ioo_subset_Icc_self hz,mem_univ _⟩

theorem slope_length {g : ChartPoint → ℝ} (hg : ContDiffOn ℝ ∞ g (Lapse.slab S))
    (hz : z ∈ domain s) : (C.plane v hs).length ((C.plane v hs).gradient (C.onFace v g)) z =
      (C.plane v hs).length (C.sectionGradient v g) z :=
  congrArg (Tensor.metricNorm ((C.plane v hs).flat z)) (C.gradient_onFace v hs hg hz)

theorem DL_length {g : ChartPoint → ℝ} (hg : ContDiffOn ℝ ∞ g (Lapse.slab S))
    (hz : z ∈ domain s) : (C.plane v hs).length ((C.plane v hs).DL (C.onFace v g)) z =
      |fderivWithin ℝ g (Lapse.slab S) 𝔭 (L B C.U 𝔭)| := by
  rw [PlaneEnergy.length,C.DL_onFace v hs hg hz,← PlaneEnergy.length,C.length_value v hs hz]

/-- The mass row on the face. -/
theorem mass_le : ∀ z ∈ domain s,
    (C.plane v hs).length ((C.plane v hs).DL (C.onFace v C.mass)) z ≤
      2 * (C.raySize v hs z * (C.plane v hs).length (C.onFace v C.mass) z) +
      72 * (C.raySize v hs z * ((C.plane v hs).length (C.sectionGradient v C.tau) z +
        (C.plane v hs).length (C.incomingField v) z + C.curvatureSize v hs z +
          C.totalSize v hs z ^ 2)) := by
  have hμ := C.onFace_smooth v hs C.mass_smooth
  have hq := C.raySize_continuous v hs
  refine le_strip hs.1 ((C.plane v hs).length_continuous ((C.plane v hs).DL_smooth hμ))
    (((hq.mul ((C.plane v hs).length_continuous hμ)).const_mul 2).add
      ((hq.mul ((((C.plane v hs).length_continuous
        (C.sectionGradient_smooth v hs C.tau_smooth)).add
          ((C.plane v hs).length_continuous (C.incomingField_smooth v hs))).add
            (C.curvatureSize_continuous v hs) |>.add (C.square_continuous v hs))).const_mul 72))
      fun z hz => ?_
  obtain ⟨q,hq,hf⟩ := C.interior_frame v hs hz
  have hz' := closed hz
  rw [C.DL_length v hs C.mass_smooth hz']
  have h := C.row_mass q hf
  rw [hq] at h
  have hc := C.shear_le v hs z
  have hm : |C.mass (C.faceIn v z)| ≤ (C.plane v hs).length (C.onFace v C.mass) z :=
    (C.length_value v hs hz' C.mass).ge
  have hG := (C.curvature_entries v hs hz' 0 0).2.2.1
  have hQ (i j) := C.ray_entries v hs hz' i j
  have hT (i j) := C.total_entries v hs hz' i j
  have hE (i j) := C.field_entries v hs hz' i j
  have hτ : |C.tau (C.faceIn v z)| ≤ 2 * C.raySize v hs z :=
    (C.trace_entries v hs hz' 0 0).2.2.1.trans (by linarith only [hc])
  have hh (i j) : |C.shearHat (C.faceIn v z) (screenFrame C v hs z i) (screenFrame C v hs z j)| ≤
      2 * C.raySize v hs z :=
    (C.trace_entries v hs hz' i j).2.2.2.trans (by linarith only [hc])
  have hN (i j) : |C.nablaP (fun y => two (C.shearHat y)) (C.faceIn v z)
      (Lbar B C.U (C.faceIn v z)) ![screenFrame C v hs z i,screenFrame C v hs z j]| ≤
        (C.plane v hs).length (C.incomingField v) z := C.entry_two v hs hz' C.incomingShear i j
  have p₀ := product_bounds hτ hm
  have p₁ (i) := product_bounds (hQ i i).2.2.1 (C.slope_entry v hs hz' i)
  have p₂ (i) := product_bounds (hQ i i).2.1 (C.slope_entry v hs hz' i)
  have p₃ (i j) := product_bounds (hh i j) (hN i j)
  have p₄ (i j) := product_bounds (hE i j).2.2.1
    (abs_le.mpr (product_bounds (hh i j) (hT i j).2.2.2))
  have p₅ := product_bounds hτ hG
  have p₆ (i) := product_bounds hτ (abs_le.mpr (product_bounds (hE i i).1 (hE i i).1))
  have p₇ (i) := product_bounds hτ (abs_le.mpr (product_bounds (hE i i).1 (hT i i).2.1))
  have p₈ (i) := product_bounds hτ (abs_le.mpr (product_bounds (hE i i).1 (hE i i).2.1))
  have p₉ (i) := product_bounds hτ (abs_le.mpr (product_bounds (hT i i).2.1 (hE i i).2.1))
  have hr := C.raySize_nonneg v hs z
  have n₁ := mul_nonneg hr (C.length_nonneg v hs (C.sectionGradient v C.tau) z)
  have n₂ := mul_nonneg hr (C.length_nonneg v hs (C.incomingField v) z)
  have n₃ := mul_nonneg hr (C.curvatureSize_nonneg v hs z)
  rw [eq_sub_of_add_eq h]
  simp only [Fin.sum_univ_two]
  refine abs_le.mpr ⟨?_,?_⟩ <;> linarith only [p₀,p₁ 0,p₁ 1,p₂ 0,p₂ 1,p₃ 0 0,p₃ 0 1,p₃ 1 0,p₃ 1 1,
    p₄ 0 0,p₄ 0 1,p₄ 1 0,p₄ 1 1,p₅,p₆ 0,p₆ 1,p₇ 0,p₇ 1,p₈ 0,p₈ 1,p₉ 0,p₉ 1,n₁,n₂,n₃]

/-- `d_Pτ` is a trace of the section gradient of χ. -/
theorem slope_trace_le : ∀ z ∈ domain s,
    (C.plane v hs).length (C.sectionGradient v C.tau) z ≤
      4 * (C.plane v hs).length ((C.plane v hs).gradient (C.shear v)) z := by
  refine le_strip hs.1 ((C.plane v hs).length_continuous
    (C.sectionGradient_smooth v hs C.tau_smooth)) (((C.plane v hs).length_continuous
      ((C.plane v hs).gradient_smooth (C.shear_smooth v hs))).const_mul 4) fun z hz => ?_
  obtain ⟨q,hq,hf⟩ := C.interior_frame v hs hz
  have hz' := closed hz
  rw [C.shear_eq]
  refine (C.bound_one v hs hz' (M := 2 * (C.plane v hs).length ((C.plane v hs).gradient
    (C.faceField v fun p => two (C.nullForm p))) z) fun i => ?_).trans (by linarith only)
  have h := C.row_trace_gradient q hf i
  rw [hq] at h
  have hY (l) := abs_le.mp (C.gradient_two v hs hz' C.nullForm_smooth i l l)
  refine (congrArg abs h).trans_le ?_
  rw [Fin.sum_univ_two]
  refine abs_le.mpr ⟨?_,?_⟩ <;> linarith only [hY 0,hY 1]

/-- The section gradient of χ in terms of its trace free part and `d_Pτ`. -/
theorem gradient_shear_le : ∀ z ∈ domain s,
    (C.plane v hs).length ((C.plane v hs).gradient (C.shear v)) z ≤
      8 * (C.plane v hs).length ((C.plane v hs).gradient (C.shearFree v)) z +
        4 * (C.plane v hs).length (C.sectionGradient v C.tau) z := by
  refine le_strip hs.1 ((C.plane v hs).length_continuous
    ((C.plane v hs).gradient_smooth (C.shear_smooth v hs)))
      ((((C.plane v hs).length_continuous ((C.plane v hs).gradient_smooth
        (C.shearFree_smooth v hs))).const_mul 8).add (((C.plane v hs).length_continuous
          (C.sectionGradient_smooth v hs C.tau_smooth)).const_mul 4)) fun z hz => ?_
  obtain ⟨q,hq,hf⟩ := C.interior_frame v hs hz
  have hz' := closed hz
  rw [C.shear_eq]
  refine (C.gradient_bound v hs hz' C.nullForm_smooth (M := (C.plane v hs).length
    ((C.plane v hs).gradient (C.shearFree v)) z +
      (C.plane v hs).length (C.sectionGradient v C.tau) z / 2) fun i j l => ?_).trans
        (by linarith only)
  have h := C.row_gradient q hf i j l
  rw [hq] at h
  have hY : |C.nablaP (fun y => two (C.shearHat y)) (C.faceIn v z) (0,screenFrame C v hs z i)
      ![screenFrame C v hs z j,screenFrame C v hs z l]| ≤ (C.plane v hs).length
        ((C.plane v hs).gradient (C.shearFree v)) z :=
    C.gradient_two v hs hz' C.shearHat_smooth i j l
  have hT := C.slope_entry v hs hz' i
  have hn := C.length_nonneg v hs (C.sectionGradient v C.tau) z
  have hY' := abs_le.mp hY
  have hT' := abs_le.mp hT
  refine (congrArg abs h).trans_le ?_
  split_ifs <;> refine abs_le.mpr ⟨?_,?_⟩ <;> linarith only [hY',hT',hn]

/-! ## The rows of the null lapse -/

theorem symbol_smooth : ContDiffOn ℝ ∞
    (fun p => C.incomingLapse p - b B C.U p * C.deltaPlus p) (Lapse.slab S) :=
  C.incomingLapse_smooth.sub (C.b_contDiff.mul C.deltaPlus_smooth)

include hs in
theorem b_abs (hz : z ∈ domain s) : |b B C.U 𝔭| ≤ √K := by
  have h := C.b_bounds (C.faceIn_maps v hs hz)
  exact abs_le.mpr ⟨by linarith only [Real.sqrt_nonneg K,(inv_nonneg.mpr (Real.sqrt_nonneg K)),h.1],
    h.2⟩

/-- The row `Lb = -bd` on the face. -/
theorem lapse_le : ∀ z ∈ domain s,
    (C.plane v hs).length ((C.plane v hs).DL (C.onFace v (b B C.U))) z ≤
      √K * (C.plane v hs).length (C.energyField v 2) z := by
  refine le_strip hs.1 ((C.plane v hs).length_continuous ((C.plane v hs).DL_smooth
    (C.onFace_smooth v hs C.b_contDiff))) (((C.plane v hs).length_continuous
      (C.energyField_smooth v hs 2)).const_mul _) fun z hz => ?_
  obtain ⟨q,hq,-⟩ := C.interior_frame v hs hz
  have hz' := closed hz
  have h := C.row_lapse q
  rw [hq] at h
  rw [C.DL_length v hs C.b_contDiff hz',h,abs_mul,abs_neg]
  exact mul_le_mul (C.b_abs v hs hz') (C.length_value v hs hz' C.deltaMinus).ge (abs_nonneg _)
    (Real.sqrt_nonneg K)

/-- The row `d_Pb = b(ζ-κ)` on the face. -/
theorem lapse_slope_le : ∀ z ∈ domain s,
    (C.plane v hs).length (C.sectionGradient v (b B C.U)) z ≤
      2 * √K * ((C.plane v hs).length (C.torsion v) z +
        (C.plane v hs).length (C.energyField v 0) z) := by
  refine le_strip hs.1 ((C.plane v hs).length_continuous
    (C.sectionGradient_smooth v hs C.b_contDiff)) ((((C.plane v hs).length_continuous
      (C.torsion_smooth v hs)).add ((C.plane v hs).length_continuous
        (C.energyField_smooth v hs 0))).const_mul _) fun z hz => ?_
  obtain ⟨q,hq,hf⟩ := C.interior_frame v hs hz
  have hz' := closed hz
  refine (C.bound_one v hs hz' (M := √K * ((C.plane v hs).length (C.torsion v) z +
    (C.plane v hs).length (C.energyField v 0) z)) fun i => ?_).trans (by linarith only)
  have h := C.row_lapse_gradient q hf i
  rw [hq] at h
  have h₁ : |C.zeta (C.faceIn v z) (screenFrame C v hs z i)| ≤
      (C.plane v hs).length (C.torsion v) z := C.entry_one v hs hz' (fun p => one (C.zeta p)) i
  have h₂ : |C.kappa (C.faceIn v z) (screenFrame C v hs z i)| ≤
      (C.plane v hs).length (C.energyField v 0) z :=
    C.entry_one v hs hz' (fun p => one (C.kappa p)) i
  refine (congrArg abs h).trans_le ?_
  rw [abs_mul]
  exact mul_le_mul (C.b_abs v hs hz') ((abs_sub _ _).trans (add_le_add h₁ h₂)) (abs_nonneg _)
    (Real.sqrt_nonneg K)

/-- The transport row of `B b-bν` on the face. -/
theorem symbol_le : ∀ z ∈ domain s, (C.plane v hs).length ((C.plane v hs).DL
    (C.onFace v fun p => C.incomingLapse p - b B C.U p * C.deltaPlus p)) z ≤
      2 * √K * (C.curvatureSize v hs z + 6 * C.totalSize v hs z ^ 2) := by
  refine le_strip hs.1 ((C.plane v hs).length_continuous ((C.plane v hs).DL_smooth
    (C.onFace_smooth v hs C.symbol_smooth))) (((C.curvatureSize_continuous v hs).add
      ((C.square_continuous v hs).const_mul 6)).const_mul _) fun z hz => ?_
  obtain ⟨q,hq,hf⟩ := C.interior_frame v hs hz
  have hz' := closed hz
  have h := C.row_symbol q hf
  rw [hq] at h
  have hG := abs_le.mp (C.curvature_entries v hs hz' 0 0).2.2.1
  have hT (i j) := C.total_entries v hs hz' i j
  have hκ (i) := (C.ray_entries v hs hz' i i).2.2.1.trans (C.raySize_le v hs z)
  have p₁ (i) := product_bounds (hT i i).2.1 (hT i i).2.1
  have p₂ (i) := product_bounds (hT i i).2.1 (hκ i)
  rw [C.DL_length v hs C.symbol_smooth hz',h,abs_mul]
  refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
  · rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (C.b_abs v hs hz') zero_le_two
  · rw [Fin.sum_univ_two]
    refine abs_le.mpr ⟨?_,?_⟩ <;> linarith only [hG,p₁ 0,p₁ 1,p₂ 0,p₂ 1]

end Curvature.Optical.FixedFace.Charts
