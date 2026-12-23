import Curvature.Optical.FixedFace.Traces.Face
import Curvature.Optical.ClosedData.Values
import Curvature.Geometry.FoliatedMetric.Orientation
import Curvature.Geometry.NormalFoliation.Evolution

/-!
# Chart expressions on an incoming face

For `st:fd109-3:face`. In a slice chart the lapse, the slice metric and the phase extend smoothly
at each cap point of the face. The unit normal is `Y = n⁻¹∂_tΦ - T`, the slice second form is
`-(2n)⁻¹∂_t h` and `b = -(TU)⁻¹`. These expressions use one-sided derivatives on the closed
cylinder, so they extend smoothly at the caps as well.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea.ExtendsAt

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} {x : E} {f g : E → F}

/-- Local extensions depend only on the germ within the set. -/
theorem congr_germ (h : ExtendsAt ∞ S x f) (he : g =ᶠ[𝓝[S] x] f) : ExtendsAt ∞ S x g := by
  obtain ⟨k,U,ho,hm,hk,hh⟩ := h
  obtain ⟨W,hW,hx,hw⟩ := mem_nhdsWithin.mp he
  exact ⟨k,U ∩ W,ho.inter hW,⟨hm,hx⟩,hk.mono inter_subset_left,
    fun y hy => (hh ⟨hy.1,hy.2.1⟩).trans (hw ⟨hy.2.2,hy.1⟩).symm⟩

end Curvature.Coarea.ExtendsAt

namespace Curvature.Optical.FixedFace.Traces.Face

open Sharp (X)
open RaySup (strip)
open Coarea (ExtendsAt)
open ClosedData (times includeInterior cylinder coords scalar)
open NormalFoliation (Data spaceL)
open Atlas (coefficients differential coefficients_apply)
open Chart (Form)
open scoped Curvature.NormalFoliation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {K S : ℝ}
    {a : Data (E := E) (times 0 S) M} (H : Face K S a) {z : ℝ × X}
    {χ : OpenPartialHomeomorph M E}

/-- The lapse along the face, including both caps. -/
def n (z : ℝ × X) : ℝ := a.n (z.1,H.x z)

theorem n_pos (hz : z ∈ strip S) : 0 < H.n z :=
  lt_of_lt_of_le (by norm_num) (H.lapse z hz).1

/-- The derivative of the spatial part of `Φ` in a chart. -/
def dx (χ : OpenPartialHomeomorph M E) (z : ℝ × X) : (ℝ × X) →L[ℝ] E :=
  fderivWithin ℝ (χ ∘ H.x) (strip S) z

/-- The coordinate vectors `Z_i` in a chart. -/
def Zc (χ : OpenPartialHomeomorph M E) (z : ℝ × X) : X →L[ℝ] E := (H.dx χ z).comp (spaceL X)

/-- The spatial vector `Y = n⁻¹∂_tΦ - T` in a chart. -/
def Yc (χ : OpenPartialHomeomorph M E) (z : ℝ × X) : E := (H.n z)⁻¹ • H.dx χ z (1,0)

/-- The slice metric at a point of the face, in a chart. -/
def hc (χ : OpenPartialHomeomorph M E) (z : ℝ × X) : Form E := a.spatialIn χ (H.c χ z)

/-- The slice second form `-(2n)⁻¹∂_t h` in a chart. -/
def kc (χ : OpenPartialHomeomorph M E) (z : ℝ × X) : Form E :=
  (-(2 * H.n z)⁻¹) • fderivWithin ℝ (a.spatialIn χ) (cylinder 0 S E) (H.c χ z) (1,0)

/-- The normal derivative `Y log n` in a chart. -/
def qc (χ : OpenPartialHomeomorph M E) (z : ℝ × X) : ℝ :=
  (H.n z)⁻¹ * fderivWithin ℝ (a.lapseIn χ) (cylinder 0 S E) (H.c χ z) (0,H.Yc χ z)

/-- The function `TU` on the coordinate cylinder. -/
def tu (χ : OpenPartialHomeomorph M E) (y : ℝ × E) : ℝ :=
  (a.lapseIn χ y)⁻¹ * fderivWithin ℝ (scalar χ H.U) (cylinder 0 S E) y (1,0)

/-- The function `TTU` on the coordinate cylinder. -/
def ttu (χ : OpenPartialHomeomorph M E) (y : ℝ × E) : ℝ :=
  (a.lapseIn χ y)⁻¹ * fderivWithin ℝ (H.tu χ) (cylinder 0 S E) y (1,0)

theorem lapse_c (hx : H.x z ∈ χ.source) : a.lapseIn χ (H.c χ z) = H.n z := by
  change a.n (z.1,χ.symm (χ (H.x z))) = _
  rw [χ.left_inv hx]
  rfl

theorem c_mem (hz : z ∈ strip S) : H.c χ z ∈ cylinder 0 S E := H.c_maps χ hz

/-- In the interior the phase is smooth in every slice chart. -/
theorem phase_inner (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) {y : ℝ × E}
    (hy : y ∈ Ioo 0 S ×ˢ χ.target) (hΩ : (y.1,χ.symm y.2) ∈ H.Ω) :
    ContDiffAt ℝ ∞ (scalar χ H.U) y := by
  let t : times 0 S := ⟨y.1,hy.1⟩
  let q : times 0 S × M := (t,χ.symm y.2)
  let β := NormalFoliation.box t χ
  have hq : q ∈ β.source := by
    rw [NormalFoliation.box_source]
    exact ⟨mem_univ _,χ.map_target hy.2⟩
  have hb : β q = y := by
    rw [NormalFoliation.box_apply]
    exact Prod.ext rfl (χ.right_inv hy.2)
  have hy' : y ∈ β.target := hb ▸ β.map_source hq
  have hs' : β.symm y = q := by rw [← hb,β.left_inv hq]
  have hU : ContMDiffAt 𝓘(ℝ,ℝ × E) 𝓘(ℝ,ℝ) ∞ H.optical.U (β.symm y) :=
    hs' ▸ H.optical.smooth.contMDiffAt (H.optical.isOpen.mem_nhds (show q ∈ _ from hΩ))
  have hc : ContDiffAt ℝ ∞ (H.optical.U ∘ β.symm) y := contMDiffAt_iff_contDiffAt.mp
    (hU.comp y (contMDiffAt_symm_of_mem_maximalAtlas (NormalFoliation.box_atlas t hχ) hy'))
  refine hc.congr_of_eventuallyEq ?_
  have hΩ' : ∀ᶠ w in 𝓝 y, β.symm w ∈ includeInterior ⁻¹' H.Ω :=
    (β.continuousAt_symm hy').eventually_mem
      (hs' ▸ H.optical.isOpen.mem_nhds (show q ∈ _ from hΩ))
  filter_upwards [hΩ',β.open_target.mem_nhds hy'] with w hw hw'
  have hr := β.right_inv hw'
  rw [NormalFoliation.box_apply] at hr
  have hm : (β.symm w).2 ∈ χ.source := by
    have := β.map_target hw'
    rw [NormalFoliation.box_source] at this
    exact this.2
  have h₁ : ((β.symm w).1 : ℝ) = w.1 := congrArg (fun r : ℝ × E => r.1) hr
  have h₂ : χ (β.symm w).2 = w.2 := congrArg (fun r : ℝ × E => r.2) hr
  have he : includeInterior (β.symm w) = (w.1,χ.symm w.2) :=
    Prod.ext h₁ ((χ.left_inv hm).symm.trans (congrArg χ.symm h₂))
  change H.U (w.1,χ.symm w.2) = H.optical.U (β.symm w)
  rw [H.agrees _ hw,he]

variable (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hz : z ∈ strip S) (hx : H.x z ∈ χ.source)
include hχ hz hx

/-! ### Smooth extensions at every point of the closed cylinder -/

theorem n_ext : ExtendsAt ∞ (strip S) z H.n :=
  (H.pull_ext hχ hz hx (H.lapse_at hχ hz hx)).congr_germ
    ((H.near hz hx).mono fun _ hw => (H.lapse_c hw).symm)

theorem inv_ext : ExtendsAt ∞ (strip S) z (fun w => (H.n w)⁻¹) :=
  (H.n_ext hχ hz hx).inv hz (H.n_pos hz).ne'

theorem dx_ext : ExtendsAt ∞ (strip S) z (H.dx χ) :=
  (H.chart χ hχ z hz hx).derivative (strip_unique H.time.1)

theorem Zc_ext : ExtendsAt ∞ (strip S) z (H.Zc χ) :=
  (H.dx_ext hχ hz hx).smooth_comp (u := fun D : (ℝ × X) →L[ℝ] E => D.comp (spaceL X)) hz
    (contDiff_id.clm_comp contDiff_const)

theorem Yc_ext : ExtendsAt ∞ (strip S) z (H.Yc χ) :=
  ((H.inv_ext hχ hz hx).pair (H.dx_ext hχ hz hx)).smooth_comp
    (u := fun p : ℝ × ((ℝ × X) →L[ℝ] E) => p.1 • p.2 (1,0)) hz
    (contDiff_fst.smul (contDiff_snd.clm_apply contDiff_const))

theorem hc_ext : ExtendsAt ∞ (strip S) z (H.hc χ) :=
  H.pull_ext hχ hz hx (H.spatial_at hχ hz hx)

theorem kc_ext : ExtendsAt ∞ (strip S) z (H.kc χ) := by
  have h₁ := H.n_ext hχ hz hx
  have h₂ := H.pull_ext hχ hz hx ((H.spatial_at hχ hz hx).derivative (ClosedData.unique H.time.1))
  have h₃ : ExtendsAt ∞ (strip S) z (fun w => (2 * H.n w)⁻¹) :=
    (h₁.smooth_comp (u := fun r : ℝ => 2 * r) hz (contDiff_const.mul contDiff_id)).inv hz
      (mul_ne_zero two_ne_zero (H.n_pos hz).ne')
  exact (h₃.pair h₂).smooth_comp
    (u := fun p : ℝ × ((ℝ × E) →L[ℝ] Form E) => (-p.1) • p.2 (1,0)) hz
    (contDiff_fst.neg.smul (contDiff_snd.clm_apply contDiff_const))

theorem qc_ext : ExtendsAt ∞ (strip S) z (H.qc χ) := by
  have h := H.pull_ext hχ hz hx ((H.lapse_at hχ hz hx).derivative (ClosedData.unique H.time.1))
  exact ((H.inv_ext hχ hz hx).pair (h.pair (H.Yc_ext hχ hz hx))).smooth_comp
    (u := fun p : ℝ × ((ℝ × E) →L[ℝ] ℝ) × E => p.1 * p.2.1 (0,p.2.2)) hz
    (contDiff_fst.mul (contDiff_snd.fst.clm_apply (contDiff_const.prodMk contDiff_snd.snd)))

/-- The phase has local extensions at every point of the face, not only at the caps. -/
theorem phase_at : ExtendsAt ∞ (cylinder 0 S E) (H.c χ z) (scalar χ H.U) := by
  by_cases h : z.1 = 0 ∨ z.1 = S
  · exact H.phase_ext χ hχ _ (H.maps hz) h hx
  · have hi := interior_box hz h
    have hs : ContinuousOn (fun y : ℝ × E => (y.1,χ.symm y.2)) (Ioo 0 S ×ˢ χ.target) :=
      continuousOn_fst.prodMk (χ.continuousOn_symm.comp continuousOn_snd fun _ hy => hy.2)
    refine ⟨scalar χ H.U,_,hs.isOpen_inter_preimage (isOpen_Ioo.prod χ.open_target) H.isOpen,
      ⟨⟨hi.1,χ.map_source hx⟩,?_⟩,fun y hy => (H.phase_inner hχ hy.1 hy.2).contDiffWithinAt,
      fun _ _ => rfl⟩
    change (z.1,χ.symm (χ (H.x z))) ∈ H.Ω
    rw [χ.left_inv hx]
    exact H.maps hz

theorem tu_at : ExtendsAt ∞ (cylinder 0 S E) (H.c χ z) (H.tu χ) := by
  have hn := (H.lapse_at hχ hz hx).inv (H.c_mem hz) ((H.lapse_c hx).trans_ne (H.n_pos hz).ne')
  exact (hn.pair ((H.phase_at hχ hz hx).derivative (ClosedData.unique H.time.1))).smooth_comp
    (u := fun p : ℝ × ((ℝ × E) →L[ℝ] ℝ) => p.1 * p.2 (1,0)) (H.c_mem hz)
    (contDiff_fst.mul (contDiff_snd.clm_apply contDiff_const))

theorem ttu_at : ExtendsAt ∞ (cylinder 0 S E) (H.c χ z) (H.ttu χ) := by
  have hn := (H.lapse_at hχ hz hx).inv (H.c_mem hz) ((H.lapse_c hx).trans_ne (H.n_pos hz).ne')
  exact (hn.pair ((H.tu_at hχ hz hx).derivative (ClosedData.unique H.time.1))).smooth_comp
    (u := fun p : ℝ × ((ℝ × E) →L[ℝ] ℝ) => p.1 * p.2 (1,0)) (H.c_mem hz)
    (contDiff_fst.mul (contDiff_snd.clm_apply contDiff_const))

end Curvature.Optical.FixedFace.Traces.Face
