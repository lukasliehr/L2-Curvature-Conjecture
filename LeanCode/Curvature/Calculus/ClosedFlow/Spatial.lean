import Curvature.Optical.Flow
import Curvature.Calculus.ParameterIntegral
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Spatial jets up to the two time faces

For `st:fm094-1:closed-flow`, a within-derivative on the slab
calculates the ordinary derivative along every spatial slice. Only
the spatial sections need to be open. Clamping time then gives an
open-domain field with continuous spatial derivatives at all orders.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Calculus.ClosedFlow
open Parabolic Optical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} {D : Set (ℝ × E)} {O : Set E} {f : ℝ × E → F}

def strip (a b : ℝ) (D : Set (ℝ × E)) : Set (ℝ × E) :=
  (Icc a b ×ˢ univ) ∩ D

theorem strip_unique (hab : a < b) (ho : IsOpen D) :
    UniqueDiffOn ℝ (strip a b D) :=
  ((uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ).inter ho

omit [NormedSpace ℝ E] in
theorem strip_slice (ho : IsOpen D) {p : ℝ × E} (hp : p ∈ strip a b D) :
    ∀ᶠ x in 𝓝 p.2, (p.1,x) ∈ strip a b D := by
  have hc : Continuous (fun x : E => (p.1,x)) := continuous_const.prodMk continuous_id
  filter_upwards [hc.continuousAt.preimage_mem_nhds (ho.mem_nhds hp.2)] with x hx
  exact ⟨⟨hp.1.1,trivial⟩,hx⟩

private theorem slice_derivative {j : ℕ} (ho : IsOpen D)
    (hf : ContDiffOn ℝ (j+1 : ℕ) f (strip a b D)) {p : ℝ × E} (hp : p ∈ strip a b D) :
    HasFDerivAt (fun x => f (p.1,x))
      ((fderivWithin ℝ f (strip a b D) p).comp (ContinuousLinearMap.inr ℝ ℝ E)) p.2 :=
  ((hf.differentiableOn (by simp)) _ hp).hasFDerivWithinAt.comp_hasFDerivAt p.2
    (hasFDerivAt_prodMk_right p.1 p.2) (strip_slice ho hp)

theorem spatial_jet_joint (hab : a < b) (ho : IsOpen D) (j m : ℕ)
    (hf : ContDiffOn ℝ (j+m : ℕ) f (strip a b D)) :
    ContDiffOn ℝ m (spatialJet j f) (strip a b D) := by
  induction j generalizing m with
  | zero =>
    rw [zero_add] at hf
    exact ((continuousMultilinearCurryFin0 ℝ E F).symm.contDiff.comp_contDiffOn hf).congr
      fun p _ => spatialJet_zero f p
  | succ j ih =>
    rw [show j+1+m = j+(m+1) by omega] at hf
    have hh := ih (m+1) hf
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => E) F
    have hc := (hh.fderivWithin (strip_unique hab ho) (m := (m:ℕ∞ω)) (by simp)).clm_comp
      (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ E))
    refine (L.symm.contDiff.comp_contDiffOn hc).congr fun p hp => ?_
    have he := (slice_derivative ho hh hp).fderiv
    change fderiv ℝ (iteratedFDeriv ℝ j fun x => f (p.1,x)) p.2 = _ at he
    rw [fderiv_iteratedFDeriv] at he
    exact L.eq_symm_apply.mpr he

theorem strip_spatial (hab : a < b) (ho : IsOpen D)
    (hf : ContDiffOn ℝ ∞ f (strip a b D)) :
    SpatialRegular ⊤ (strip a b D) f := by
  have h (j m : ℕ) := spatial_jet_joint hab ho j m
    (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _))
  exact ⟨hf.continuousOn,fun j _ => (h j 0).continuousOn,
    fun j _ _ hp => (slice_derivative (j := 0) ho (h j 1) hp).differentiableAt⟩

theorem slab_spatial (hab : a < b) (ho : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f (Icc a b ×ˢ O)) :
    SpatialRegular ⊤ (Icc a b ×ˢ O) f := by
  have he : Icc a b ×ˢ O = strip a b (univ ×ˢ O) := by ext; simp [strip]
  rw [he] at hf ⊢
  exact strip_spatial hab (isOpen_univ.prod ho) hf

def clamp (a b : ℝ) (V : ℝ × E → F) (z : ℝ × E) := V (max a (min b z.1),z.2)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem clamp_eq {p : ℝ × E} (hp : p.1 ∈ Icc a b) :
    clamp a b f p = f p := by
  rw [clamp,min_eq_right hp.2,max_eq_right hp.1]

theorem clamp_spatial (hab : a < b) (ho : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f (Icc a b ×ˢ O)) :
    SpatialRegular ⊤ (univ ×ˢ O) (clamp a b f) := by
  have hh := slab_spatial hab ho hf
  let c := fun z : ℝ × E => (max a (min b z.1),z.2)
  have hc : Continuous c := by unfold c; fun_prop
  have hm : MapsTo c (univ ×ˢ O) (Icc a b ×ˢ O) :=
    fun p hp => ⟨⟨le_max_left _ _,max_le hab.le (min_le_left _ _)⟩,hp.2⟩
  exact ⟨hh.cont.comp hc.continuousOn hm,
    fun j hj => (hh.continuous_jet j hj).comp hc.continuousOn hm,
    fun j hj _ hp => hh.diff_jet j hj _ (hm hp)⟩

end Curvature.Calculus.ClosedFlow
