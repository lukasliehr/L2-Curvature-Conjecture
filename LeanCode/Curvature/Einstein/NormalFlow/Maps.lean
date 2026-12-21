import Curvature.Einstein.NormalFlow.Interval

/-!
# Forward and inverse maps on the eroded cylinder

Parts (2)–(4) of `st:einstein-c:flow`. The open target is the
preimage of the label domain under the reverse flow, restricted
to those points whose reverse flow exists down to time zero.
-/

open Filter Module Set Metric
open scoped ENNReal Matrix.Norms.L2Operator ContDiff Topology Real
noncomputable section

namespace Curvature.Einstein.NormalFlow
open Sobolev (axis)
open CanonicalSlab (metric_pair)

open Optical

/-- Spatial component starting at time zero. -/
def Y (T : ℝ) (U : Set SpatialVector) (g : X → Sym 4) (p : Base) :=
  flow (box T U) (W g) (p.1,0,p.2)

/-- The map from labels to the ambient Cartesian chart. -/
def Z (T : ℝ) (U : Set SpatialVector) (g : X → Sym 4) (p : Base) :=
  point p.1 (Y T U g p)

def inverse (T : ℝ) (U : Set SpatialVector) (g : X → Sym 4) (z : X) : Base :=
  (z 0,flow (box T U) (W g) (0,z 0,spacePart z))

def reverseSet (T : ℝ) (U : Set SpatialVector) (g : X → Sym 4) : Set X :=
  (fun z => (0,spacetime.symm z)) ⁻¹' flowDomain (box T U) (W g)

def target (L T δ : ℝ) (U : Set SpatialVector) (g : X → Sym 4) :=
  reverseSet T U g ∩ (inverse T U g) ⁻¹' source L T δ U

@[simp] theorem Z_time (T : ℝ) (U : Set SpatialVector) (g : X → Sym 4) (p : Base) :
    Z T U g p 0 = p.1 := rfl

@[simp] theorem Z_space (T : ℝ) (U : Set SpatialVector) (g : X → Sym 4) (p : Base) :
    spacePart (Z T U g p) = Y T U g p := spacePart_point _ _

namespace Setting

variable {L T δ s t : ℝ} {U : Set SpatialVector} {g : X → Sym 4}
    {x : SpatialVector} {p : Base} {z : X} (P : Setting L T U g)

include P

theorem initial (hx : x ∈ U) : Y T U g (0,x) = x :=
  (flow_initial P.open_box P.regular_W le_top
    (show (0,x) ∈ box T U from ⟨P.zero,hx⟩)).2

theorem Y_derivative (hp : p ∈ source L T δ U) :
    HasDerivAt (fun r => Y T U g (r,p.2)) (W g (p.1,Y T U g p)) p.1 := by
  have ht := P.forward hp
  have h := flow_solution P.open_box P.regular_W le_top (initial_mem ht)
  exact (h.hasDerivWithinAt _ ht).hasDerivAt
    ((isOpen_flowTime P.open_box P.regular_W le_top _ _).mem_nhds ht)

theorem Y_displacement (hp : p ∈ source L T δ U) :
    ‖Y T U g p - p.2‖ ≤ L^2 * |p.1| := by
  simpa only [Y,sub_zero] using P.displacement (P.forward hp)

theorem Z_mem (hp : p ∈ source L T δ U) : Z T U g p ∈ slab T U := by
  have ht := P.forward hp
  exact point_mem.mpr ((flow_solution P.open_box P.regular_W le_top
    (initial_mem ht)).graph _ ht)

theorem curve_unique (hδ : 0 < δ) {y : ℝ → SpatialVector}
    (hy : MapsTo y (Ioo (-(radius L T δ)) (radius L T δ)) U)
    (h₀ : y 0 = x)
    (hd : ∀ t ∈ Ioo (-(radius L T δ)) (radius L T δ),
      HasDerivAt y (W g (t,y t)) t) :
    EqOn (fun t => Y T U g (t,x)) y (Ioo (-(radius L T δ)) (radius L T δ)) := by
  have h0 : (0:ℝ) ∈ Ioo (-(radius L T δ)) (radius L T δ) :=
    ⟨neg_neg_of_pos (P.radius_pos hδ),P.radius_pos hδ⟩
  have h : Solution (box T U) (W g) (Ioo (-(radius L T δ)) (radius L T δ)) y :=
    ⟨⟨0,h0⟩,ordConnected_Ioo,fun _ ht => (hd _ ht).continuousAt.continuousWithinAt,
      fun _ ht => ⟨(P.time_bounds ht).1,hy ht⟩,fun _ _ ht => (hd _ ht).hasDerivWithinAt⟩
  exact fun _ ht => h.flow_eq P.open_box P.regular_W le_top h0 h₀ ht

theorem smooth_Y (δ : ℝ) : ContDiffOn ℝ ∞ (Y T U g) (source L T δ U) :=
  (smooth_flow P.open_box P.smooth_W).comp
    (contDiffOn_fst.prodMk (contDiffOn_const.prodMk contDiffOn_snd))
    (fun _ hp => P.forward hp)

theorem smooth_Z (δ : ℝ) : ContDiffOn ℝ ∞ (Z T U g) (source L T δ U) :=
  spacetime.contDiff.comp_contDiffOn (contDiffOn_fst.prodMk (P.smooth_Y δ))

theorem reverse_open : IsOpen (reverseSet T U g) :=
  (isOpen_flowDomain P.open_box P.regular_W le_top).preimage
    (continuous_const.prodMk spacetime.symm.continuous)

theorem smooth_reverse : ContDiffOn ℝ ∞ (inverse T U g) (reverseSet T U g) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 4)).contDiff.contDiffOn.prodMk
    ((smooth_flow P.open_box P.smooth_W).comp
      (contDiffOn_const.prodMk spacetime.symm.contDiff.contDiffOn)
      (mapsTo_preimage _ _))

theorem target_open (δ : ℝ) : IsOpen (target L T δ U g) :=
  P.smooth_reverse.continuousOn.isOpen_inter_preimage P.reverse_open (source_open _ _ _ _)

omit P in
theorem target_sub (δ : ℝ) : target L T δ U g ⊆ slab T U :=
  fun z hz => initial_mem (show (0:ℝ) ∈ flowTime (box T U) (W g) (z 0) (spacePart z) from hz.1)

theorem smooth_inverse (δ : ℝ) :
    ContDiffOn ℝ ∞ (inverse T U g) (target L T δ U g) :=
  P.smooth_reverse.mono inter_subset_left

theorem reverse_Z (hp : p ∈ source L T δ U) : Z T U g p ∈ reverseSet T U g := by
  change (0:ℝ) ∈ flowTime (box T U) (W g) (Z T U g p 0) (spacePart (Z T U g p))
  rw [Z_time,Z_space,Y,(flow_reverse P.open_box P.regular_W le_top (P.forward hp)).1]
  exact (flow_initial P.open_box P.regular_W le_top (initial_mem (P.forward hp))).1

theorem left_inv (hp : p ∈ source L T δ U) : inverse T U g (Z T U g p) = p := by
  rw [inverse,Z_time,Z_space,Y,(flow_reverse P.open_box P.regular_W le_top (P.forward hp)).2]

theorem right_inv (hz : z ∈ target L T δ U g) : Z T U g (inverse T U g z) = z := by
  have ht : (0:ℝ) ∈ flowTime (box T U) (W g) (z 0) (spacePart z) := hz.1
  change point (z 0) (flow (box T U) (W g)
    (z 0,0,flow (box T U) (W g) (0,z 0,spacePart z))) = z
  rw [(flow_reverse P.open_box P.regular_W le_top ht).2,point_spacePart]

def chart (P : Setting L T U g) (δ : ℝ) : OpenPartialHomeomorph Base X where
  source := source L T δ U
  target := target L T δ U g
  toFun := Z T U g
  invFun := inverse T U g
  map_source' _ hp := ⟨P.reverse_Z hp,by rw [mem_preimage,P.left_inv hp]; exact hp⟩
  map_target' _ hz := hz.2
  left_inv' _ hp := P.left_inv hp
  right_inv' _ hz := P.right_inv hz
  open_source := source_open _ _ _ _
  open_target := P.target_open δ
  continuousOn_toFun := (P.smooth_Z δ).continuousOn
  continuousOn_invFun := (P.smooth_inverse δ).continuousOn

theorem inj (δ : ℝ) : InjOn (Z T U g) (source L T δ U) := (P.chart δ).injOn

theorem image_eq (δ : ℝ) :
    Z T U g '' source L T δ U = target L T δ U g := (P.chart δ).image_source_eq_target

theorem covers (δ : ℝ) :
    slab (radius L T δ) (eroded U (2*δ)) ⊆ Z T U g '' source L T δ U := by
  rw [P.image_eq]
  intro z hz
  change z 0 ∈ Ioo (-(radius L T δ)) (radius L T δ) ∧ spacePart z ∈ eroded U (2*δ) at hz
  have hb := P.backward hz.1 hz.2
  have hd := P.displacement hb
  rw [zero_sub,abs_neg] at hd
  exact ⟨hb,hz.1,eroded_shift (hd.trans (P.time_bounds hz.1).2.le) hz.2⟩

end Setting
end Curvature.Einstein.NormalFlow
