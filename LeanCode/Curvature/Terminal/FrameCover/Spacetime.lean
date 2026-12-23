import Curvature.Strategy.Selected.LabelMap
import Curvature.Terminal.FrameCover.Joining

/-!
# Frames given in the labels

For `st:fd198-2:frame-cover`. The normal product of a smooth development over `[0,a]` is a smooth
diffeomorphism up to both caps, so a smooth field in the labels gives a smooth spacetime field. A
framed product with the lapse and the leaf metrics of the development is therefore the product of
an adapted frame of the spacetime, and its framed cover is one of the development.
-/

open Filter Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb Curvature.Optical.Slab
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal

open Bel (ChartPoint)
open Harmonic (X)
open NormalLapse.Product (G)
open Optical
open Optical.Lapse (Framed slab)
open Optical.Lapse.Labels (framed push push_apply push_chart push_bijective ident ident_mem
  frame_push metric_push push_T)
open Optical.NormalizedPhase.Interval
open Restart.GraphSlab (interval)
open Strategy.NormalGraph (SpaceData labelProduct developmentSlab label_product)
open Temporal (Leaf)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

universe u

section Field

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ} {F : ℝ × X → M} {s : ℝ}
    {h₀ : 0 < s} (P : NormalLapse.Product (V := X) I g (Time.Domain.closedInterval h₀) t F)

include P in
/-- The push of a smooth field in the labels is a smooth field on the spacetime. -/
theorem field_of_labels {Y : ChartPoint → ChartPoint} (hY : Optical.Slab.Smooth (Icc 0 s) Y)
    {Z : ∀ p : M, TangentSpace I p} (h : ∀ z ∈ slab s, Z (F z) = push I g t F z (Y z)) :
    SmoothField I Z := by
  intro p a hp
  obtain ⟨⟨r,x⟩,rfl⟩ := P.onto p
  have hz : ((r:ℝ),x) ∈ slab s := ⟨r.property,mem_univ _⟩
  obtain ⟨R,hR⟩ := P.chart ident ident_mem r r.property x (mem_univ x) a hp
  replace hR : ((r:ℝ),x) ∈ R.D := hR
  obtain ⟨U,Y',hU,hzU,hY',he⟩ := Slab.germ_iff.mp (hY _ hz)
  have hD : IsOpen (R.D ∩ U) := R.isOpen.inter hU
  have hi := R.invertible ((r:ℝ),x) ⟨⟨r.property,mem_univ x⟩,hR⟩
  let L := LinearEquiv.ofBijective (fderiv ℝ R.f ((r:ℝ),x)).toLinearMap hi.bijective
  obtain ⟨e,hf,hze,hs,-,hinv⟩ := smoothLocalInverse_of_linearEquiv hD ⟨hR,hzU⟩
    (R.smooth.mono inter_subset_left) (by simp) (L := L) rfl
  have hq : IsOpen {q : Time.Domain.closedInterval h₀ × X | ((q.1:ℝ),q.2) ∈ e.source} :=
    e.open_source.preimage ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  let O : Set M := (fun q : Time.Domain.closedInterval h₀ × X => F (q.1,q.2)) ''
    {q | ((q.1:ℝ),q.2) ∈ e.source}
  have hO : IsOpen O := (P.embedding.toHomeomorphOfSurjective P.onto).isOpenMap _ hq
  obtain ⟨W,hW,hWO⟩ := Lapse.Labels.chart_open (I := I) hO a
  have hv : R.f ((r:ℝ),x) = extChartAt I a (F (r,x)) := R.agrees r r.property x (mem_univ x) hR
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ R.f) R.D := R.smooth.fderiv_of_isOpen R.isOpen (by simp)
  refine ⟨fun y => fderiv ℝ R.f (e.symm y) (Y' (e.symm y)),e.target ∩ W,
    e.open_target.inter hW,⟨?_,(hWO _ hp).mpr ⟨(r,x),hze,rfl⟩⟩,?_,?_⟩
  · have h₁ := e.map_source hze
    rwa [hf,hv] at h₁
  · have hm := hinv.mono (inter_subset_left (t := W))
    exact (hd.comp hm fun y hy => (hs (e.map_target hy.1)).1).clm_apply
      (hY'.comp hm fun y hy => (hs (e.map_target hy.1)).2)
  · rintro _ ⟨hy,-,hyW⟩
    obtain ⟨p',hp',rfl⟩ : ∃ p' ∈ (extChartAt I a).source, extChartAt I a p' = _ :=
      ⟨_,(extChartAt I a).map_target hy,(extChartAt I a).right_inv hy⟩
    obtain ⟨⟨r',x'⟩,hq',rfl⟩ := (hWO _ hp').mp hyW
    have hq'' : ((r':ℝ),x') ∈ e.source := hq'
    have h₁ : extChartAt I a (F (r',x')) = e ((r':ℝ),x') := by
      rw [hf]
      exact (R.agrees r' r'.property x' (mem_univ x') (hs hq'').1).symm
    have hz' : ((r':ℝ),x') ∈ slab s := ⟨r'.property,mem_univ _⟩
    rw [vectorEntry_apply hp',h _ hz',push_chart P R hz' (hs hq'').1]
    change fderiv ℝ R.f (e.symm (extChartAt I a (F (r',x'))))
      (Y' (e.symm (extChartAt I a (F (r',x'))))) = _
    rw [h₁,e.left_inv hq'',he ⟨hz',(hs hq'').2⟩]

end Field

/-- A framed cover for a framed product with the same fields on the slab. -/
def FramedCover.congr {S : ℝ} {B B' : Framed S} (h : FramedCover B)
    (hn : EqOn B'.n B.n (slab S)) (hg : EqOn B'.g B.g (slab S))
    (he : EqOn B'.frame B.frame (slab S)) : FramedCover B' where
  coulomb := (FrameCover.coulomb_framed B').mpr fun z hz j l =>
    (FrameCover.coulomb_local (P := B.slabMetric) (Q := B'.slabMetric) isOpen_univ rfl
      (fun _ hy => hn hy.1) (fun _ hy => hg hy.1)
      (fun i _ hy => congrArg (fun b : Basis (Fin 4) ℝ ChartPoint => (b i.succ).2) (he hy.1))
      j l ⟨hz,mem_univ _⟩).trans ((FrameCover.coulomb_framed B).mp h.coulomb z hz j l)
  N := h.N
  left := h.left
  right := h.right
  interval j := FrameCover.shorten (h.interval j) (h.interval j).lt le_rfl (h.interval j).subset
    (fun _ hz => hn ⟨(h.interval j).subset hz.1,hz.2⟩)
    (fun _ hz => hg ⟨(h.interval j).subset hz.1,hz.2⟩)
    fun _ hz i => congrArg (fun b : Basis (Fin 4) ℝ ChartPoint => (b i.succ).2)
      (he ⟨(h.interval j).subset hz.1,hz.2⟩)
  cover := h.cover

section Development

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] [SecondCountableTopology M]
    {a : ℝ} {ha : 0 < a} {g : BilinearField (𝓡∂ 4) M} {t : M → ℝ}
    [∀ s : interval ha, ChartedSpace X (Leaf (interval ha).toDomain t s)]
    [∀ s : interval ha, IsManifold 𝓘(ℝ,X) ∞ (Leaf (interval ha).toDomain t s)]
    {g₀ k₀ : BilinearField 𝓘(ℝ,X) X} {H : SpaceData g₀ k₀} {ι : X → M} {F : ℝ × X → M}
    (d : Development H.datum (𝓡∂ 4) (interval ha) g t ι F) (hd : d.Smooth)

namespace FrameCover

include d in
theorem labels_slab (p : M) : (t p,d.product.label p) ∈ slab a :=
  ⟨d.space.slab.values p,mem_univ _⟩

include d in
theorem point_labels (p : M) : F (t p,d.product.label p) = p :=
  congrArg Subtype.val (d.product.map_label ⟨t p,d.space.slab.values p⟩ ⟨p,rfl⟩)

include d in
theorem labels_point {z : ChartPoint} (hz : z ∈ slab a) : (t (F z),d.product.label (F z)) = z :=
  Prod.ext (d.product.level z.1 hz.1 z.2) (d.product.label_map ⟨z.1,hz.1⟩ z.2)

/-- The frame of the spacetime with the given columns in the labels. -/
def pushFrame (b : ChartPoint → Basis (Fin 4) ℝ ChartPoint) (p : M) :
    Basis (Fin 4) ℝ (TangentSpace A₄ p) :=
  (b (t p,d.product.label p)).map (LinearEquiv.ofBijective
    (push A₄ g t F (t p,d.product.label p)) (push_bijective (label_product ha d hd)
      (labels_slab d p)))

theorem pushFrame_apply (b : ChartPoint → Basis (Fin 4) ℝ ChartPoint) {z : ChartPoint}
    (hz : z ∈ slab a) (i : Fin 4) :
    (pushFrame d hd b (F z) i : E₄) = push A₄ g t F z (b z i) := by
  have h : (pushFrame d hd b (F z) i : E₄) =
      push A₄ g t F (t (F z),d.product.label (F z)) (b (t (F z),d.product.label (F z)) i) :=
    Basis.map_apply _ _ _
  exact h.trans (congrArg (fun w : ChartPoint => (push A₄ g t F w (b w i) : E₄))
    (labels_point d hz))

end FrameCover

open FrameCover

variable {d hd} (had : d.Admissible) (B : Framed a)
    (hn : ∀ z ∈ Lapse.slab a, B.n z = lapse A₄ g t (F z))
    (hg : ∀ z ∈ Lapse.slab a, B.g z = G A₄ g F z.1 z.2)

include hd hn hg in
theorem FrameCover.metric_labels {z : ChartPoint} (hz : z ∈ slab a) (v w : ChartPoint) :
    g (F z) (push A₄ g t F z v) (push A₄ g t F z w) = B.metric z v w := by
  have h := metric_push (e := fun p => pushFrame d hd B.frame p) (label_product ha d hd) hz v w
  rw [← h,Lapse.Fields.metric,Lapse.Fields.metric,hn z hz,hg z hz]
  rfl

/-- A framed product in the labels of a smooth admissible development, with its lapse and leaf
metrics and with a framed cover, gives a framed development. -/
def FramedDevelopment.ofLabels (h : FramedCover B) : FramedDevelopment ha d where
  smooth := hd
  admissible := had
  frame := pushFrame d hd B.frame
  orthonormal p i j := by
    obtain ⟨z,hz,rfl⟩ : ∃ z ∈ Lapse.slab a, F z = p := ⟨_,labels_slab d p,point_labels d p⟩
    refine Eq.trans ?_ (B.ortho z hz i j)
    refine Eq.trans ?_ (metric_labels (hd := hd) B hn hg hz _ _)
    exact congrArg₂ (fun v w : E₄ => g (F z) v w) (pushFrame_apply d hd B.frame hz i)
      (pushFrame_apply d hd B.frame hz j)
  first p := by
    obtain ⟨z,hz,rfl⟩ : ∃ z ∈ Lapse.slab a, F z = p := ⟨_,labels_slab d p,point_labels d p⟩
    refine (pushFrame_apply d hd B.frame hz 0).trans ?_
    refine Eq.trans (congrArg (fun v => (push A₄ g t F z v : E₄)) ?_)
      (push_T (e := fun p => pushFrame d hd B.frame p) (label_product ha d hd) z)
    rw [B.adapted z hz,Lapse.Fields.T,Lapse.Fields.T,hn z hz]
    rfl
  smooth_frame i := field_of_labels (label_product ha d hd)
    (Lapse.chart_slab (B.smooth_e i)) fun _ hz => pushFrame_apply d hd B.frame hz i
  cover := by
    refine h.congr (fun z hz => (hn z hz).symm) (fun z hz => (hg z hz).symm) fun z hz => ?_
    refine Basis.eq_of_apply_eq fun i => (push_bijective (label_product ha d hd) hz).injective ?_
    exact (frame_push (label_product ha d hd) hz i).trans (pushFrame_apply d hd B.frame hz i)

/-- The product of the framed development has the given fields. -/
theorem FramedDevelopment.ofLabels_product (h : FramedCover B) {z : ChartPoint}
    (hz : z ∈ Lapse.slab a) :
    (ofLabels (hd := hd) had B hn hg h).product.n z = B.n z ∧
      (ofLabels (hd := hd) had B hn hg h).product.g z = B.g z ∧
      (ofLabels (hd := hd) had B hn hg h).product.frame z = B.frame z := by
  refine ⟨(hn z hz).symm,(hg z hz).symm,Basis.eq_of_apply_eq fun i => ?_⟩
  refine (push_bijective (label_product ha d hd) hz).injective ?_
  exact (frame_push (label_product ha d hd) hz i).trans (pushFrame_apply d hd B.frame hz i)

end Development
end Curvature.Terminal
