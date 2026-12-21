import Curvature.Registration.GaugeUniqueness.Cone

/-!
# Comparing vacuum metrics in harmonic coordinates

`st:registration:gauge-uniqueness`. Compose the first harmonic map
with the inverse of the second. Use a strict intermediate speed in
the common coordinates. The displacement bound puts the prescribed
past cone inside the region of equality there.
-/

open Filter Module Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Registration

open Einstein

namespace Gauge

/-- A single diffeomorphism and one positive time length work for all
the assertions, including preservation of a common harmonic clock. -/
structure Comparison (O : Set X) (b r : ℝ) (g h : Field) (D : ℝ) (H : Map) (δ : ℝ) : Prop where
  positive : 0 < δ
  short : δ < r / D
  contains : cap b r ⊆ H.source
  source : H.source ⊆ O
  target : H.target ⊆ O
  smooth : ContDiffOn ℝ ∞ H H.source
  inverse : ContDiffOn ℝ ∞ H.symm H.target
  fixes : ∀ x ∈ cap b r, H x = x
  differential : ∀ x ∈ cap b r, fderiv ℝ H x = ContinuousLinearMap.id ℝ X
  domain : cone b r D δ ⊆ H.source
  pullback : ∀ x ∈ cone b r D δ, ∀ u v,
    metric g x u v = metric h (H x) (fderiv ℝ H x u) (fderiv ℝ H x v)
  past : ∀ x ∈ cone b r D δ, x 0 < b → H x 0 < b
  clock : Clock O g → Clock O h → ∀ x ∈ H.source, H x 0 = x 0

namespace Harmonic

variable {O : Set X} {b r : ℝ} {g h : Field} {e d : Map} {A : Prop} {x : X}
    (p : Harmonic O b r g A e) (q : Harmonic O b r h A d)
include p q

theorem trans_derivative (hx : x ∈ e.source) (hy : e x ∈ d.target) :
    fderiv ℝ (e.trans d.symm) x =
      (fderiv ℝ d.symm (e x)).comp (fderiv ℝ e x) := by
  have he := (p.smooth.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hd := (q.inv.contDiffAt (d.open_target.mem_nhds hy)).differentiableAt (by simp)
  exact (hd.hasFDerivAt.comp x he.hasFDerivAt).fderiv

theorem trans_pullback (hx : x ∈ e.source) (hy : e x ∈ d.target)
    (he : changed g e (e x) = changed h d (e x)) (u v : X) :
    metric g x u v = metric h ((e.trans d.symm) x)
      (fderiv ℝ (e.trans d.symm) x u) (fderiv ℝ (e.trans d.symm) x v) := by
  have hm : metric (changed g e) (e x) = metric (changed h d) (e x) :=
    congrArg (fun z : Sym 4 => RicciCoordinates.form z.val) he
  have hi (w : X) : fderiv ℝ e.symm (e x) (fderiv ℝ e x w) = w :=
    DFunLike.congr_fun (p.inverse_forward hx) w
  have H := DFunLike.congr_fun (DFunLike.congr_fun hm (fderiv ℝ e x u)) (fderiv ℝ e x v)
  rw [metric_changed,metric_changed,e.left_inv hx,hi,hi] at H
  rw [p.trans_derivative q hx hy]
  exact H

theorem trans_clock (hA : A) (hx : x ∈ (e.trans d.symm).source) :
    (e.trans d.symm) x 0 = x 0 := by
  have hy : e x ∈ d.target := hx.2
  have h₁ := p.clock hA x hx.1
  have h₂ := q.clock hA _ (d.map_target hy)
  rw [d.right_inv hy,h₁] at h₂
  exact (sub_left_inj.mp h₂).symm

end Harmonic
end Gauge

/-- The two metrics are required to be vacuum only on the open past
side of the cap. The timelike and spacelike tests concern only their
common value on the cap. No Lorentzian condition away from a neighbourhood
of that cap is needed. -/
theorem gauge_uniqueness {O : Set X} {b r C D : ℝ} {g h : Gauge.Field}
    (hr : 0 < r) (hC : 0 < C) (hCD : C < D)
    (hg : Gauge.Datum O b r g) (hh : Gauge.Datum O b r h)
    (hv : EqOn g h (Gauge.cap b r)) (hj : EqOn (jet g) (jet h) (Gauge.cap b r))
    (hs : Gauge.Speed g b r C) :
    ∃ (H : Gauge.Map) (δ : ℝ), Gauge.Comparison O b r g h D H δ := by
  let A := Gauge.Clock O g ∧ Gauge.Clock O h
  obtain ⟨e,p⟩ := hg.harmonic (A := A) hr And.left
  obtain ⟨d,q⟩ := hh.harmonic (A := A) hr And.right
  obtain ⟨c,hCc,hcD⟩ := exists_between hCD
  obtain ⟨a,ha,ha'⟩ := p.common_cone q hg hh hv hj hr hC hCc hs
  obtain ⟨δ,hδ,ht,h₁,h₂⟩ := Gauge.cone_buffer hr (hC.trans hCc) hcD ha
    e.open_source p.contains p.smooth (fun _ hx => p.on_cap hx) (fun _ hx => p.deriv_cap hx)
  have hc (x) (hx : x ∈ Gauge.cone b r D δ) :=
    ha' (e x) (h₂ x hx).1 (h₂ x hx).2.1
  refine ⟨e.trans d.symm,δ,hδ,ht,
    fun _ hx => ⟨p.contains hx,q.target (p.image_cap hx)⟩,
    fun _ hx => p.subset hx.1,fun _ hy => q.subset hy.1,?_,?_,?_,?_,
    fun _ hx => ⟨h₁ hx,(hc _ hx).2.1⟩,?_,?_,?_⟩
  · exact q.inv.comp (p.smooth.mono inter_subset_left) inter_subset_right
  · exact p.inv.comp (q.smooth.mono inter_subset_left) inter_subset_right
  · intro x hx
    change d.symm (e x) = x
    rw [q.inv_cap (p.image_cap hx),p.on_cap hx,spacePart_point,← hx.1,point_spacePart]
  · intro x hx
    rw [p.trans_derivative q (p.contains hx) (q.target (p.image_cap hx)),
      p.deriv_cap hx,q.inv_deriv (p.image_cap hx),ContinuousLinearMap.id_comp]
  · exact fun x hx => p.trans_pullback q (h₁ hx) (hc x hx).2.1 (hc x hx).2.2.1
  · exact fun x hx hxb => (hc x hx).2.2.2 ((h₂ x hx).2.2 hxb)
  · exact fun hgc hhc _ hx => p.trans_clock q ⟨hgc,hhc⟩ hx

end Curvature.Registration
