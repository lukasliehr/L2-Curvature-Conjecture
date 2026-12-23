import Curvature.Coulomb.Restart.Overlap.Prior
import Curvature.Terminal.FermiWindow.CoulombTrace
import Curvature.Terminal.TemporalInput

/-!
# All connection entries of a frame over a normal product

For Lemma `st:fd198-2:crossing-fields`. The lowered entries `(A_γ)_{αβ} = 𝐠(𝐃_{e_γ} e_β,e_α)` of the
frame `e₀ = T`, `e_j = E_j` over a normal product depend only on the germs of the lapse, the metric
and the fields relative to the slab. They are the entries of the connection setting of the frame,
and in a framed product those of its adapted frame. Hence an old frame over `[s,T)` has on the leaf
at `t < r` the entries of a framed product over `[0,r]`, `r ≤ T`, with the same fields. At `t = s`
the time derivatives over `[s,T)` are one sided.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.CrossingFields

open Bel (ChartPoint)
open Connection (lower sign)
open Connection.Temporal (SlabFrame shapeTrace)
open Coulomb.Overlap (prior)
open FrameCover (connection_local fderiv_local fderiv_shorter)
open Harmonic (X)
open Optical
open Optical.Lapse (Framed slab)
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

section Entries

variable {J K : Time.Domain}

/-- The lowered entry `(A_γ)_{αβ} = 𝐠(𝐃_{e_γ} e_β,e_α)` for `e₀ = T` and `e_j = E_j`. -/
def frameEntry (P : SlabMetric J) (E : Fin 3 → Event → X) (γ α β : Fin 4) (z : Event) : ℝ :=
  P.metric z (P.cov (adaptedField P E β) z (adaptedField P E γ z)) (adaptedField P E α z)

variable {P : SlabMetric J} {Q : SlabMetric K} {E E' : Fin 3 → Event → X}

/-- The entries in the connection setting of the adapted frame. -/
theorem entry_setting (h : SlabFrame P E) (hm : ∀ p ∈ P.slab, shapeTrace P p = 0) (q : J × X)
    (γ α β : Fin 4) : lower ((h.setting hm).A γ q) α β = frameEntry P E γ α β (incl q) := by
  have he (β : Fin 4) : ∀ q, dι q ((h.setting hm).e β q) = adaptedField P E β (incl q) :=
    Fin.cases (fun q => (congrArg (dι q) (h.basis_zero q)).trans (P.normal_eq q))
      (fun i q => (congrArg (dι q) (h.basis_succ q i)).trans (Coulomb.Leaf.dι_lift (E i) q)) β
  refine ((h.setting hm).lower_Aform q _ α β).trans ?_
  refine (SlabMetric.field_apply _ _).trans ?_
  rw [he α q,SlabMetric.connection (adapted_smooth h.smooth β) (he β),he γ q]
  rfl

/-- The entries of a framed product. -/
theorem entry_product {S : ℝ} (B : Framed S) (γ α β : Fin 4) :
    EqOn (frameEntry B.slabMetric (spatialFrame B) γ α β) (B.conn γ α β) (slab S) :=
  fun z hz => by
  have h (β : Fin 4) : EqOn (adaptedField B.slabMetric (spatialFrame B) β) (B.e β) (slab S) :=
    Fin.cases (fun w hw => (B.adapted w hw).symm)
      (fun j w hw => Prod.ext (B.spatial_time hw j).symm rfl) β
  let e := adaptedField B.slabMetric (spatialFrame B)
  refine Eq.trans ?_ (B.conn_eq hz γ α β).symm
  change B.metric z ((fderivWithin ℝ (e β) (slab S) z + (B.Γ z).flip (e β z)) (e γ z)) (e α z) = _
  rw [fderivWithin_congr (h β) (h β hz),show e β z = _ from h β hz,show e α z = _ from h α hz,
    show e γ z = _ from h γ hz]
  rfl

/-- The entries over a closed subinterval are those of the whole product. -/
theorem entry_narrow {a b : ℝ} (hab : a < b) (hs : Icc a b ⊆ J.carrier)
    (hE : ∀ i, Slab.Smooth J.carrier (E i)) (γ α β : Fin 4) :
    EqOn (frameEntry (narrow P hab hs) E γ α β) (frameEntry P E γ α β)
      (LowReference.window a b) := fun z hz => by
  let Q := narrow P hab hs
  have h₁ := fderiv_shorter (P := P) (Q := Q) hs (adapted_smooth (P := P) hE β) hz
  have h₂ := fderiv_shorter (P := P) (Q := Q) hs P.smooth_metric_ext hz
  have hc : Q.cov (adaptedField P E β) z = P.cov (adaptedField P E β) z := by
    rw [SlabMetric.cov,SlabMetric.cov,SlabMetric.Γ,SlabMetric.Γ]
    change fderivWithin ℝ (adaptedField P E β) Q.slab z + ((ContinuousLinearMap.compL ℝ Event
      (Event →L[ℝ] ℝ) Event (P.metric z).inverse).comp
        (Chart.koszul (fderivWithin ℝ P.metric Q.slab z))).flip (adaptedField P E β z) = _
    rw [h₁,h₂]
  exact congrArg (fun L : Event →L[ℝ] Event =>
    P.metric z (L (adaptedField P E γ z)) (adaptedField P E α z)) hc

/-- The entries depend only on the germs of the fields relative to the slab. -/
theorem entry_germ {U : Set Event} (hU : IsOpen U) (hs : Q.slab ∩ U = P.slab ∩ U)
    (hn : EqOn Q.n P.n (P.slab ∩ U)) (hh : EqOn Q.h P.h (P.slab ∩ U))
    (he : ∀ j, EqOn (E' j) (E j) (P.slab ∩ U)) (γ α β : Fin 4) :
    EqOn (frameEntry Q E' γ α β) (frameEntry P E γ α β) (P.slab ∩ U) := fun z hz => by
  have hE (β : Fin 4) : EqOn (adaptedField Q E' β) (adaptedField P E β) (P.slab ∩ U) :=
    fun y hy => Fin.cases (motive := fun β => adaptedField Q E' β y = adaptedField P E β y)
      (congrArg (fun n : ℝ => ((n⁻¹,0) : Event)) (hn hy))
      (fun j => congrArg (Prod.mk (0:ℝ)) (he j hy)) β
  have hm : Q.metric z = P.metric z := by
    rw [SlabMetric.metric,SlabMetric.metric,hn hz,hh hz]
  rw [frameEntry,frameEntry,hm,hE γ hz,hE α hz,SlabMetric.cov,SlabMetric.cov,
    connection_local hU hs hn hh hz,fderiv_local hU hs (hE β) hz,hE β hz]

end Entries

section Prior

variable {s T r : ℝ} {hsT : s < T}

/-- The normal product Q over `[s,T)` with the spatial fields E has on `[s,r)` the lapse, the
metric and the spatial frame of the framed product B over `[0,r]`. -/
structure Agrees (Q : SlabMetric (prior hsT)) (E : Fin 3 → Event → X) (B : Framed r) : Prop where
  nonneg : 0 ≤ s
  le : r ≤ T
  lapse : EqOn Q.n B.n (Ico s r ×ˢ univ)
  metric : EqOn Q.h B.g (Ico s r ×ˢ univ)
  frame : ∀ j, EqOn (E j) (spatialFrame B j) (Ico s r ×ˢ univ)

variable {Q : SlabMetric (prior hsT)} {E : Fin 3 → Event → X} {B : Framed r}

theorem Agrees.mem (H : Agrees Q E B) {z : ChartPoint} (hz : z.1 ∈ Ico s r) : z ∈ slab r :=
  ⟨⟨H.nonneg.trans hz.1,hz.2.le⟩,mem_univ _⟩

/-- The spatial fields of a framed product are smooth up to the caps. -/
theorem spatial_smooth {S : ℝ} (B : Framed S) (j : Fin 3) :
    Slab.Smooth (Icc 0 S) (spatialFrame B j) := fun z hz =>
  (Lapse.chart_slab (B.smooth_e j.succ) z hz).postcomp (a := Prod.snd) hz isOpen_univ
    (mem_univ _) contDiff_snd.contDiffOn

/-- The framed product cut to `[s,r]`. All derivatives are taken within this interval. -/
abbrev Agrees.tail (H : Agrees Q E B) (hsr : s < r) : SlabMetric (Time.Domain.closedInterval hsr) :=
  narrow B.slabMetric hsr (Icc_subset_Icc_left H.nonneg)

/-- Before r the cut to `[s,r]` has the points of `[s,r)`. -/
theorem Agrees.tail_inter (H : Agrees Q E B) (hsr : s < r) :
    (H.tail hsr).slab ∩ {w : Event | w.1 < r} = Ico s r ×ˢ univ := by
  ext w
  exact ⟨fun h => ⟨⟨h.1.1.1,h.2⟩,mem_univ _⟩,fun h => ⟨⟨⟨h.1.1,h.1.2.le⟩,mem_univ _⟩,h.1.2⟩⟩

/-- Before r the product over `[s,T)` has the points of the cut to `[s,r]`. -/
theorem Agrees.slab_inter (H : Agrees Q E B) (hsr : s < r) :
    Q.slab ∩ {w : Event | w.1 < r} = (H.tail hsr).slab ∩ {w : Event | w.1 < r} := by
  rw [H.tail_inter hsr]
  ext w
  exact ⟨fun h => ⟨⟨h.1.1.1,h.2⟩,mem_univ _⟩,
    fun h => ⟨⟨⟨h.1.1,h.1.2.trans_le H.le⟩,mem_univ _⟩,h.1.2⟩⟩

theorem isOpen_before (r : ℝ) : IsOpen {w : Event | w.1 < r} :=
  isOpen_lt continuous_fst continuous_const

/-- On the leaves before r the old frame has the entries of the framed product. -/
theorem Agrees.entry (H : Agrees Q E B) {z : ChartPoint} (hz : z.1 ∈ Ico s r) (γ α β : Fin 4) :
    frameEntry Q E γ α β z = B.conn γ α β z := by
  have hsr : s < r := hz.1.trans_lt hz.2
  have hi := H.tail_inter hsr
  have h₁ := entry_germ (P := H.tail hsr) (Q := Q) (E := spatialFrame B) (E' := E)
    (isOpen_before r) (H.slab_inter hsr) (by rw [hi]; exact H.lapse) (by rw [hi]; exact H.metric)
    (fun j => by rw [hi]; exact H.frame j) γ α β
      (show z ∈ (H.tail hsr).slab ∩ {w : Event | w.1 < r} by rw [hi]; exact ⟨hz,mem_univ _⟩)
  have h₂ := entry_narrow (P := B.slabMetric) hsr (Icc_subset_Icc_left H.nonneg)
    (spatial_smooth B) γ α β
    (show z ∈ LowReference.window s r from ⟨⟨hz.1,hz.2.le⟩,mem_univ _⟩)
  exact h₁.trans (h₂.trans (entry_product B γ α β (H.mem hz)))

/-- The Coulomb sum over a closed subinterval is that of the whole product. -/
theorem coulomb_narrow {J : Time.Domain} {P : SlabMetric J} {E : Fin 3 → Event → X} {a b : ℝ}
    (hab : a < b) (hs : Icc a b ⊆ J.carrier) (hE : ∀ i, Slab.Smooth J.carrier (E i)) (j l : Fin 3)
    {z : Event} (hz : z ∈ LowReference.window a b) :
    coulombSum (narrow P hab hs) E j l z = coulombSum P E j l z := by
  have he (i j l : Fin 3) : EqOn (spatialEntry (narrow P hab hs) E i j l) (spatialEntry P E i j l)
      (LowReference.window a b) := entry_narrow (P := P) hab hs hE i.succ j.succ l.succ
  rw [coulombSum,coulombSum]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_)
  · refine congrArg (fun L : Event →L[ℝ] ℝ => L ((0:ℝ),E i z)) ?_
    exact (fderivWithin_congr (he i j l) (he i j l hz)).trans (fderiv_shorter (P := P)
      (Q := narrow P hab hs) hs (FermiWindow.entry_slab P hE i j l) hz)
  · rw [he i m i hz,he m j l hz]

/-- On the leaves before r the old frame satisfies the Coulomb condition of the framed product. -/
theorem Agrees.coulomb (H : Agrees Q E B) (hB : B.Coulomb) {z : ChartPoint} (hz : z.1 ∈ Ico s r)
    (j l : Fin 3) : coulombSum Q E j l z = 0 := by
  have hsr : s < r := hz.1.trans_lt hz.2
  have hi := H.tail_inter hsr
  have h₁ := FrameCover.coulomb_local (P := H.tail hsr) (Q := Q) (E := spatialFrame B) (E' := E)
    (isOpen_before r) (H.slab_inter hsr) (by rw [hi]; exact H.lapse) (by rw [hi]; exact H.metric)
    (fun j => by rw [hi]; exact H.frame j) j l
      (show z ∈ (H.tail hsr).slab ∩ {w : Event | w.1 < r} by rw [hi]; exact ⟨hz,mem_univ _⟩)
  have h₂ := coulomb_narrow (P := B.slabMetric) hsr (Icc_subset_Icc_left H.nonneg)
    (spatial_smooth B) j l
    (show z ∈ LowReference.window s r from ⟨⟨hz.1,hz.2.le⟩,mem_univ _⟩)
  exact h₁.trans (h₂.trans ((FrameCover.coulomb_framed B).mp hB z (H.mem hz) j l))

end Prior

end Curvature.Terminal.CrossingFields
