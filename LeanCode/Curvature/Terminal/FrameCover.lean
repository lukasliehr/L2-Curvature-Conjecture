import Curvature.Terminal.FrameCover.Spacetime

/-!
# Restriction and joining of framed intervals

Lemma `st:fd198-2:frame-cover`. Over `[0,c]` a framed cover of a smooth admissible normalized
maximal development restricts to the cut at every `u ∈ (0,c]`, where the intersections of positive
length are retained with their witnesses. An adapted Coulomb frame on `[0,T)` with framed prefixes
and one framed interval `[s,v]`, `s < T < v`, which agrees with it on `[s,T)`, give a framed cover
of the cut at v. The cut has the lapse and the leaf metrics of the development in the same labels.
-/

open Filter Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal

open Bel (ChartPoint)
open Harmonic (X)
open NormalLapse.Product (G)
open Optical
open Optical.Lapse (Framed)
open Optical.NormalData (Event)
open Restart.GraphSlab (interval)
open Strategy.NormalGraph (SpaceData label_product)
open Strategy.Provisional (cut)
open Temporal (Leaf)
open TimeCut (leafCharts leafManifold)

local notation "A₄" => 𝓡∂ 4

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] [SecondCountableTopology M]
    {c : ℝ} {hc : 0 < c} {g : BilinearField (𝓡∂ 4) M} {t : M → ℝ}
    [∀ s : interval hc, ChartedSpace X (Leaf (interval hc).toDomain t s)]
    [∀ s : interval hc, IsManifold 𝓘(ℝ,X) ∞ (Leaf (interval hc).toDomain t s)]
    {g₀ k₀ : BilinearField 𝓘(ℝ,X) X} {H : SpaceData g₀ k₀} {ι : X → M} {F : ℝ × X → M}

section Labels

variable (d : Development H.datum (𝓡∂ 4) (interval hc) g t ι F) (hd : d.Smooth)

/-- The normal product `-n²dt² + g(t)` of a smooth development over `[0,c]` in its labels. -/
def labelMetric : SlabMetric (Time.Domain.closedInterval hc) :=
  let e (p : M) : Basis (Fin 4) ℝ (TangentSpace A₄ p) :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let P := label_product hc d hd
  { n := fun z => lapse A₄ g t (F z)
    h := fun z => G A₄ g F z.1 z.2
    smooth_n := Lapse.chart_slab (Lapse.Labels.n_smooth (e := e) P)
    smooth_h := Lapse.chart_slab (Lapse.Labels.g_smooth (e := e) P)
    n_pos := fun _ => Lapse.Labels.n_pos (e := e) (s := c) P _
    h_symm := fun hp => Lapse.Labels.g_symm (e := e) P hp
    h_pos := fun hp => Lapse.Labels.g_pos (e := e) P hp }

variable {d hd} {u : ℝ}

/-- A framed cover of a framed product over `[0,u]` with the lapse and the leaf metrics of the
development over `[0,c]` is one of the cut development at u. -/
theorem cut_development (had : d.Admissible) (hu : u ∈ Ioc 0 c) {B : Framed u}
    (hn : EqOn B.n (labelMetric d hd).n (Lapse.slab u))
    (hg : EqOn B.g (labelMetric d hd).h (Lapse.slab u)) (h : FramedCover B) :
    let hK : (interval hu.1).carrier ⊆ (interval hc).carrier := Icc_subset_Icc_right hu.2
    let C := TimeCut.restrict d.space (K := (interval hu.1).toDomain) hK
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) (K := (interval hu.1).toDomain) (J := (interval hc).toDomain) hK
    letI := leafManifold (t := t) (K := (interval hu.1).toDomain) (J := (interval hc).toDomain) hK
    ∃ P : FramedDevelopment hu.1 (d.restrict (K := interval hu.1) hK),
      (∀ z ∈ Lapse.slab u, P.product.n z = B.n z ∧ P.product.g z = B.g z ∧
        P.product.frame z = B.frame z) ∧
      (∀ i, ∃ j, P.cover.left i = h.left j ∧ P.cover.right i = h.right j) ∧
      ∀ j, P.cover.HasInterval (h.left j) (h.right j) (h.interval j).F (h.interval j).φ := by
  intro hK C
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (K := (interval hu.1).toDomain) (J := (interval hc).toDomain) hK
  letI := leafManifold (t := t) (K := (interval hu.1).toDomain) (J := (interval hc).toDomain) hK
  have hn' (z : ChartPoint) (hz : z ∈ Lapse.slab u) :=
    (hn hz).trans (C.label_lapse d.space d.product hK ⟨z.1,hz.1⟩ z.2).symm
  have hg' (z : ChartPoint) (hz : z ∈ Lapse.slab u) :=
    (hg hz).trans (congrFun (C.label_metric d.space d.product hK ⟨z.1,hz.1⟩) z.2).symm
  exact ⟨.ofLabels (hd := d.smooth_restrict (K := interval hu.1) hK hd)
      (had.restrict (K := interval hu.1) hK) B hn' hg' h,
    fun z hz => FramedDevelopment.ofLabels_product _ B hn' hg' h hz,
    fun i => ⟨i,rfl,rfl⟩,fun j => ⟨j,rfl,rfl,rfl,rfl⟩⟩

/-- **Lemma** `st:fd198-2:frame-cover`, restriction. Let a smooth admissible normalized maximal
development over `[0,c]` have a framed cover. For `0 < u ≤ c` the cut at u has one for the same
lapse, leaf metrics and frame in the labels. Its intervals are the intersections with `[0,u]` of
positive length, with the same Fermi frames and logarithms. -/
theorem frame_cover_restrict (P : FramedDevelopment hc d) (hu : u ∈ Ioc 0 c) :
    let hK : (interval hu.1).carrier ⊆ (interval hc).carrier := Icc_subset_Icc_right hu.2
    let C := TimeCut.restrict d.space (K := (interval hu.1).toDomain) hK
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) (K := (interval hu.1).toDomain) (J := (interval hc).toDomain) hK
    letI := leafManifold (t := t) (K := (interval hu.1).toDomain) (J := (interval hc).toDomain) hK
    ∃ P' : FramedDevelopment hu.1 (d.restrict (K := interval hu.1) hK),
      (∀ z ∈ Lapse.slab u, P'.product.n z = P.product.n z ∧ P'.product.g z = P.product.g z ∧
        P'.product.frame z = P.product.frame z) ∧
      (∀ i, ∃ j, P.cover.left j < u ∧ P'.cover.left i = P.cover.left j ∧
        P'.cover.right i = min (P.cover.right j) u) ∧
      ∀ j, P.cover.left j < u → P'.cover.HasInterval (P.cover.left j) (min (P.cover.right j) u)
        (P.cover.interval j).F (P.cover.interval j).φ := by
  intro hK C
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (K := (interval hu.1).toDomain) (J := (interval hc).toDomain) hK
  letI := leafManifold (t := t) (K := (interval hu.1).toDomain) (J := (interval hc).toDomain) hK
  obtain ⟨P',hP,hi,hj⟩ := cut_development (hd := P.smooth) P.admissible hu
    (B := cut P.product hu) (fun _ _ => rfl) (fun _ _ => rfl) (P.cover.restrict hu)
  refine ⟨P',hP,fun i => ?_,fun j hl => ?_⟩
  · obtain ⟨k,hl,hr⟩ := hi i
    exact ⟨((P.cover.retained u).symm k).val,((P.cover.retained u).symm k).property,hl,hr⟩
  · obtain ⟨k,h₁,h₂,h₃,h₄⟩ := P.cover.restrict_retains hu j hl
    obtain ⟨i,h₁',h₂',h₃',h₄'⟩ := hj k
    exact ⟨i,h₁'.trans h₁,h₂'.trans h₂,h₃'.trans h₃,h₄'.trans h₄⟩

/-- **Lemma** `st:fd198-2:frame-cover`, joining. Let a smooth admissible normalized maximal
development be given over `[0,c]`, with an adapted Coulomb frame e on `[0,T)` whose positive compact
prefixes have framed covers. If one framed interval `[s,v]`, `0 ≤ s < T < v ≤ c`, has a frame that
agrees with e on `[s,T)`, the cut at v has a framed cover. Its frame is e on `[0,T)` and the
transported and rotated frame on `[s,v]`, and `[s,v]` is one of its intervals. -/
theorem frame_cover_join (had : d.Admissible) {T s v : ℝ} (hs : 0 ≤ s) (hsT : s < T) (hTv : T < v)
    (hv : v ≤ c) {e : ChartPoint → Basis (Fin 4) ℝ ChartPoint} {E : Fin 3 → Event → X}
    (old : PrefixFramed (labelMetric d hd) T e)
    (new : FramedWindow (narrow (labelMetric d hd) (hsT.trans hTv)
      (FrameCover.new_subset (hc := hc) hs hv)) E s v)
    (agree : ∀ t ∈ Ico s T, ∀ (x : X) (j : Fin 3), E j (t,x) = (e (t,x) j.succ).2) :
    let hu : v ∈ Ioc 0 c := ⟨(hs.trans_lt hsT).trans hTv,hv⟩
    let hK : (interval hu.1).carrier ⊆ (interval hc).carrier := Icc_subset_Icc_right hu.2
    let C := TimeCut.restrict d.space (K := (interval hu.1).toDomain) hK
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) (K := (interval hu.1).toDomain) (J := (interval hc).toDomain) hK
    letI := leafManifold (t := t) (K := (interval hu.1).toDomain) (J := (interval hc).toDomain) hK
    ∃ P : FramedDevelopment hu.1 (d.restrict (K := interval hu.1) hK),
      (∀ z ∈ Lapse.slab v, P.product.n z = (labelMetric d hd).n z ∧
        P.product.g z = (labelMetric d hd).h z) ∧
      (∀ z : ChartPoint, z.1 ∈ Ico 0 T → P.product.frame z = e z) ∧
      (∀ z : ChartPoint, z.1 ∈ Icc s v → ∀ j, spatialFrame P.product j z = E j z) ∧
      P.cover.HasInterval s v new.F new.φ := by
  intro hu hK C
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (K := (interval hu.1).toDomain) (J := (interval hc).toDomain) hK
  letI := leafManifold (t := t) (K := (interval hu.1).toDomain) (J := (interval hc).toDomain) hK
  obtain ⟨B,h,hn,hg,h₁,h₂,i,hl,hr,hF,hφ⟩ := frame_join hs hsT hTv hv old new agree
  obtain ⟨P,hP,-,hi⟩ := cut_development (hd := hd) had hu (fun z _ => congrFun hn z)
    (fun z _ => congrFun hg z) h
  refine ⟨P,fun z hz => ?_,fun z hz => ?_,fun z hz j => ?_,?_⟩
  · rw [(hP z hz).1,(hP z hz).2.1,hn,hg]
    exact ⟨rfl,rfl⟩
  · exact ((hP z ⟨⟨hz.1,(hz.2.trans hTv).le⟩,mem_univ _⟩).2.2).trans (h₁ z hz)
  · refine (congrArg (fun b : Basis (Fin 4) ℝ ChartPoint => (b j.succ).2)
      (hP z ⟨⟨hs.trans hz.1,hz.2⟩,mem_univ _⟩).2.2).trans ?_
    exact congrArg Prod.snd ((h₂ z hz).2 j)
  · obtain ⟨k,h₁',h₂',h₃',h₄'⟩ := hi i
    exact ⟨k,h₁'.trans hl,h₂'.trans hr,h₃'.trans hF,h₄'.trans hφ⟩

/-- Framed developments over all cuts at `r < T` with a common frame in the labels are framed
prefixes. -/
theorem prefixFramed_of_cuts {T : ℝ} (hT : T ≤ c) {e : ChartPoint → Basis (Fin 4) ℝ ChartPoint}
    (h : ∀ r (hr : r ∈ Ioo 0 T),
      let hK : (interval hr.1).carrier ⊆ (interval hc).carrier :=
        Icc_subset_Icc_right (hr.2.le.trans hT)
      let C := TimeCut.restrict d.space (K := (interval hr.1).toDomain) hK
      letI := C.charts
      letI := C.manifold
      letI := leafCharts (t := t) (K := (interval hr.1).toDomain) (J := (interval hc).toDomain) hK
      letI := leafManifold (t := t) (K := (interval hr.1).toDomain) (J := (interval hc).toDomain) hK
      ∃ P : FramedDevelopment hr.1 (d.restrict (K := interval hr.1) hK),
        EqOn P.product.frame e (Lapse.slab r)) :
    PrefixFramed (labelMetric d hd) T e := by
  intro r hr
  have hK : (interval hr.1).carrier ⊆ (interval hc).carrier :=
    Icc_subset_Icc_right (hr.2.le.trans hT)
  let C := TimeCut.restrict d.space (K := (interval hr.1).toDomain) hK
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (K := (interval hr.1).toDomain) (J := (interval hc).toDomain) hK
  letI := leafManifold (t := t) (K := (interval hr.1).toDomain) (J := (interval hc).toDomain) hK
  obtain ⟨P,hP⟩ := h r hr
  exact ⟨P.product,fun z hz => C.label_lapse d.space d.product hK ⟨z.1,hz.1⟩ z.2,
    fun z hz => congrFun (C.label_metric d.space d.product hK ⟨z.1,hz.1⟩) z.2,hP,⟨P.cover⟩⟩

end Labels
end Curvature.Terminal
