import Curvature.Geometry.NormalProduct.Dependence.Joint
import Curvature.Geometry.NormalProduct.LocalFlow.Basic

/-!
# From one local flow box to the whole clock interval

For `st:main:normal-product`, first use smooth extensions in both the
initial and the final charts. Then propagate smooth joint dependence
through a connected interval using the orbit identity at intermediate
times. Only continuity of a single orbit is used in this propagation.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {Γ : M → ℝ → M} {p q : M} {t : M → ℝ} {r : ℝ}

/-- The product of two possible faces is handled in the open set where
the two chart extensions and the Euclidean evaluation are defined. -/
theorem LocalFlow.joint (L : LocalFlow I g J t p)
    (hΓ : ∀ y ∈ L.near, EqOn (Γ y) (L.curve y) L.interval)
    (hq : q ∈ L.near) (hr : r ∈ L.interval) : JointAt I J Γ q r := by
  intro a b ha hb
  obtain ⟨φ,U,ho,hm,hφ,eφ⟩ := L.chart.forward q hq.1 a ha
  have hc : Γ q r ∈ L.chart.e.source := by
    rw [hΓ q hq hr]
    exact L.curve_source hq hr
  obtain ⟨ψ,V,ho',hm',hψ,eψ⟩ := L.chart.inverse (Γ q r) hc b hb
  let Y := fun z : ℝ × E => (z.1,φ z.2)
  let A := L.W ×ˢ U
  let O := A ∩ Y ⁻¹' (L.W ×ˢ L.W ×ˢ L.B)
  let Z := fun z : ℝ × E => (z.1,L.flow (Y z))
  let D := O ∩ Z ⁻¹' V
  have hy : ContDiffOn ℝ ∞ Y A := contDiffOn_fst.prodMk
    (hφ.comp contDiffOn_snd (fun _ hz => hz.2))
  have hO : IsOpen O := hy.continuousOn.isOpen_inter_preimage
    (L.open_W.prod ho) (L.open_W.prod (L.open_W.prod L.open_B))
  have hz : ContDiffOn ℝ ∞ Z O :=
    contDiffOn_fst.prodMk (L.smooth.comp (hy.mono inter_subset_left) inter_subset_right)
  have he (s : ℝ) (hs : s ∈ J.carrier) (y : M) (hya : y ∈ (extChartAt I a).source)
      (hd : (s,extChartAt I a y) ∈ O) :
      Γ y s ∈ L.chart.e.source ∧ Z (s,extChartAt I a y) = L.chart.e (Γ y s) := by
    obtain ⟨hy',e⟩ := eφ _ hya hd.1.2
    have hym : y ∈ L.near := ⟨hy',by rw [mem_preimage,← e]; exact hd.2.2⟩
    have hsm : s ∈ L.interval := ⟨hd.1.1,hs⟩
    rw [hΓ y hym hsm]
    refine ⟨L.curve_source hym hsm,?_⟩
    rw [L.curve_apply hym hsm]
    change (s,L.flow (s,φ (extChartAt I a y))) = _
    rw [e,← L.chart.time _ hy',Prod.mk.eta]
  have hrep (s : ℝ) (hs : s ∈ J.carrier) (y : M) (hya : y ∈ (extChartAt I a).source)
      (hd : (s,extChartAt I a y) ∈ D) :
      Γ y s ∈ (extChartAt I b).source ∧ ψ (Z (s,extChartAt I a y)) = extChartAt I b (Γ y s) := by
    obtain ⟨hq',he'⟩ := he s hs y hya hd.1
    have hl := eψ _ (he' ▸ L.chart.e.map_source hq' : Z (s,extChartAt I a y) ∈ L.chart.e.target)
      hd.2
    rw [he',L.chart.e.left_inv hq'] at hl
    rwa [he']
  refine ⟨⟨D,ψ ∘ Z,hz.continuousOn.isOpen_inter_preimage hO ho',
    hψ.comp (hz.mono inter_subset_left) inter_subset_right,fun _ hs _ hy hd => (hrep _ hs _ hy hd).1,
    fun _ hs _ hy hd => (hrep _ hs _ hy hd).2⟩,?_⟩
  have hmem : (r,extChartAt I a q) ∈ O := by
    refine ⟨⟨hr.1,hm⟩,hr.1,?_⟩
    change φ (extChartAt I a q) ∈ L.W ×ˢ L.B
    rw [(eφ q ha hm).2]
    exact hq.2
  exact ⟨hmem,by rw [mem_preimage,(he _ hr.2 q ha hmem).2]; exact hm'⟩

/-- Smooth local dependence near each initial time propagates through
a connected time domain in both directions. -/
theorem JointAt.propagate
    (hΓ : ∀ p, Orbit I g t J.carrier (Γ p)) (h₀ : ∀ p, Γ p (t p) = p)
    (ht : ∀ p, t p ∈ J.carrier)
    (hcomp : ∀ p s, s ∈ J.carrier → ∀ u, u ∈ J.carrier → Γ (Γ p s) u = Γ p u)
    (hloc : ∀ p, ∃ L : LocalFlow I g J t p, ∀ q ∈ L.near, EqOn (Γ q) (L.curve q) L.interval)
    (p : M) (hr : r ∈ J.carrier) : JointAt I J Γ p r := by
  let Rel := fun u v => JointAt I J Γ (Γ p u) v
  have hlocal (s) (hs : s ∈ J.carrier) : ∀ᶠ u in 𝓝[J.carrier] s, Rel s u ∧ Rel u s := by
    obtain ⟨L,hL⟩ := hloc (Γ p s)
    have hw := L.mem_W
    rw [(hΓ p).level s hs] at hw
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (L.open_W.mem_nhds hw),
      ((hΓ p).path.continuousOn s hs).preimage_mem_nhdsWithin (L.open_near.mem_nhds L.mem_near)]
      with u hu huw hq
    exact ⟨L.joint hL L.mem_near ⟨huw,hu⟩,L.joint hL hq ⟨hw,hs⟩⟩
  have htrans (a b c) (ha : a ∈ J.carrier) (hb : b ∈ J.carrier) (hc : c ∈ J.carrier)
      (hab : Rel a b) (hbc : Rel b c) : Rel a c := by
    apply JointAt.step hab _ hb (fun q => hcomp q b hb) hc
    rw [hcomp p a ha b hb]
    exact hbc
  have H := J.connected.isPreconnected.induction₂' Rel hlocal htrans (ht p) hr
  simpa only [Rel,h₀] using H

end Curvature.Temporal
