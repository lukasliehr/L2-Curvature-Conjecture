import Curvature.Geometry.ComparableCoordinates
import Curvature.Recovery.FramedProduct

/-!
# Framed products from product coordinates

For `st:fm177-1:cap-setting`. A vacuum setting with a Coulomb frame, product coordinates
`[a,b] × ℝ³` and leaf metrics comparable to the Euclidean metric is a framed product. The leaves
are complete by the comparison of the distances. The product coordinates have smooth local
inverses by the inverse function theorem, so they are product charts over the clock up to the caps.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Connection (Setting)
open Connection.Temporal (ProductChart)
open Harmonic (X)
open Optical.NormalData (Event)
open Temporal (ClockChart Model)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t}

/-- Near a point of the slab the chart of `M` is a smooth function of the product coordinates. -/
theorem product_inverse {Ω : Set Event} (P : ProductChart C Ω) (q a : M)
    (hq : q ∈ (extChartAt I a).source) :
    ∃ (f : Event → E) (U : Set Event), IsOpen U ∧ P.map q ∈ U ∧ ContDiffOn ℝ ∞ f U ∧
      ∀ z, P.map z ∈ U → z ∈ (extChartAt I a).source ∧ f (P.map z) = extChartAt I a z := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨φ,U,hU,hm,hφ,hx,hi⟩ := P.chart_extension q a hq
  obtain ⟨L,hL⟩ := id hi
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hc : ContDiffAt ℝ ∞ φ (extChartAt I a q) := hφ.contDiffAt (hU.mem_nhds hm)
  have hd : HasFDerivAt φ (L : E →L[ℝ] Event) (extChartAt I a q) :=
    hL ▸ (hc.differentiableAt hn).hasFDerivAt
  let F := hc.toOpenPartialHomeomorph φ hd hn
  have hF : extChartAt I a q ∈ F.source := hc.mem_toOpenPartialHomeomorph_source hd hn
  have he : φ (extChartAt I a q) = P.map q := (hx q hq hm).1
  let S : Set E := U ∩ fderiv ℝ φ ⁻¹' {L | L.IsInvertible}
  have hS : IsOpen S := (hφ.fderiv_of_isOpen hU (m := ∞) (by simp)).continuousOn
    |>.isOpen_inter_preimage hU ContinuousLinearEquiv.isOpen
  let N : Set M := (extChartAt I a).source ∩ extChartAt I a ⁻¹' (U ∩ F.source)
  have hN : IsOpen N := (continuousOn_extChartAt a).isOpen_inter_preimage
    (isOpen_extChartAt_source a) (hU.inter F.open_source)
  obtain ⟨O,hO,hON⟩ := P.embedding.isInducing.isOpen_iff.mp hN
  refine ⟨F.symm,O ∩ (F.target ∩ F.symm ⁻¹' S),hO.inter (F.isOpen_inter_preimage_symm hS),
    ⟨(hON.symm ▸ ⟨hq,hm,hF⟩ : q ∈ P.map ⁻¹' O),?_,?_⟩,?_,?_⟩
  · exact he ▸ F.map_source hF
  · have h : F.symm (P.map q) = extChartAt I a q := he ▸ F.left_inv hF
    rw [mem_preimage,h]
    exact ⟨hm,hi⟩
  · rintro y ⟨-,hy,hyU,L',hL'⟩
    have hs : ContDiffAt ℝ ∞ φ (F.symm y) := hφ.contDiffAt (hU.mem_nhds hyU)
    exact (F.contDiffAt_symm hy (hL' ▸ (hs.differentiableAt hn).hasFDerivAt) hs).contDiffWithinAt
  · rintro z ⟨hz,-⟩
    obtain ⟨h₁,h₂,h₃⟩ : z ∈ N := hON ▸ hz
    refine ⟨h₁,?_⟩
    rw [← (hx z h₁ h₂).1]
    exact F.left_inv h₃

/-- Product coordinates over a time domain are a product chart over the clock at each point. -/
theorem clockChart_of_product {J : Time.Domain} (P : ProductChart C (J.carrier ×ˢ univ)) (p : M) :
    Nonempty (ClockChart I J t p) := by
  have : Nonempty M := ⟨p⟩
  have hr {y : Event} (hy : y ∈ J.carrier ×ˢ (univ : Set X)) :
      P.map (Function.invFun P.map y) = y := Function.invFun_eq (P.exists_point hy)
  let e : PartialEquiv M Model :=
    { toFun := P.map
      invFun := Function.invFun P.map
      source := univ
      target := J.carrier ×ˢ univ
      map_source' := fun q _ => P.mem q
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun q _ => Function.leftInverse_invFun P.embedding.injective q
      right_inv' := fun y hy => hr hy }
  refine ⟨⟨e,mem_univ _,isOpen_univ,P.embedding.continuous.continuousOn,?_,univ,isOpen_univ,
    (univ_inter _).symm,fun q _ => P.clock q,fun q _ a ha => ?_,fun q _ a ha => ?_⟩⟩
  · exact P.embedding.isInducing.continuousOn_iff.mpr (continuousOn_id.congr fun y hy => hr hy)
  · obtain ⟨φ,U,hU,hm,hφ,hx,-⟩ := P.chart_extension q a ha
    exact ⟨φ,U,hU,hm,hφ,fun z hz hzU => ⟨mem_univ _,(hx z hz hzU).1⟩⟩
  · obtain ⟨f,U,hU,hm,hf,hx⟩ := product_inverse P q a ha
    refine ⟨f,U,hU,hm,hf,fun y hy hyU => ?_⟩
    have h := hx (Function.invFun P.map y) ((hr hy).symm ▸ hyU)
    rwa [hr hy] at h

/-- A vacuum Coulomb setting with product coordinates over `[a,b]`, lapse in `[1/2,1]` and leaf
metrics between `Λ⁻¹` and `Λ` is a framed product. -/
def FramedProduct.ofChart {a b Λ : ℝ} (lt : a < b) (width : b - a ≤ 1)
    (P : ProductChart C (Icc a b ×ˢ univ)) (hv : C.metric.Vacuum) (hc : C.Coulomb)
    (hn : ∀ p, lapse I g t p ∈ Icc (1/2) 1) (hΛ : 1 ≤ Λ)
    (hm : ∀ s ∈ Icc a b, ∀ x v : X,
      Λ⁻¹ * ‖v‖ ^ 2 ≤ P.h (s,x) v v ∧ P.h (s,x) v v ≤ Λ * ‖v‖ ^ 2) :
    FramedProduct C a b Λ where
  lt := lt
  width := width
  chart := P
  slab :=
    { vacuum := hv
      coulomb := hc
      nonempty := ⟨a,left_mem_Icc.mpr lt.le⟩
      length := by
        refine (Real.volume_Icc (a := a) (b := b)).trans_le ?_
        exact ENNReal.ofReal_le_one.mpr width
      level := fun s => P.slice_level _
      occupied := fun _ => inferInstance
      complete := fun s => (ComparableCoordinates.complete _ hΛ (by
        rw [P.slice_metric]
        exact fun x v => hm s s.property x v)).2.2.2.2
      image := fun _ => by
        ext s
        refine ⟨?_,fun hs => ?_⟩
        · rintro ⟨p,rfl⟩
          exact P.clock p ▸ (P.mem p).1
        · obtain ⟨p,hp⟩ := P.exists_point (z := (s,0)) ⟨hs,mem_univ _⟩
          exact ⟨p,(P.clock p).symm.trans (congrArg Prod.fst hp)⟩
      charts := fun h p => clockChart_of_product (J := h.domain) P p }
  lapse_range := hn
  one_le := hΛ
  comparable := hm

end Curvature.Recovery
