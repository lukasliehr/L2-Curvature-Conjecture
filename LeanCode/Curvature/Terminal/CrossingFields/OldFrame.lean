import Curvature.Terminal.CrossingFields.Norms
import Curvature.Terminal.FrameCover
import Curvature.Terminal.ShortOverlap.Result

/-!
# The frame across the end of the old interval

For Lemma `st:fd198-2:crossing-fields`. An adapted Coulomb frame on `[0,T)` with framed covers on
all positive compact prefixes is a smooth orthonormal frame of the slices over `[s,T)`, `0 ≤ s < T`,
with the Coulomb condition. An interval of the cover of a prefix contains s. The Fermi paths there
give bounded columns and `D_x e(s) ∈ H^q(dx)` for all q. If the bounds (B3) and (B4) hold on all
prefixes with `√2 m ≤ θ` and `C(v-s) ≤ min(log 2,θ)`, the short overlap lemma gives a framed
interval `[s,v]` that agrees with the old frame, and joining gives a framed cover of `[0,v]`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.CrossingFields

open Bel (ChartPoint)
open Connection.Fermi (RotatedFrame productPaths_of_buffer)
open Connection.Temporal (SlabFrame)
open Coulomb (Mat₃ frameArray)
open Coulomb.Buffer (transportCost)
open Coulomb.Overlap (crossingTolerance prior)
open Harmonic (X)
open Optical
open Optical.Lapse (Framed slab)
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open Sobolev (Gradient axis classicalGradient)
open Temporal (Leaf)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

/-- The spatial parts of the last three basis vectors. -/
def spatialPart (e : ChartPoint → Basis (Fin 4) ℝ ChartPoint) (j : Fin 3) (z : Event) : X :=
  (e z j.succ).2

section Frame

variable {c : ℝ} {hc : 0 < c} {P : SlabMetric (Time.Domain.closedInterval hc)} {s T r : ℝ}
    {e : ChartPoint → Basis (Fin 4) ℝ ChartPoint} {hsT : s < T} {Q : SlabMetric (prior hsT)}

/-- The framed product B is the restriction to `[0,r]` of the frame e over the product P. -/
structure IsPrefix (P : SlabMetric (Time.Domain.closedInterval hc))
    (e : ChartPoint → Basis (Fin 4) ℝ ChartPoint) (B : Framed r) : Prop where
  lapse : EqOn B.n P.n (slab r)
  metric : EqOn B.g P.h (slab r)
  frame : EqOn B.frame e (slab r)

/-- The product over `[s,T)` with the old spatial fields has on `[s,r)` the fields of a prefix. -/
theorem IsPrefix.agrees {B : Framed r} (H : IsPrefix P e B) (hs : 0 ≤ s) (hr : r ≤ T)
    (hn : Q.n = P.n) (hh : Q.h = P.h) : Agrees Q (spatialPart e) B := by
  have hm {z : ChartPoint} (hz : z ∈ Ico s r ×ˢ (univ : Set X)) : z ∈ slab r :=
    ⟨⟨hs.trans hz.1.1,hz.1.2.le⟩,mem_univ _⟩
  exact ⟨hs,hr,fun z hz => (congrFun hn z).trans (H.lapse (hm hz)).symm,
    fun z hz => (congrFun hh z).trans (H.metric (hm hz)).symm,fun j z hz =>
      congrArg (fun b : Basis (Fin 4) ℝ ChartPoint => (b j.succ).2) (H.frame (hm hz)).symm⟩

/-- At every time in `[s,T)` a prefix with a framed cover has the given product and frame. -/
theorem exists_agrees (old : PrefixFramed P T e) (hs : 0 ≤ s) (hn : Q.n = P.n) (hh : Q.h = P.h)
    {t : ℝ} (ht : t ∈ Ico s T) :
    ∃ r, t < r ∧ ∃ B : Framed r, Agrees Q (spatialPart e) B ∧ Nonempty (FramedCover B) := by
  obtain ⟨r,hr,hr'⟩ := exists_between ht.2
  obtain ⟨B,h₁,h₂,h₃,h₄⟩ := old r ⟨(hs.trans ht.1).trans_lt hr,hr'⟩
  exact ⟨r,hr,B,IsPrefix.agrees ⟨h₁,h₂,h₃⟩ hs hr'.le hn hh,h₄⟩

/-- The old frame is a smooth orthonormal frame of the slices over `[s,T)`. -/
theorem old_frame (old : PrefixFramed P T e) (hs : 0 ≤ s) (hn : Q.n = P.n) (hh : Q.h = P.h) :
    SlabFrame Q (spatialPart e) where
  smooth j z hz := by
    obtain ⟨r,hr,B,H,-⟩ := exists_agrees old hs hn hh hz.1
    have hm : Ico s r ×ˢ (univ : Set X) ∈ 𝓝[Optical.Slab.side (prior hsT).carrier X] z := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        ((isOpen_before r).mem_nhds hr)] with y hy hy' using ⟨⟨hy.1.1,hy'⟩,mem_univ _⟩
    have hm' : slab r ∈ 𝓝[Optical.Slab.side (prior hsT).carrier X] z :=
      mem_of_superset hm fun y hy => H.mem hy.1
    obtain ⟨U,k,ho,hU,hk,h⟩ := spatial_smooth B j z (H.mem ⟨hz.1.1,hr⟩)
    refine ⟨U,k,ho,hU,hk,?_⟩
    filter_upwards [h.filter_mono (nhdsWithin_le_of_mem hm'),hm] with y hy hy'
      using hy.trans (H.frame j hy').symm
  orthonormal p hp i j := by
    obtain ⟨-,h₁,h₂⟩ := FrameCover.old_basis old (z := p) ⟨hs.trans hp.1.1,hp.1.2⟩
    have h₃ : P.metric p (e p i.succ) (e p j.succ) = _ := h₂ i.succ j.succ
    rw [h₁ i,h₁ j,SlabMetric.metric,ClosedData.productForm_apply] at h₃
    simp only [mul_zero,zero_add,Fin.succ_inj,Fin.succ_ne_zero,if_false] at h₃
    rw [hh]
    exact h₃

/-- The old frame satisfies the Coulomb condition over `[s,T)`. -/
theorem old_coulomb (old : PrefixFramed P T e) (hs : 0 ≤ s) (hn : Q.n = P.n) (hh : Q.h = P.h) :
    ∀ z ∈ Q.slab, ∀ j l, coulombSum Q (spatialPart e) j l z = 0 := fun z hz j l => by
  obtain ⟨r,hr,B,H,⟨h⟩⟩ := exists_agrees old hs hn hh hz.1
  exact H.coulomb h.coulomb ⟨hz.1.1,hr⟩ j l

end Frame

section Record

universe v

variable {D : MaximalData.{v}} {Λ₀ : ℝ} {C : InitialCoordinates D Λ₀} {E L M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace L]
    [TopologicalSpace M] [ChartedSpace L M] {I : ModelWithCorners ℝ E L} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {J : Time.Forward} {h : BilinearField I M} {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J.toDomain t s)]
    {d : Development D I J h t ι F} {a s T v m : ℝ} {c : WindowConstants}
    (W : CoefficientWindow C d 0 a c) {e : ChartPoint → Basis (Fin 4) ℝ ChartPoint}
    (old : PrefixFramed W.slab T e) (hs : 0 ≤ s) (hsT : s < T)
include old hs hsT

/-- **The old columns at an inner time.** They are bounded, and their gradient is in every
`H^q(dx)`. This holds also at the initial cap. -/
theorem old_columns (hT : T ≤ a) :
    (∃ K, ∀ y, ‖frameArray fun i => spatialPart e i (s,y)‖ ≤ K) ∧
      ∀ q, ∃ w : Connection.Buffer.H q (Gradient 3 Mat₃), Connection.Buffer.H.value q w
        =ᵐ[volume] classicalGradient fun y => frameArray fun i => spatialPart e i (s,y) := by
  obtain ⟨v,hsv,hvT⟩ := exists_between hsT
  obtain ⟨B,hn,hg,he,⟨h⟩⟩ := old v ⟨hs.trans_lt hsv,hvT⟩
  have hsv' : s ∈ Icc 0 v := ⟨hs,hsv.le⟩
  obtain ⟨j,hj⟩ := h.cover s hsv'
  have hm : s ∈ Icc (h.left j) (h.right j) := mem_of_mem_nhdsWithin hsv' hj
  have lt := (h.interval j).lt
  have sub := (h.interval j).subset
  let R := W.restrict lt (sub.trans (Icc_subset_Icc_right (hvT.le.trans hT)))
  have hp := productPaths_of_buffer R.buffer lt
  have hF : RotatedFrame R.slab (h.left j) (h.right j) (h.interval j).F (h.interval j).φ
      (spatialPart e) :=
    FrameCover.rotated_shorter (P := window B lt sub) Subset.rfl
      (fun z hz => (hn ⟨sub hz.1,mem_univ _⟩).symm) (fun z hz => (hg ⟨sub hz.1,mem_univ _⟩).symm)
      lt le_rfl (left_mem_Icc.mpr lt.le) (fun z hz i =>
        congrArg (fun b : Basis (Fin 4) ℝ ChartPoint => (b i.succ).2)
          (he ⟨sub hz.1,mem_univ _⟩).symm) (h.interval j).rotated
  constructor
  · obtain ⟨K,-,hK⟩ := (hF.rotated_bounded hp 0).uniform lt.le
    refine ⟨K,fun y => ?_⟩
    have h₁ := hK ⟨0,Weighted.mem_indices.mpr (by simp)⟩ s hm y
    change ‖Mixed.derivs axis 0 (fun x => frameArray fun i => spatialPart e i (s,x)) y‖ ≤ K at h₁
    rwa [Mixed.derivs_zero] at h₁
  · intro q
    obtain ⟨w,-,hw⟩ := hF.rotated_gradient hp q
    exact ⟨w s,hw s hm⟩

/-- **The frame across T.** Let (B3) and (B4) hold with m on every positive compact prefix, let
`√2 m ≤ θ = η₀(C_S,K,2(2 + C_S^{3/2}))` and `C(v-s) ≤ min(log 2,θ)`. The product of the record has a
framed cover over `[0,v]` with the old frame on `[0,T)` and with one interval `[s,v]`. -/
theorem crossing_frame (hTv : T < v) (hv : v ≤ a)
    (hb : ∀ r ∈ Ioo 0 T, ∃ B : Framed r, IsPrefix W.slab e B ∧ B.ConnectionBounds m)
    (hm : √2 * m ≤ crossingTolerance c.C_S c.K)
    (hh : transportCost c.C_S c.H * (v - s) ≤ min (Real.log 2) (crossingTolerance c.C_S c.K)) :
    ∃ (B : Framed v) (k : FramedCover B), B.n = W.slab.n ∧ B.g = W.slab.h ∧
      (∀ z : ChartPoint, z.1 ∈ Ico 0 T → B.frame z = e z) ∧ ∃ F φ, k.HasInterval s v F φ := by
  let R := W.restrict (hsT.trans hTv) (Icc_subset_Icc hs hv)
  have hT : T ∈ Ioo s v := ⟨hsT,hTv⟩
  have he : SlabFrame (R.priorSlab hT) (spatialPart e) := old_frame old hs rfl rfl
  obtain ⟨h₁,h₂⟩ := old_columns W old hs hsT (hTv.le.trans hv)
  have hR := Coulomb.Overlap.maximal_shorter R.slab
    (K := prior hT.1) (fun _ ht => ⟨ht.1,ht.2.le.trans hT.2.le⟩) R.slab_maximal
  have hp (ρ : prior hT.1) : ∃ (r : ℝ) (_ : ρ.val < r) (B : Framed r),
      Agrees (R.priorSlab hT) (spatialPart e) B ∧ B.ConnectionBounds m := by
    obtain ⟨r,hr,hr'⟩ := exists_between ρ.property.2
    obtain ⟨B,hB,hb⟩ := hb r ⟨(hs.trans ρ.property.1).trans_lt hr,hr'⟩
    exact ⟨r,hr,B,hB.agrees hs hr'.le rfl rfl,hb⟩
  obtain ⟨G,hG,-,⟨w,-,-⟩,-,ha⟩ := R.short_overlap hT he (old_coulomb old hs rfl rfl) h₁ h₂ hh
    (iSup_le fun ρ => by
      obtain ⟨r,hr,B,H,hb⟩ := hp ρ
      exact (spatial_slice H hr hb he hR).trans (ENNReal.ofReal_le_ofReal hm))
    ((iSup_le fun ρ => by
      obtain ⟨r,hr,B,H,hb⟩ := hp ρ
      exact temporal_slice H hr hb he hR).trans_lt (ENNReal.ofReal_lt_top (r := √2 * m)))
  obtain ⟨B,k,hn,hg,h₃,-,h₄⟩ := frame_join hs hsT hTv hv old w fun t ht x j => ha t ht x j
  exact ⟨B,k,hn,hg,h₃,_,_,h₄⟩

end Record

end Curvature.Terminal.CrossingFields
