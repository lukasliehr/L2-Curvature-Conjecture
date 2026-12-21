import Curvature.Bel.Cuts.Data
import Curvature.Bel.Cuts.Strip
import Curvature.Bel.BoundedLocalizers

/-!
# Localizing a closed cut to regular face charts

For `st:fd021-1:face-limits`, the same finite family localizes both
the limiting face integral and all sufficiently late derivative strips.
This includes an empty family when the level misses the cutoff support.
-/

open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Bel.Cuts.Cutoff

variable {ι : Type*} [Fintype ι] {d : Data ι} (C : Cutoff d) (i : ι)

/-- One chart and one subordinate compactly supported weight. -/
structure Piece (d : Data ι) (i : ι) where
  P : FaceChart d i
  good : P.e.target ⊆ d.W i
  q : ChartPoint → ℝ
  continuous : Continuous q
  compact : HasCompactSupport q
  support : tsupport q ⊆ P.e.target
  nonneg : ∀ x, 0 ≤ q x

theorem pieces :
    ∃ (n : ℕ) (L : Fin n → Piece d i),
      (∀ᶠ m in atTop, ∀ x ∈ C.K i m, ∑ k, (L k).q x = 1) ∧
        ∀ x ∈ d.face i, ∑ k, (L k).q x = 1 := by
  let B := {x ∈ tsupport C.χ | d.f i x = 0}
  have hb : IsCompact B :=
    compact_inter_test C.compact d.openU C.sub (d.continuous i)
      (isClosed_singleton (x := (0:ℝ)))
  let A := {P : FaceChart d i // P.e.target ⊆ d.W i}
  have hc : B ⊆ ⋃ j : A, j.val.e.target := by
    intro x hx
    obtain ⟨P,hxP,hPW⟩ := d.face_chart i ⟨C.sub hx.1,hx.2⟩
    exact mem_iUnion.mpr ⟨⟨P,hPW⟩,hxP⟩
  obtain ⟨n,j,q,_,hq,hb',hs,_,W,ho,hW,hw⟩ :=
    bounded_localizers 𝓘(ℝ,ChartPoint) hb (fun a : A => a.val.e.target)
      (fun a => a.val.e.open_target) hc
  let L : Fin n → Piece d i := fun k =>
    ⟨(j k).val,(j k).property,q k,(hq k).continuous,(hs k).1,(hs k).2,fun x => (hb' k x).1⟩
  refine ⟨n,L,?_,?_⟩
  · have hh := localization_strip d.openU C.compact C.sub d.continuous
      (width_zero d.S) i ho hW
    filter_upwards [hh] with m hm
    intro x hx
    exact hw x (hm ⟨hx.1,hx.2.2.1,hx.2.2.2.trans (by linarith [width_pos d.S i m])⟩)
  · intro x hx
    refine hw x (hW ⟨subset_tsupport _ ?_,hx.2.2⟩)
    change C.χ x ≠ 0
    rw [(C.near x hx.1).eq_of_nhds]
    exact one_ne_zero

variable {i} {c : ChartPoint → ℝ}

theorem Piece.weight_continuous (L : Piece d i) (hc : ContinuousOn c (d.W i)) :
    ContinuousOn (fun x => L.q x * c x) (d.W i) := L.continuous.continuousOn.mul hc

theorem b_sum {n : ℕ} (L : Fin n → Piece d i) (hc : ContinuousOn c (d.W i))
    {m : ℕ} (h : ∀ x ∈ C.K i m, ∑ k, (L k).q x = 1) :
    C.b i m c = ∑ k, C.b i m (fun x => (L k).q x * c x) := by
  unfold b
  rw [← integral_finsetSum _ (fun k _ =>
    C.integrableOn_term i m ((L k).weight_continuous hc))]
  refine setIntegral_congr_fun d.openU.measurableSet fun x _ => ?_
  by_cases hx : x ∈ C.K i m
  · simp only [term,← Finset.mul_sum,← Finset.sum_mul,h x hx,one_mul]
  · simp only [C.term_zero i m _ x hx, Finset.sum_const_zero]

theorem face_sum {n : ℕ} (L : Fin n → Piece d i) (hc : ContinuousOn c (d.W i))
    (h : ∀ x ∈ d.face i, ∑ k, (L k).q x = 1) :
    (∫ x in d.face i, c x ∂d.σ i) =
      ∑ k, ∫ x in d.face i, (L k).q x * c x ∂d.σ i := by
  rw [← integral_finsetSum _ (fun k _ => d.integrable_face i ((L k).weight_continuous hc))]
  refine setIntegral_congr_fun (d.compact_face i).measurableSet fun x hx => ?_
  simp only [← Finset.sum_mul, h x hx, one_mul]

end Curvature.Bel.Cuts.Cutoff
