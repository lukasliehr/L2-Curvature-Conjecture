import Curvature.Bel.Cuts.FaceLimits.Substitution
import Curvature.Bel.Cuts.FaceDensity.Natural

/-!
# The limit on one localized face

For `st:fd021-1:face-limits`, the limiting closed set in the slice
chart is the preimage of the actual face. Pulling back a null overlap
is justified by strict positivity of the original face density. No
overlap assumption enters the upper bound for an unselected face.
-/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace Curvature.Bel.Cuts.Cutoff.Piece

variable {ι : Type*} [Fintype ι] {d : Data ι} {i : ι} (L : Piece d i)
    (C : Cutoff d) {c : ChartPoint → ℝ}

def region : Set ChartSpace := ChartLimit.Z L.P.e.source L.functions i

theorem mem_region {y : ChartSpace} :
    y ∈ L.region ↔ y ∈ L.P.Y ∧ L.P.X y ∈ d.face i := by
  constructor
  · rintro ⟨hy,h⟩
    have hm : y ∈ L.P.Y := (L.P.source.le hy).2
    have hz : L.P.X y ∈ d.Z i := L.P.X_level hm
    refine ⟨hm,⟨hz.1,fun j => ?_⟩,hz⟩
    by_cases he : j = i
    · subst j
      exact hz.2.ge
    · exact h j he
  · rintro ⟨hy,h⟩
    exact ⟨L.P.zero_mem hy,fun j _ => h.1.2 j⟩

theorem region_measurable : MeasurableSet L.region :=
  ChartLimit.measurable_Z i L.P.e.open_source (fun j _ => L.functions_continuous j)

theorem region_null {j : ι} (h : d.σ i (d.face i ∩ d.face j) = 0) :
    volume {y ∈ L.region | L.functions j (0,y) = 0} = 0 := by
  refine measure_mono_null ?_ (Data.face_pullback_null L.P h)
  rintro y ⟨hy,hj⟩
  obtain ⟨he,hf⟩ := L.mem_region.mp hy
  exact ⟨he,hf,hf.1,hf.1.1,hj⟩

theorem boundary_integral (hc : ContinuousOn c (d.W i)) :
    (∫ y in L.region, L.amplitude C c (0,y)) =
      ∫ x in d.face i, L.q x * c x ∂d.σ i := by
  let F := (d.face i).indicator (fun x => L.q x * c x)
  have hm := (d.compact_face i).measurableSet
  have hf : Integrable F (d.σ i) := (d.integrable_face i (L.weight_continuous hc)).integrable_indicator hm
  have hout (x) (hx : x ∉ L.P.e.target) : F x = 0 := by
    have hq := image_eq_zero_of_notMem_tsupport (show x ∉ tsupport L.q from fun h => hx (L.support h))
    by_cases h : x ∈ d.face i <;> simp [F,h,hq]
  have he := (Data.face_integral L.P hf.integrableOn).2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout] at he
  have he' : (∫ x, F x ∂d.σ i) = ∫ x in d.face i, L.q x * c x ∂d.σ i :=
    integral_indicator hm
  rw [← he',he]
  have hs : L.region ⊆ L.P.Y := fun _ h => (L.mem_region.mp h).1
  rw [← Measure.restrict_restrict_of_subset hs (μ := volume),
    ← integral_indicator L.region_measurable]
  refine setIntegral_congr_fun L.P.openY.measurableSet fun y hy => ?_
  unfold F
  by_cases h : L.P.X y ∈ d.face i
  · rw [indicator_of_mem (L.mem_region.mpr ⟨hy,h⟩), indicator_of_mem h, L.P.density_eq]
    change L.q (L.P.X y) * C.χ (L.P.X y) * c (L.P.X y) * _ = _
    rw [(C.near _ h.1).eq_of_nhds,mul_one,mul_comm]
  · rw [indicator_of_notMem (show y ∉ L.region from fun hy' => h (L.mem_region.mp hy').2),
      indicator_of_notMem h,mul_zero]

/-- At every width the auxiliary term bounds the given strip integral,
and on selected faces the two terms agree exactly. -/
theorem local_limit (hc : ContinuousOn c (d.W i))
    (hpos : i ∉ d.S → ∀ x ∈ d.W i, 0 ≤ c x)
    (hn : i ∈ d.S → ∀ j ∈ d.S, i ≠ j → d.σ i (d.face i ∩ d.face j) = 0) :
    ∃ T : ℕ → ℝ, (∀ m, C.b i m (fun x => L.q x * c x) ≤ T m) ∧
      Tendsto T atTop (𝓝 (∫ x in d.face i, L.q x * c x ∂d.σ i)) ∧
      (i ∈ d.S → ∀ m, T m = C.b i m (fun x => L.q x * c x)) := by
  classical
  obtain ⟨T,ht,hl,he⟩ := ChartLimit.chart_limit C.profile d.S i L.P.e.open_source
    (L.amplitude_continuous C hc) L.compactSet_compact L.compactSet_sub (L.amplitude_zero C c)
    (fun j _ => L.functions_continuous j) (fun j _ => L.functions_differentiable j)
    (fun hi => L.amplitude_nonneg C (hpos hi))
    (fun hi j hj hji => L.region_null (hn hi j hj (Ne.symm hji)))
  refine ⟨T,fun m => ?_,?_,fun hi m => ?_⟩
  · rw [L.substitution C hc m]
    exact ht m
  · rw [← L.boundary_integral C hc]
    exact hl
  · rw [L.substitution C hc m]
    exact he hi m

end Curvature.Bel.Cuts.Cutoff.Piece
