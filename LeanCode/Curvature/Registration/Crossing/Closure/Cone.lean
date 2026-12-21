import Curvature.Registration.Crossing.Closure.Tensor

/-!
# Closing the strict time orientation and causal speed estimate

Use constant chart components for strict timelike tests. After passing
to a limit the target pairing cannot vanish, by pulling the reference
unit normal back to the physical tangent space. Null vectors are
approximated there by adding a positive multiple of the physical normal.

See `sc:registration:crossing-cap`.
-/

open Filter Module Set IsManifold Manifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf Model)

local notation "S" => 𝓘(ℝ,X)
local notation "B" => 𝓘(ℝ,Einstein.X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {Y : M → Einstein.X}
    {L : ∀ p : M, TangentSpace I p →L[ℝ] Einstein.X}
    {G : Einstein.X → Chart.Form Einstein.X} {N₀ : Einstein.X → Einstein.X}
    {U₁ Q : Set Einstein.X} {p a : M} {Γ C : ℝ} {D : Set M}

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [IsManifold S ∞ N]
    {F : ℝ × N → M} {b T : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Physical I g J t F b T γ)

namespace ClosedData

include h

theorem field_timelike {v : TangentSpace I p} (hv : Timelike g v)
    (ht : 0 < mvfderiv I t p v) :
    ∀ᶠ q in 𝓝 p, Timelike g (field I v q) ∧ 0 < mvfderiv I t q (field I v q) := by
  have hc := (h.space.slab.constant_field_dt p (chartD I p p v)).continuousAt
    (extChartAt_source_mem_nhds (I := I) p)
  refine ((field_pair h.space.slab.metric.toSmoothMetric v v).eventually_lt
    (continuousAt_const (y := 0)) ?_).and ((continuousAt_const (y := 0)).eventually_lt hc ?_)
  · rwa [field_self]
  · rwa [field_self]

theorem close_orientation (hY : ContMDiff I B ∞ Y)
    (hG : ContinuousWithinAt (G ∘ Y) D p) (hN : ContinuousWithinAt (N₀ ∘ Y) D p)
    (hu : G (Y p) (N₀ (Y p)) (N₀ (Y p)) = -1)
    (hm : ∀ v w, g p v w = G (Y p) (mvfderiv I Y p v) (mvfderiv I Y p w))
    (hi : (mvfderiv I Y p).IsInvertible)
    (hD : ∀ q ∈ D, R1At I g t Y G N₀ U₁ q) (hp : p ∈ closure D)
    {v : TangentSpace I p} (hv : Timelike g v) (ht : 0 < mvfderiv I t p v) :
    G (Y p) (N₀ (Y p)) (mvfderiv I Y p v) < 0 := by
  letI := mem_closure_iff_nhdsWithin_neBot.mp hp
  have hc := (hG.clm_apply hN).clm_apply (field_derivative hY v).continuousWithinAt
  have hn := le_of_tendsto hc.tendsto (b := 0) (by
    filter_upwards [self_mem_nhdsWithin,
      (field_timelike h hv ht).filter_mono nhdsWithin_le_nhds] with q hq hq'
    exact ((hD q hq).future _ hq').2.le)
  simp only [Function.comp_apply,field_self] at hn
  apply lt_of_le_of_ne hn
  intro he
  obtain ⟨w,hw⟩ := hi.surjective (N₀ (Y p))
  have hw' : g p w w = -1 := by rw [hm,hw,hu]
  have hv' : v ≠ 0 := fun h0 => by rw [h0,map_zero] at ht; exact lt_irrefl _ ht
  have hpos := h.space.slab.metric.observer_positive hw' hv'
  rw [Observer.form_apply] at hpos
  change 0 < g p v v + 2 * g p v w * g p v w at hpos
  have he' : g p v w = 0 := by rw [h.space.slab.metric.symm,hm,hw,he]
  rw [he',mul_zero,add_zero] at hpos
  exact hpos.not_ge (le_of_lt hv)

theorem close_speed_strict (hY : ContMDiff I B ∞ Y)
    (hD : ∀ q ∈ D, ∀ v : TangentSpace I q, Causal.Future I g (normal I g t) q v →
      ‖mvfderiv I (spatial Y) q v‖ ≤ C * mvfderiv I t q v)
    (hp : p ∈ closure D) {v : TangentSpace I p} (hv : Timelike g v)
    (ht : 0 < mvfderiv I t p v) :
    ‖mvfderiv I (spatial Y) p v‖ ≤ C * mvfderiv I t p v := by
  letI := mem_closure_iff_nhdsWithin_neBot.mp hp
  have hc : ContinuousAt (fun q => C * mvfderiv I t q (field I v q)) p :=
    continuousAt_const.mul ((h.space.slab.constant_field_dt p (chartD I p p v)).continuousAt
      (extChartAt_source_mem_nhds (I := I) p))
  have hs := (field_derivative (spatial_smooth hY) v).norm
  have he := le_of_tendsto_of_tendsto ((hs.continuousWithinAt (s := D)).tendsto)
    hc.continuousWithinAt.tendsto (by
      filter_upwards [self_mem_nhdsWithin,
        (field_timelike h hv ht).filter_mono nhdsWithin_le_nhds] with q hq hq'
      apply hD q hq
      refine (h.causal_iff _ _).mpr ⟨?_,le_of_lt hq'.1,hq'.2⟩
      intro he
      have hh := hq'.2
      rw [he,map_zero] at hh
      exact lt_irrefl _ hh)
  simpa only [field_self] using he

theorem close_speed (hY : ContMDiff I B ∞ Y)
    (hD : ∀ q ∈ D, ∀ v : TangentSpace I q, Causal.Future I g (normal I g t) q v →
      ‖mvfderiv I (spatial Y) q v‖ ≤ C * mvfderiv I t q v)
    (hp : p ∈ closure D) (v : TangentSpace I p) (hv : Causal.Future I g (normal I g t) p v) :
    ‖mvfderiv I (spatial Y) p v‖ ≤ C * mvfderiv I t p v := by
  let n := normal I g t p
  let w := fun r : ℝ => v + r • n
  have hw : Continuous w := continuous_const.add (continuous_id.smul continuous_const)
  have hc : Continuous (fun r => ‖mvfderiv I (spatial Y) p (w r)‖) :=
    ((mvfderiv I (spatial Y) p).continuous.comp hw).norm
  have hd : Continuous (fun r => C * mvfderiv I t p (w r)) :=
    continuous_const.mul ((mvfderiv I t p).continuous.comp hw)
  have hle (r : ℝ) (hr : 0 < r) : ‖mvfderiv I (spatial Y) p (w r)‖ ≤ C * mvfderiv I t p (w r) := by
    have hu : g p n n = -1 := h.space.slab.unit p
    have hn : g p n v < 0 := hv.directed
    have ht : g p n (w r) < 0 := by
      rw [show w r = v + r • n from rfl,map_add,map_smul,smul_eq_mul,hu]
      linarith
    have hh : Timelike g (w r) := by
      change g p (v + r • n) (w r) < 0
      rw [map_add (g p),add_apply,map_smul (g p),smul_apply,smul_eq_mul]
      refine add_neg_of_nonpos_of_neg ?_ (mul_neg_of_pos_of_neg hr ht)
      change g p v (v + r • n) ≤ 0
      rw [map_add,map_smul,smul_eq_mul,h.space.slab.metric.symm p v n]
      exact add_nonpos hv.causal (mul_neg_of_pos_of_neg hr hn).le
    exact close_speed_strict h hY hD hp hh (by
      rw [h.clock_normal]
      exact div_pos (neg_pos.mpr ht) (h.space.slab.lapse_pos p))
  have hs := le_of_tendsto_of_tendsto
    ((hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto)
    hd.continuousWithinAt.tendsto (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact hle r hr)
  simpa only [w,zero_smul,add_zero] using hs

end ClosedData
end Curvature.Registration
