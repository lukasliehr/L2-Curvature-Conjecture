import Curvature.Wave.Normal.ConeWave

/-!
# Comparison of two waves on a relative cone

Proposition `st:restart:completed-wave:cones`. The existence part is `compact_wave`. For the
uniqueness the time `q = ε(t-s)` is used on the cone. The difference of two continuous local `L²`
slice fields is such a field and represents the difference of the distributions, so equal sources
and equal traces of the position and the time derivative at `q = 0` give equal fields on all slices
by the weak comparison on a cone.
-/

open Filter Matrix MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal LineDeriv Topology
noncomputable section

namespace Curvature.Wave.Normal

open Restart.Completed (mulTest mulTest_apply mulDist mulDist_apply)

namespace ConeField

variable {d : ℕ} {l R c : ℝ} {x₀ : Eucl d} {V : Type*} [NormedAddCommGroup V]

/-- The difference of two fields. -/
def sub (u v : ConeField l R c x₀ V) : ConeField l R c x₀ V where
  slice q := u.slice q - v.slice q
  locally_sq q _ hK h := ((u.locally_sq q hK h).sub (v.locally_sq q hK h)).ae_eq
    (EventuallyEq.symm (ae_mono (Measure.restrict_mono_set _ h) (AEEqFun.coeFn_sub _ _)))
  continuous_sq a b y r h q₀ hq₀ := by
    have hh := (u.continuous_sq a b y r h q₀ hq₀).add (v.continuous_sq a b y r h q₀ hq₀)
    rw [add_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hm {p : Icc 0 l} (hp : p ∈ Icc a b) := ae_mono (Measure.restrict_mono_set volume
      (ball_subset_closedBall.trans (h p hp))) (AEEqFun.coeFn_sub (u.slice p) (v.slice p))
    refine (eLpNorm_congr_ae (g := (⇑(u.slice q) - ⇑(u.slice q₀)) -
      (⇑(v.slice q) - ⇑(v.slice q₀))) ?_).trans_le (eLpNorm_sub_le
        ((u.memLp_ball h hq).1.sub (u.memLp_ball h hq₀).1)
        ((v.memLp_ball h hq).1.sub (v.memLp_ball h hq₀).1) one_le_two)
    filter_upwards [hm hq,hm hq₀] with x h₁ h₂
    simp only [Pi.sub_apply,h₁,h₂]
    abel

theorem sub_eq_zero_iff {u v : ConeField l R c x₀ V} {q : Icc 0 l} :
    (u.sub v).slice q = 0 ↔ u.slice q = v.slice q := sub_eq_zero

variable [NormedSpace ℝ V]

/-- The slice pairings with a test are absolutely convergent. -/
theorem integrable_pairing (u : ConeField l R c x₀ V) (ψ : 𝓓(coneInterior l R c x₀, ℝ)) {q : ℝ}
    (hq : q ∈ Icc 0 l) : IntegrableOn (fun x => ψ (q,x) • u.rep q x) (coneSlice l R c x₀ q) := by
  let K : Set (Eucl d) := (fun x => ((q,x) : Point d)) ⁻¹' tsupport ψ
  have he : Topology.IsClosedEmbedding fun x : Eucl d => ((q,x) : Point d) :=
    ⟨isEmbedding_prodMkRight q,by
      have h : range (fun x : Eucl d => ((q,x) : Point d)) = Prod.fst ⁻¹' {q} := by
        ext p
        exact ⟨fun ⟨x,hx⟩ => hx ▸ rfl,fun hp => ⟨p.2,Prod.ext (Eq.symm hp) rfl⟩⟩
      rw [h]
      exact isClosed_singleton.preimage continuous_fst⟩
  have hK : IsCompact K := he.isCompact_preimage ψ.hasCompactSupport.isCompact
  have hKO : K ⊆ coneSlice l R c x₀ q := fun x hx => (ψ.tsupport_subset hx).1
  have hm : MemLp (u.rep q) 2 (volume.restrict K) := by
    rw [u.rep_eq hq]
    exact u.locally_sq ⟨q,hq⟩ hK hKO
  have hf : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  have hi : IntegrableOn (fun x => ψ (q,x) • u.rep q x) K := by
    obtain ⟨C,hC⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.contDiff.continuous
    refine (hm.integrable one_le_two).bdd_smul C ?_ (.of_forall fun x => hC (q,x))
    exact (ψ.contDiff.continuous.comp he.continuous).aestronglyMeasurable
  refine hi.of_forall_sdiff_eq_zero (coneSlice_open q).measurableSet fun x hx => ?_
  rw [image_eq_zero_of_notMem_tsupport hx.2,zero_smul]

theorem Represents.congr {u : ConeField l R c x₀ V} {S T : 𝓓'(coneInterior l R c x₀, V)}
    (hu : u.Represents S) (h : S = T) : u.Represents T := h ▸ hu

theorem Represents.sub {u v : ConeField l R c x₀ V} {S T : 𝓓'(coneInterior l R c x₀, V)}
    (hu : u.Represents S) (hv : v.Represents T) : (u.sub v).Represents (S - T) := by
  intro ψ
  have hp : ∀ q ∈ Ioo 0 l, (u.sub v).pairing ψ q = u.pairing ψ q - v.pairing ψ q := by
    intro q hq
    have hq' := Ioo_subset_Icc_self hq
    rw [pairing,pairing,pairing,← integral_sub (u.integrable_pairing ψ hq')
      (v.integrable_pairing ψ hq')]
    refine integral_congr_ae ?_
    rw [(u.sub v).rep_eq hq',u.rep_eq hq',v.rep_eq hq']
    filter_upwards [AEEqFun.coeFn_sub (u.slice ⟨q,hq'⟩) (v.slice ⟨q,hq'⟩)] with x hx
    exact (congrArg (ψ (q,x) • ·) hx).trans (smul_sub _ _ _)
  refine ⟨((hu ψ).1.sub (hv ψ).1).congr_fun (fun q hq => (hp q hq).symm) measurableSet_Ioo,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo hp,integral_sub (hu ψ).1 (hv ψ).1,← (hu ψ).2,
    ← (hv ψ).2]
  rfl

end ConeField

namespace NormalMetric

section Linear

variable {a b Λ : ℝ} (N : NormalMetric a b Λ) {O : Opens (Point 3)}
  (hO : (O : Set (Point 3)) ⊆ Ioo a b ×ˢ univ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The wave operator through its transpose. -/
theorem box_apply (T : 𝓓'(O, F)) (φ : 𝓓(O, ℝ)) :
    N.box hO T φ = T (N.flowTest hO (mulTest (N.metricOn hO).smooth_inv_density φ)) :=
  N.divergence_apply hO T _

theorem box_sub (S T : 𝓓'(O, F)) : N.box hO (S - T) = N.box hO S - N.box hO T := by
  ext φ
  change N.box hO (S - T) φ = N.box hO S φ - N.box hO T φ
  simp only [box_apply]
  rfl

/-- Equality of the sources is equality of the pairings with the transpose `ρ□` on tests. -/
theorem box_eq_iff (S T : 𝓓'(O, F)) :
    N.box hO S = N.box hO T ↔ ∀ φ, S (N.flowTest hO φ) = T (N.flowTest hO φ) := by
  constructor
  · intro h φ
    rw [← N.divergence_apply hO,← N.divergence_apply hO,← MetricOn.density_box,
      ← MetricOn.density_box]
    exact congrArg (fun U : 𝓓'(O, F) => mulDist (N.metricOn hO).smooth_density U φ) h
  · intro h
    ext φ
    rw [box_apply,box_apply,h]

end Linear

variable {a b s ε l R c Λ : ℝ} (N : NormalMetric a b Λ) {x₀ : Eucl 3}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The uniqueness in `st:restart:completed-wave:cones`, in the time `q = ε(t-s)` from the time s.
The fields of the position, of `∂_q` and of the spatial partials are arbitrary continuous local
`L²` slice fields representing these distributions. -/
theorem cones_unique (h : TimeMap 0 l a b s ε) (hc : 0 < c)
    (hs : ∀ p ∈ cone l R c x₀, ∀ w : Eucl 3, ‖w‖ = 1 →
      N.n (tau s ε p) * √(w.ofLp ⬝ᵥ (N.g (tau s ε p))⁻¹ *ᵥ w.ofLp) ≤ c)
    {T₁ T₂ : 𝓓'(coneInterior l R c x₀, V)}
    (hT : (N.pull h).box interior_sub T₁ = (N.pull h).box interior_sub T₂)
    {u₁ u₂ q₁ q₂ : ConeField l R c x₀ V} {X₁ X₂ : Fin 3 → ConeField l R c x₀ V}
    (hu₁ : u₁.Represents T₁) (hu₂ : u₂.Represents T₂)
    (hq₁ : q₁.Represents (∂_{direction (d := 3) 0} T₁ : 𝓓'(coneInterior l R c x₀, V)))
    (hq₂ : q₂.Represents (∂_{direction (d := 3) 0} T₂ : 𝓓'(coneInterior l R c x₀, V)))
    (hX₁ : ∀ i, (X₁ i).Represents
      (∂_{direction (d := 3) i.succ} T₁ : 𝓓'(coneInterior l R c x₀, V)))
    (hX₂ : ∀ i, (X₂ i).Represents
      (∂_{direction (d := 3) i.succ} T₂ : 𝓓'(coneInterior l R c x₀, V)))
    (hu : u₁.slice ⟨0,le_rfl,h.lt.le⟩ = u₂.slice ⟨0,le_rfl,h.lt.le⟩)
    (hq : q₁.slice ⟨0,le_rfl,h.lt.le⟩ = q₂.slice ⟨0,le_rfl,h.lt.le⟩) :
    T₁ = T₂ ∧ ∀ t, u₁.slice t = u₂.slice t ∧ q₁.slice t = q₂.slice t ∧
      ∀ i, (X₁ i).slice t = (X₂ i).slice t := by
  have hd (v : Point 3) : (∂_{v} (T₁ - T₂) : 𝓓'(coneInterior l R c x₀, V)) =
      (∂_{v} T₁ : 𝓓'(coneInterior l R c x₀, V)) - ∂_{v} T₂ := by
    ext φ
    rw [Distribution.lineDerivOp_apply_apply]
    change T₁ _ - T₂ _ = (∂_{v} T₁ : 𝓓'(coneInterior l R c x₀, V)) φ -
      (∂_{v} T₂ : 𝓓'(coneInterior l R c x₀, V)) φ
    rw [Distribution.lineDerivOp_apply_apply,Distribution.lineDerivOp_apply_apply]
  obtain ⟨h₀,h₁⟩ := (N.pull h).cone_wave hc hs (T := T₁ - T₂)
    ((box_sub _ _ _ _).trans (sub_eq_zero.mpr hT)) (hu₁.sub hu₂)
    ((hq₁.sub hq₂).congr (hd _).symm) (sub_eq_zero.mpr hu) (sub_eq_zero.mpr hq)
    (X := fun i => (X₁ i).sub (X₂ i)) fun i => ((hX₁ i).sub (hX₂ i)).congr (hd _).symm
  exact ⟨sub_eq_zero.mp h₀,fun t => ⟨sub_eq_zero.mp (h₁ t).1,sub_eq_zero.mp (h₁ t).2.1,
    fun i => sub_eq_zero.mp ((h₁ t).2.2 i)⟩⟩

end NormalMetric
end Curvature.Wave.Normal
