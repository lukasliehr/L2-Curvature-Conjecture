import Curvature.Harmonic.FixedChart.Limit
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# One pair of weak derivative arrays on the full harmonic ball

For `sc:harmonic:strong-fixed-chart`, test separation identifies the
first and second derivative limits on each intersection. A countable
family of rational radii suffices to choose representatives. Every
compactly supported test is supported in one strictly smaller ball.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology Matrix.Norms.Frobenius Distributions
noncomputable section

namespace Curvature.Harmonic.FixedChart
open Sobolev Extension.Ball.Density RicciCoordinates
open Sobolev.Ball (region)
open Weighted (LocalL2)

variable {c : Point} {r s ρ : ℝ} {g : ℕ → MetricField} {u : MetricField}
    {P P' : Point → Grad} {T T' : Point → Hess}

private abbrev Radii (ρ : ℝ) := {q : ℚ // 0 < (q:ℝ) ∧ (q:ℝ) < ρ}

private theorem cover (hρ : 0 < ρ) {x : Point} (hx : x ∈ ball c ρ) :
    ∃ q : Radii ρ, x ∈ ball c (q.val : ℝ) := by
  obtain ⟨q,hq,hqρ⟩ := exists_rat_btwn (max_lt hρ (mem_ball.mp hx))
  obtain ⟨hq₀,hxq⟩ := max_lt_iff.mp hq
  exact ⟨⟨q,hq₀,hqρ⟩,mem_ball.mpr hxq⟩

/-- Countable exhaustion transfers the a.e. equations to the full open ball. -/
theorem ae_ball {p : Point → Prop} (hρ : 0 < ρ)
    (h : ∀ r, 0 < r → r < ρ → ∀ᵐ x ∂measure c r, p x) :
    ∀ᵐ x ∂measure c ρ, p x := by
  have he (q : Radii ρ) : ∀ᵐ x ∂volume, x ∈ ball c (q.val : ℝ) → p x :=
    (ae_restrict_iff' measurableSet_ball).mp (h _ q.property.1 q.property.2)
  apply (ae_restrict_iff' measurableSet_ball).mpr
  filter_upwards [ae_all_iff.mpr he] with x hx hx'
  obtain ⟨q,hq⟩ := cover hρ hx'
  exact hx q hq

private theorem JetLimit.overlap (h : JetLimit c r g u P T) (h' : JetLimit c s g u P' T') :
    ∀ᵐ x ∂volume, x ∈ ball c r → x ∈ ball c s → P x = P' x ∧ T x = T' x := by
  let W := region c r ⊓ region c s
  have hs : W ≤ region c r := inf_le_left
  have ht : W ≤ region c s := inf_le_right
  have hp (i) := ((h.jets.weak₁ i).restrict hs).unique ((h'.jets.weak₁ i).restrict ht)
  have hh (i j) := ((h.jets.weak₂ i j).restrict hs).unique ((h'.jets.weak₂ i j).restrict ht)
  have he : ∀ᵐ x ∂volume.restrict (W : Set Point), P x = P' x ∧ T x = T' x := by
    filter_upwards [ae_all_iff.mpr hp,ae_all_iff.mpr fun i => ae_all_iff.mpr (hh i)]
      with x hx hx'
    exact ⟨PiLp.ext hx,PiLp.ext fun i => PiLp.ext (hx' i)⟩
  exact ((ae_restrict_iff' W.isOpen.measurableSet).mp he).mono fun _ hx hr hs => hx ⟨hr,hs⟩

private theorem local_square {v : MetricField} (hρ : 0 < ρ)
    (h : ∀ r, 0 < r → r < ρ → LocalL2 (region c r) v) : LocalL2 (region c ρ) v := by
  intro K hK hk
  obtain ⟨r,⟨hr,hrρ⟩,hKr⟩ := exists_pos_lt_subset_ball hρ hk.isClosed
    (show K ⊆ ball c ρ from hK)
  exact h r hr hrρ K hKr hk

private theorem weak_on_ball {v : MetricField} {vs : List Point} (hρ : 0 < ρ)
    (hu : LocalL2 (region c ρ) u) (hv : LocalL2 (region c ρ) v)
    (h : ∀ r, 0 < r → r < ρ → HasWeakDeriv volume (region c r) vs u v) :
    HasWeakDeriv volume (region c ρ) vs u v := by
  refine ⟨hu.locallyIntegrable,hv.locallyIntegrable,fun φ => ?_⟩
  obtain ⟨r,⟨hr,hrρ⟩,hs⟩ := exists_pos_lt_subset_ball hρ (isClosed_tsupport φ)
    (show tsupport φ ⊆ ball c ρ from φ.tsupport_subset)
  let ψ : 𝓓(region c r,ℝ) := ⟨φ,φ.contDiff,φ.hasCompactSupport,hs⟩
  have he := (h r hr hrρ).equation ψ
  rw [← directional_testD] at he ⊢
  exact he

private theorem jets_on_ball (hρ : 0 < ρ)
    (h : ∀ r, 0 < r → r < ρ → JetLimit c r g u P T) :
    OrderedJets (region c ρ) u (fun x i => P x i) (fun x i j => T x i j) := by
  have hu := local_square hρ (fun r hr hrρ => (h r hr hrρ).jets.value)
  have hp (i) := local_square hρ (fun r hr hrρ => (h r hr hrρ).jets.first i)
  have ht (i j) := local_square hρ (fun r hr hrρ => (h r hr hrρ).jets.second i j)
  exact ⟨hu,hp,ht,fun i => weak_on_ball hρ hu (hp i) fun r hr hrρ =>
    (h r hr hrρ).jets.weak₁ i,fun i j => weak_on_ball hρ hu (ht i j) fun r hr hrρ =>
      (h r hr hrρ).jets.weak₂ i j⟩

private theorem JetLimit.congr (h : JetLimit c r g u P T)
    (he : ∀ᵐ x ∂measure c r, P x = P' x ∧ T x = T' x) : JetLimit c r g u P' T' := by
  have hp (i : Fin 3) : (fun x => P x i) =ᵐ[measure c r] fun x => P' x i :=
    he.mono fun _ hx => congrArg (fun v => v i) hx.1
  have ht (i j : Fin 3) : (fun x => T x i j) =ᵐ[measure c r] fun x => T' x i j :=
    he.mono fun _ hx => congrArg (fun v => v i j) hx.2
  exact ⟨⟨h.jets.value,fun i => (h.jets.first i).congr (hp i),
    fun i j => (h.jets.second i j).congr (ht i j),
    fun i => (h.jets.weak₁ i).congr EventuallyEq.rfl (hp i),
    fun i j => (h.jets.weak₂ i j).congr EventuallyEq.rfl (ht i j)⟩,
    h.first.congr (he.mono fun _ hx => hx.1),h.second.congr (he.mono fun _ hx => hx.2)⟩

/-- The L² limits on smaller balls can be represented by the same two
arrays on the entire domain. The convergence holds for all interior
radii, including those outside the countable family used for gluing. -/
theorem jet_limit (hρ : 0 < ρ)
    (hd : ∀ r, 0 < r → r < ρ → BoundedH₂ c r g)
    (hu : ∀ r, 0 < r → r < ρ → Strong (measure c r) 2 g u)
    (hp : ∀ r, 0 < r → r < ρ → CauchyIn (measure c r) 2 (fun n => D₁ (g n)))
    (ht : ∀ r, 0 < r → r < ρ → CauchyIn (measure c r) 2 (fun n => D₂ (g n))) :
    ∃ (P : Point → Grad) (T : Point → Hess),
      OrderedJets (region c ρ) u (fun x i => P x i) (fun x i j => T x i j) ∧
        ∀ r, 0 < r → r < ρ → JetLimit c r g u P T := by
  classical
  have hl (r) (hr : 0 < r) (hrρ : r < ρ) :=
    local_jet_limit (hd r hr hrρ) (hu r hr hrρ) (hp r hr hrρ) (ht r hr hrρ)
  choose F H hFH using fun q : Radii ρ => hl _ q.property.1 q.property.2
  let w : Point → Grad × Hess := fun x => if hx : x ∈ ball c ρ then
    let q := (cover hρ hx).choose
    (F q x,H q x)
    else 0
  have hw (r) (hr : 0 < r) (hrρ : r < ρ) :
      JetLimit c r g u (fun x => (w x).1) (fun x => (w x).2) := by
    obtain ⟨P,T,h⟩ := hl r hr hrρ
    refine h.congr ((ae_restrict_iff' measurableSet_ball).mpr ?_)
    filter_upwards [ae_all_iff.mpr fun q => h.overlap (hFH q)] with x he hx
    have hx' := ball_subset_ball hrρ.le hx
    simp only [w,dif_pos hx']
    exact he _ hx (cover hρ hx').choose_spec
  exact ⟨_,_,jets_on_ball hρ hw,hw⟩

end Curvature.Harmonic.FixedChart
