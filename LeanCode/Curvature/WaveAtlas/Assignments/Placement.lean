import Curvature.WaveAtlas.Assignments.Labels

/-!
# Placement of initial and wave domains in the assigned patch

For `st:fd203-3:charts` and `st:fd203-3:images`, the enlarged
label list may contain two descriptions of the same chart. Use the
original index whenever available. On a translated chart both the
initial and the vacuum margins hold in the old end coordinates.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.WaveAtlas.Assignments

open Harmonic (X)
open Weighted (exterior)
local notation "S" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {r R H : ℝ} {N N₁ : ℕ} {L : Layout Y r R N} {E : Layout Y r H N₁}
    (D : Assignments L E)

theorem ball_cases (k : Index r H N₁) :
    (∃ i : ↥L.representatives, D.patch (some k) = some i ∧ D.center (some k) = 0 ∧
      (L.φ i.val).EqOnSource (E.chart k)) ∨
    (D.patch (some k) = none ∧ R+5*r/2 ≤ ‖D.center (some k)‖ ∧
      (E.chart k).source ⊆ L.Φ.source ∧
      ∀ x ∈ (E.chart k).source, E.chart k x + D.center (some k) = L.Φ x) := by
  by_cases hk : D.Original k
  · obtain ⟨i,hi⟩ := hk
    exact .inl ⟨i,(D.original hi).1,(D.original hi).2,hi⟩
  right
  cases k with
  | inl j =>
    rcases D.enlarged.member j with ⟨i,h⟩|⟨p,hp,he⟩
    · obtain ⟨l,hl⟩ := L.represents i
      exact (hk ⟨l,agree_pair hl h⟩).elim
    obtain ⟨hi,hc⟩ := D.extra_center hk he
    rw [hi,hc]
    refine ⟨rfl,hp,fun _ hx => (he.source_eq.le hx).1,fun x hx => ?_⟩
    change E.φ j x + p.val = L.Φ x
    rw [he.eqOn hx]
    exact sub_add_cancel _ _
  | inr p =>
    obtain ⟨hi,hc⟩ := D.restricted_center p
    rw [hi,hc]
    have hm : R+5*r/2 ≤ ‖p.val‖ := by linarith [D.enlarged.large,L.r_mem.2,p.property]
    refine ⟨rfl,hm,fun _ hx => (D.enlarged.source.le hx.1).1,fun x hx => ?_⟩
    exact (sub_add_cancel _ _).trans (D.enlarged.same hx.1)

theorem shift (k : D.Label) {x : Y} (hx : x ∈ (D.ψ k).source) :
    x ∈ (L.θ (D.patch k)).source ∧ D.ψ k x + D.center k = L.θ (D.patch k) x := by
  cases k with
  | none =>
    exact ⟨(D.enlarged.source.le hx).1,(add_zero _).trans (D.enlarged.same hx)⟩
  | some k =>
    rcases D.ball_cases k with ⟨i,hi,hc,he⟩|⟨hi,_,hs,he⟩
    · rw [hi,hc,add_zero]
      exact ⟨he.source_eq.symm.le hx,(he.eqOn (he.source_eq.symm.le hx)).symm⟩
    · rw [hi]
      exact ⟨hs hx,he _ hx⟩

theorem initial_inside (k : D.Label) {x : X} (hx : x ∈ D.extent k) :
    x + D.center k ∈ Domains.F r R (D.patch k) := by
  cases k with
  | none =>
    change H+6 < ‖x‖ at hx
    change R+r < ‖x+(0:X)‖
    rw [add_zero]
    linarith [D.enlarged.large,L.r_mem.2]
  | some k =>
    change ‖x‖ < 5*r/4 at hx
    rcases D.ball_cases k with ⟨i,hi,hc,_⟩|⟨hi,hc,_⟩
    · rw [hi,hc,add_zero]
      exact hx
    rw [hi]
    change R+r < ‖x + D.center (some k)‖
    have hh := norm_sub_le (x + D.center (some k)) x
    rw [add_sub_cancel_left] at hh
    linarith [L.r_mem.1]

def vacuumRegion : D.Label → Weighted.Region
  | none => exterior (H+6+1)
  | some _ => Weighted.ball (13*r/8)

theorem vacuum_inside (k : D.Label) {x : X} (hx : x ∈ D.vacuumRegion k) :
    x + D.center k ∈ Domains.Ω r R (D.patch k) := by
  cases k with
  | none =>
    change H+6+1 < ‖x‖ at hx
    change R+r/2 < ‖x+(0:X)‖
    rw [add_zero]
    linarith [D.enlarged.large,L.r_mem.2]
  | some k =>
    change ‖x‖ < 13*r/8 at hx
    rcases D.ball_cases k with ⟨i,hi,hc,_⟩|⟨hi,hc,_⟩
    · rw [hi,hc,add_zero]
      exact hx
    rw [hi]
    change R+r/2 < ‖x + D.center (some k)‖
    have hh := norm_sub_le (x + D.center (some k)) x
    rw [add_sub_cancel_left] at hh
    linarith [L.r_mem.1]

theorem domain_sub (k : D.Label) : D.domain k ⊆ L.U (D.patch k) := by
  intro x hx
  have he := D.shift k hx.1
  refine ⟨he.1,?_⟩
  rw [mem_preimage,← he.2]
  exact D.initial_inside k hx.2

theorem domain_eq {i j : Index r H N₁} (he : (E.chart i).EqOnSource (E.chart j)) :
    D.domain (some i) = D.domain (some j) := by
  rw [domain,domain,extent,extent,ball_eq,ψ,ψ]
  exact Layout.inner_eq_of_agree he _

theorem chart_atlas [IsManifold S ∞ Y] (k : D.Label) :
    D.ψ k ∈ maximalAtlas S ∞ Y := by
  cases k with
  | none => exact E.end_atlas
  | some i => exact E.chart_atlas i

end Curvature.WaveAtlas.Assignments
