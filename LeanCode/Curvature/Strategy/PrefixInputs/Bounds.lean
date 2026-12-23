import Curvature.Strategy.Framed.Slab
import Curvature.Strategy.PrefixInputs.Flux

/-!
# The bounds (B1)-(B4) of a selected datum

For `st:fd152-4:prefix-inputs`. The numerical bounds of the reference bootstrap at the end time are
the provisional bounds with `m = Mε` for the framed product in the original labels, with the flux on
all levels of the two signed phases and all windows `[r,S]`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy

open Angular (Sphere)
open Provisional (Choices)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A₄" => 𝓡∂ 4

universe u

namespace Phases

variable {S : Slab.{u}} (P : Phases S)
    (Ψ : Harmonic.X ≃ₘ^∞⟮𝓘(ℝ,Harmonic.X),𝓘(ℝ,Harmonic.X)⟯ S.Leaf S.zero) {r : ℝ}
    (hr : r ∈ Ioc 0 S.τ)

/-- The flux of a prefix over every window is at most the second quantity of the fixed-phase
convention. -/
theorem flux_le_quantity (σ : Optical.NormalData.Sign) (θ : Sphere) (c : ℝ) {ρ : ℝ}
    (hρ : ρ ∈ Ico 0 r) :
    ((P.inLabels Ψ).cut hr).flux σ θ c ρ ≤ S.Φ P.fixed .b2 hr.1 hr.2 := by
  rw [P.prefix_curvature Ψ hr σ θ c ρ]
  exact le_iSup_of_le σ (le_iSup_of_le θ (le_iSup_of_le c (le_iSup₂_of_le ρ hρ le_rfl)))

end Phases

namespace Slab

variable (S : Slab.{u})
    (Ψ : Harmonic.X ≃ₘ^∞⟮𝓘(ℝ,Harmonic.X),𝓘(ℝ,Harmonic.X)⟯ S.Leaf S.zero)

private theorem framed_pairs₀ (a : Pair) {y : Bel.ChartPoint} (hy : y ∈ Optical.Lapse.slab S.τ) :
    (S.framed Ψ).pairs₀ a y = S.A₀ a (S.coords Ψ y) := S.framed_conn Ψ hy _ _ _

private theorem framed_dt {φ : S.M → ℝ} (hφ : SmoothScalar A₄ φ) {f : Bel.ChartPoint → ℝ}
    (hf : ∀ y ∈ Optical.Lapse.slab S.τ, f y = φ (S.coords Ψ y)) {z : Bel.ChartPoint}
    (hz : z ∈ Optical.Lapse.slab S.τ) :
    fderivWithin ℝ f (Optical.Lapse.slab S.τ) z ((S.framed Ψ).T z) = S.d 0 φ (S.coords Ψ z) := by
  have h := S.framed_D Ψ hφ hf hz 0
  have he : (S.framed Ψ).e 0 z = (S.framed Ψ).T z := (S.framed Ψ).adapted z hz
  rw [he] at h
  exact h

/-- The second spatial derivatives of the temporal connection in the labels. -/
theorem framed_temporal_second (p q : ℝ≥0∞) :
    (S.framed Ψ).mixed p q ((S.framed Ψ).d ((S.framed Ψ).d (S.framed Ψ).pairs₀)) =
      S.mixed (Ioo 0 S.τ) p q (S.len (S.grad (S.grad S.A₀))) := by
  refine S.framed_mixed Ψ (fun a z hz => ?_) p q
  refine S.framed_D Ψ (grad_smooth S.A₀_smooth a.2) (fun y hy => ?_) hz a.1.succ
  exact S.framed_D Ψ (S.A₀_smooth a.2.2) (fun x hx => S.framed_pairs₀ Ψ _ hx) hy a.2.1.succ

/-- The normal derivative of the temporal connection in the labels. -/
theorem framed_temporal_time (p q : ℝ≥0∞) :
    (S.framed Ψ).mixed p q ((S.framed Ψ).dt (S.framed Ψ).pairs₀) =
      S.mixed (Ioo 0 S.τ) p q (S.len (S.time S.A₀)) :=
  S.framed_mixed Ψ (fun a _ hz =>
    S.framed_dt Ψ (S.A₀_smooth a) (fun _ hx => S.framed_pairs₀ Ψ _ hx) hz) p q

/-- The spatial derivatives of the normal derivative of the temporal connection in the labels. -/
theorem framed_temporal_mixed (p q : ℝ≥0∞) :
    (S.framed Ψ).mixed p q ((S.framed Ψ).d ((S.framed Ψ).dt (S.framed Ψ).pairs₀)) =
      S.mixed (Ioo 0 S.τ) p q (S.len (S.grad (S.time S.A₀))) := by
  refine S.framed_mixed Ψ (fun a z hz => ?_) p q
  refine S.framed_D Ψ (time_smooth S.A₀_smooth a.2) (fun y hy => ?_) hz a.1.succ
  exact S.framed_dt Ψ (S.A₀_smooth a.2) (fun x hx => S.framed_pairs₀ Ψ _ hx) hy

variable {S} in
/-- (B4) at the end time in the labels. -/
theorem framed_b4 {𝒯 : S.Convention} {m : ℝ} (h : S.Φ 𝒯 .b4 S.positive le_rfl ≤ ENNReal.ofReal m) :
    (S.framed Ψ).mixed ⊤ 4 (S.framed Ψ).pairs₀ +
      (S.framed Ψ).mixed ⊤ 2 ((S.framed Ψ).d (S.framed Ψ).pairs₀) +
      (S.framed Ψ).mixed 2 ⊤ (S.framed Ψ).pairs₀ +
      (S.framed Ψ).mixed ⊤ 3 ((S.framed Ψ).d (S.framed Ψ).pairs₀) +
      (S.framed Ψ).mixed ⊤ (3/2) ((S.framed Ψ).d ((S.framed Ψ).d (S.framed Ψ).pairs₀)) +
      (S.framed Ψ).mixed 2 (42/13) ((S.framed Ψ).dt (S.framed Ψ).pairs₀) +
      (S.framed Ψ).mixed 2 (14/9) ((S.framed Ψ).d ((S.framed Ψ).dt (S.framed Ψ).pairs₀)) ≤
    ENNReal.ofReal m := by
  rw [(S.framed_norms Ψ ⊤ 4).2.2.2.2.1,(S.framed_norms Ψ ⊤ 2).2.2.2.2.2,
    (S.framed_norms Ψ 2 ⊤).2.2.2.2.1,(S.framed_norms Ψ ⊤ 3).2.2.2.2.2,
    S.framed_temporal_second Ψ ⊤ (3/2),S.framed_temporal_time Ψ 2 (42/13),
    S.framed_temporal_mixed Ψ 2 (14/9)]
  exact (S.Φ_b4 𝒯 S.positive le_rfl).ge.trans h

end Slab

namespace Selected.Datum

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
  {p : Initial.Annulus.Parameters A} {P : Choices p} {q : Numbers} (Y : Datum.{u} P q)

/-- The provisional bounds of a selected datum on `[0,S]`. -/
theorem bounds : Y.geometry.Bounds q.m := by
  have hb (j : Label) (hj : some j ∈ ReferenceLabel.trial) :
      Y.R.S.Φ Y.R.phases.fixed j Y.R.S.positive le_rfl ≤ ENNReal.ofReal (Label.bound q.M q.ε j) :=
    Y.bootstrap Y.S Y.R.S.positive le_rfl (some j) hj
  have hc := Slab.connection_bounds (𝒯 := Y.R.phases.fixed) Y.R.label q.m_pos.le
    (hb .b3 (by decide)) (hb .b4 (by decide))
  refine ⟨?_,fun σ θ a r hr => ?_,hc.spatial,
    Slab.framed_b4 Y.R.label (hb .b4 (by decide))⟩
  · refine (Y.R.S.framed_norms Y.R.label ⊤ 2).1.trans_le ?_
    exact (Y.R.S.Φ_b1 Y.R.phases.fixed Y.R.S.positive le_rfl).ge.trans (hb .b1 (by decide))
  · exact (Y.R.phases.flux_le_quantity Y.R.label ⟨Y.R.S.positive,le_rfl⟩ σ θ a hr).trans
      (hb .b2 (by decide))

end Selected.Datum
end Curvature.Strategy
