import Curvature.FIO.Coercivity.Inputs
import Curvature.Initial.Inversion

/-!
# Exchanging the seed signs in the coercivity hypotheses

For Theorem 68.8 (`st:active-inverse:selected:main`), use
the same two profiles in the opposite order, keeping the
frequency variable, cutoff and both metrics fixed.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial.SelectedExchange
open Parabolic.Graph (Field)
open Inversion (Seed Sign Data p q c)
open Optical.NormalData (plus minus signs signed_plus signed_minus)
open FIO
open FIO.Coercivity (Hypotheses spatial velocity)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


def swap (σ : Sign) := if σ = plus then minus else plus

theorem swap_plus : swap plus = minus := if_pos rfl

theorem swap_minus : swap minus = plus := by
  refine if_neg ?_
  intro h
  have he := congrArg Subtype.val h
  norm_num [plus,minus] at he

theorem involutive (σ : Sign) : swap (swap σ) = σ := by
  rcases signs σ with rfl|rfl <;> simp only [swap_plus,swap_minus]

theorem phase (u : Seed) (σ : Sign) : p (p u minus) σ = p u (swap σ) := by
  rcases signs σ with rfl|rfl
  · rw [swap_plus,p,signed_plus]
  rw [swap_minus]
  funext z
  simp only [p,signed_plus,signed_minus,neg_neg]

theorem gradient (u : Seed) (σ : Sign) : q (p u minus) σ = q u (swap σ) := by
  funext z
  rw [q,q,phase]

theorem speed (g : Field) (u : Seed) (σ : Sign) :
    c g (p u minus) σ = c g u (swap σ) := by
  funext z
  rw [c,c,Inversion.square,Inversion.square,gradient]

theorem spatial_eq (u : Seed) (σ : Sign) (j : Fin 3) :
    spatial (p u minus) σ j = spatial u (swap σ) j := by
  funext z
  rw [spatial,spatial,gradient]

theorem velocity_eq (g : Field) (u : Seed) (σ : Sign) :
    velocity g (p u minus) σ = velocity g u (swap σ) := by
  funext z
  rw [velocity,velocity,speed]

variable {g h : Field} {u : Seed} {R₀ τ : ℝ}

theorem seed (D : Data g h u R₀) : Data g h (p u minus) R₀ :=
  ⟨D.physical,D.background,D.radius,Inversion.p_smooth D minus,
    Inversion.p_regular D minus,D.flat,fun _ hx => Inversion.p_exterior D minus hx⟩

theorem profileNorm (d : Branch.Data) :
    Branch.profileNorm (fun σ => d.p (swap σ)) = Branch.profileNorm d.p := by
  unfold Branch.profileNorm
  apply congrArg sSup
  ext a
  constructor
  · rintro ⟨σ,x,ξ,hξ,he⟩
    exact ⟨swap σ,x,ξ,hξ,he⟩
  rintro ⟨σ,x,ξ,hξ,he⟩
  exact ⟨swap σ,x,ξ,hξ,by simpa only [involutive] using he⟩

def branch (d : Branch.Data) : Branch.Data where
  K := d.K
  compact := d.compact
  p σ := d.p (swap σ)
  smooth σ := d.smooth (swap σ)
  exterior σ := d.exterior (swap σ)
  ρ := d.ρ
  smooth_ρ := d.smooth_ρ
  radial := d.radial
  range_ρ := d.range_ρ
  low := d.low
  high := d.high
  small := by rw [profileNorm]; exact d.small

theorem kappa (d : Branch.Data) : (branch d).κ = d.κ := by
  exact congrArg ((1 + d.mρ) * ·) (profileNorm d)

theorem regularized (d : Branch.Data) (σ : Sign) (N : Branch.Scale) (f : Bounds.D) :
    (branch d).regularized σ N f = d.regularized (swap σ) N f := by
  apply Lp.ext
  exact ((branch d).regularized_ae σ N f).trans (d.regularized_ae (swap σ) N f).symm

theorem transfer {D : Data g h u (3/2)} {d : Branch.Data} (H : Hypotheses D d τ) :
    Hypotheses (seed D) (branch d) τ := by
  refine ⟨fun σ => (H.profiles (swap σ)).trans (phase u σ).symm,
    H.compact,(kappa d).trans_le H.small,fun σ f => ?_,
    H.nonneg,H.threshold,fun σ j => ?_,fun σ => ?_⟩
  · rw [regularized]
    exact H.scalar (swap σ) f
  · rw [phase,spatial_eq]
    exact H.spatial_bound (swap σ) j
  rw [phase,velocity_eq]
  exact H.velocity_bound (swap σ)

end Curvature.Initial.SelectedExchange
