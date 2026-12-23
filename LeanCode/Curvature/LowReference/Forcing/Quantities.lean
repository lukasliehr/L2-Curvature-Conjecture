import Curvature.Atoms.Setting.Tests
import Curvature.Coulomb.Data.CurvatureSource
import Curvature.LowReference.Forcing.Represent
import Curvature.LowReference.Forcing.Wave
import Curvature.LowReference.TimeWindow.Between
import Curvature.Recovery.Entry.Forcing

/-!
# The quadratic arrays and the source in the labels

For `st:fd180-2:forcing`. The connection, the curvature and the frame derivatives of a slab are the
ones of its product in the labels. So the arrays of (B5), (B6), (B7), (B9), (B10) and the array
`∂(□B)` of the source quantity are the arrays of the product, with the same norm in `L²(dV)` and at
most the same dual norm. The source quantity over a prefix is the norm over the part of the slab.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Strategy.Slab

open Bel (ChartPoint)
open Optical.Lapse
open Recovery.ForcingClasses (transportArray nullArray crossArray)

local notation "S₃" => 𝓘(ℝ,Harmonic.X)
local notation "A₄" => 𝓡∂ 4

universe u
variable (S : Slab.{u})

/-- The entries of the curvature array are smooth up to both caps. -/
theorem curvature_smooth (a : Fin 4 × Fin 4 × Fin 4 × Fin 4) : SmoothScalar A₄ (S.R a) :=
  Coulomb.four_smooth S.metric.toSmoothMetric S.maximal.space.atlas (S.smooth a.1) (S.smooth a.2.1)
    (S.smooth a.2.2.1) (S.smooth a.2.2.2)

theorem contractR_smooth {ι : Type*} {G : Fin 3 × ι → S.M → ℝ} (h : ∀ a, SmoothScalar A₄ (G a))
    (a : (Fin 4 × Fin 4) × ι) : SmoothScalar A₄ (S.contractR G a) :=
  SmoothScalar.sum Finset.univ fun _ => (S.curvature_smooth _).mul (h _)

variable (Ψ : Harmonic.X ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf S.zero)

/-- The spatial derivatives of the connection in the labels. -/
theorem framed_dA (a : Fin 3 × Pair) (j : Fin 3) {z : ChartPoint} (hz : z ∈ slab S.τ) :
    (S.framed Ψ).ds ((S.framed Ψ).pairs a) j z = S.d j.succ (S.A a) (S.coords Ψ z) :=
  S.framed_D Ψ (S.A_smooth a) (fun _ hy => S.framed_conn Ψ hy _ _ _) hz j.succ

/-- The norm of the array (B5). -/
theorem framed_transport : (S.framed Ψ).bulk (transportArray (S.framed Ψ)) =
    S.total S.τ (S.len S.transportA) :=
  S.framed_bulk Ψ (contract_smooth (grad_smooth S.A_smooth)) fun a _ hz =>
    Finset.sum_congr rfl fun j _ => congrArg₂ (· * ·) (S.framed_conn Ψ hz j.succ _ _)
      (S.framed_dA Ψ a.2 j hz)

/-- The dual norm of the array (B9). -/
theorem framed_null : (S.framed Ψ).mixedArrayDual (nullArray (S.framed Ψ)) ≤
    S.dualNorm S.nullA S.τ :=
  S.framed_dualNorm Ψ fun a _ hz => congrArg₂ (· - ·)
    (congrArg₂ (· * ·) (S.framed_dA Ψ a.2.1 a.1.1 hz) (S.framed_dA Ψ a.2.2 a.1.2 hz))
    (congrArg₂ (· * ·) (S.framed_dA Ψ a.2.1 a.1.2 hz) (S.framed_dA Ψ a.2.2 a.1.1 hz))

/-- The dual norm of the array (B10). -/
theorem framed_cross : (S.framed Ψ).mixedArrayDual (crossArray (S.framed Ψ)) ≤
    S.dualNorm S.crossA S.τ :=
  S.framed_dualNorm Ψ fun a _ hz => Finset.sum_congr rfl fun l _ =>
    congrArg₂ (· * ·) (S.framed_dA Ψ (l,a.2.1) a.1.1 hz) (S.framed_dA Ψ (a.1.2,a.2.2) l hz)

section Potential

variable {B : Fin 3 × Pair → S.M → ℝ} (hB : ∀ a, SmoothScalar A₄ (B a))
  {P : Fin 3 → ChartPoint → Connection.Mat}
  (h : ∀ a : Fin 3 × Pair, ∀ z ∈ slab S.τ, P a.1 z a.2.val.1 a.2.val.2 = B a (S.coords Ψ z))
include hB h

/-- The norm of the array (B6). -/
theorem framed_potential : (S.framed Ψ).bulk ((S.framed Ψ).potentialArray P) =
    S.total S.τ (S.len (S.contract (S.grad (S.full B)))) := by
  refine S.framed_bulk Ψ (contract_smooth (grad_smooth (full_smooth hB))) fun a z hz =>
    Finset.sum_congr rfl fun j _ => congrArg₂ (· * ·) (S.framed_conn Ψ hz j.succ _ _) ?_
  exact S.framed_D Ψ (d_smooth (hB a.2.2) a.2.1)
    (fun y hy => S.framed_D Ψ (hB a.2.2) (h a.2.2) hy a.2.1) hz j.succ

/-- The norm of the array (B7). -/
theorem framed_electric : (S.framed Ψ).bulk ((S.framed Ψ).electricArray P) =
    S.total S.τ (S.len (S.contractR (S.grad B))) :=
  S.framed_bulk Ψ (S.contractR_smooth (grad_smooth hB)) fun a _ hz =>
    Finset.sum_congr rfl fun j _ => congrArg₂ (· * ·) (S.framed_R Ψ hz (a.1.1,a.1.2,j.succ,0))
      (S.framed_D Ψ (hB a.2) (h a.2) hz j.succ)

/-- The norm of the array `∂(□B)` over the three spatial derivatives and the independent entries. -/
theorem framed_source : (S.framed Ψ).bulk (fun a : Fin 3 × (Fin 3 × Pair) => (S.framed Ψ).ds
      ((S.framed Ψ).box fun z => P a.2.1 z a.2.2.val.1 a.2.2.val.2) a.1) =
    S.total S.τ (S.len (S.grad fun a => S.setting.box (B a))) :=
  S.framed_bulk Ψ (grad_smooth fun a => Atoms.smooth_box S.setting (hB a)) fun a _ hz =>
    S.framed_D Ψ (Atoms.smooth_box S.setting (hB a.2))
      (fun _ hy => S.framed_box Ψ (hB a.2) (h a.2) hy) hz a.1.succ

end Potential

/-- The source quantity over the prefix, with the smooth potential of the slab. -/
theorem SmoothPotential.source_total {S : Slab.{u}} {B : Fin 3 × Pair → S.M → ℝ}
    (hB : S.SmoothPotential B) {s : ℝ} (h₀ : 0 < s) (hs : s ≤ S.τ) :
    (S.restrict h₀ hs).sourceNorm = S.total s (S.len (S.grad fun a => S.setting.box (B a))) :=
  (sourceNorm_eq (NormalRecord.restrict_potential hB h₀ hs)).trans
    (S.prefix_total h₀ hs (S.prefix_grad h₀ hs
      (fun a => LowReference.TimeWindow.restrict_box S h₀ hs (hB.smooth a))
      fun a => Atoms.smooth_box S.setting (hB.smooth a)))

end Curvature.Strategy.Slab
