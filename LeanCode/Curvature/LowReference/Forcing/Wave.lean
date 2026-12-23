import Curvature.LowReference.Forcing.Labels
import Curvature.Recovery.Entry.Basic
import Curvature.Strategy.Reference.Bootstrap

/-!
# The wave operator of a slab in the labels

For `st:fd180-2:forcing`. The frame of the product is the frame of the slab, so the frame
derivatives, the acceleration and the trace of the rotation coefficients of the slab are the ones
of the product. Hence the wave operator `-T² + Δ + a^i e_i` of a smooth scalar agrees with the one
of its composition with the labels.
-/

open Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Strategy.Slab

open Bel (ChartPoint)
open Optical.Lapse

local notation "S₃" => 𝓘(ℝ,Harmonic.X)
local notation "A₄" => 𝓡∂ 4

universe u
variable (S : Slab.{u}) (Ψ : Harmonic.X ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf S.zero) {φ : S.M → ℝ}
  (hφ : SmoothScalar A₄ φ) {f : ChartPoint → ℝ} (hf : ∀ y ∈ slab S.τ, f y = φ (S.coords Ψ y))
  {z : ChartPoint} (hz : z ∈ slab S.τ)

include hz

theorem framed_acceleration (i : Fin 3) :
    (S.framed Ψ).a i z = S.setting.a i (S.coords Ψ z) := by
  refine Eq.trans ?_ (S.setting.acceleration_log i (S.coords Ψ z)).symm
  exact S.framed_D Ψ (S.n_smooth.log fun p => S.n_pos p) (fun _ _ => rfl) hz i.succ

theorem framed_rotationTrace (l : Fin 3) :
    (S.framed Ψ).rotationTrace l z = -S.setting.beta l (S.coords Ψ z) := by
  rw [Connection.Setting.beta,Framed.rotationTrace,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrFun (congrFun (Labels.A_push (P := S.coords_product Ψ) (C := S.setting) hz
    i.succ) i.succ) l.succ
  refine h.trans ?_
  exact (neg_eq_iff_eq_neg.mpr ((S.setting.skew_entries (S.coords Ψ z) _).2.1 l i)).symm

include hφ hf

theorem framed_box : (S.framed Ψ).box f z = S.setting.box φ (S.coords Ψ z) := by
  have h₁ (i : Fin 3) : ∀ y ∈ slab S.τ, (S.framed Ψ).ds f i y = S.d i.succ φ (S.coords Ψ y) :=
    fun y hy => S.framed_D Ψ hφ hf hy i.succ
  have h₂ (i : Fin 3) : (S.framed Ψ).ds ((S.framed Ψ).ds f i) i z =
      S.d i.succ (S.d i.succ φ) (S.coords Ψ z) :=
    S.framed_D Ψ (d_smooth hφ i.succ) (h₁ i) hz i.succ
  have ht : ∀ y ∈ slab S.τ, (S.framed Ψ).dT f y = S.d 0 φ (S.coords Ψ y) :=
    fun y hy => ((S.framed Ψ).along_zero hy f).symm.trans (S.framed_D Ψ hφ hf hy 0)
  have hT : (S.framed Ψ).dT ((S.framed Ψ).dT f) z = S.d 0 (S.d 0 φ) (S.coords Ψ z) :=
    ((S.framed Ψ).along_zero hz _).symm.trans (S.framed_D Ψ (d_smooth hφ 0) ht hz 0)
  rw [S.setting.wave_splitting hφ,S.setting.lap_eq_div,Framed.box,Framed.spatialWave,hT,
    Framed.lap,Connection.Setting.divSpace,Finset.sum_add_distrib,sub_eq_add_neg,
    ← Finset.sum_neg_distrib,← add_assoc]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ => h₂ i) (Finset.sum_congr rfl fun i _ => ?_)))
    (Finset.sum_congr rfl fun i _ => ?_)
  · rw [S.framed_rotationTrace Ψ hz,h₁ i z hz,neg_mul]
    rfl
  · rw [S.framed_acceleration Ψ hz,h₁ i z hz]
    rfl

end Curvature.Strategy.Slab
