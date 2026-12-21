import Curvature.Initial.Horizontal.Plane.Resolvent

/-!
# Powers of a plane resolvent

The class of continuous symbols giving the claimed multiplier
is closed under addition, products and limits. The last step
passes to an almost-everywhere convergent subsequence in L².
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal InnerProductSpace Topology Real ComplexOrder
noncomputable section

namespace Curvature.Initial.Horizontal.Plane
open Sobolev (weight weight_pos)
open Heat (Y coord)
set_option maxHeartbeats 430000
set_option backward.isDefEq.respectTransparency false

variable {d : ℝ}

def Acts (hd : 0 < d) (φ : C(Y,ℝ)) : Prop :=
  ∀ u : H, ⇑(unitary ((positive hd).calculus φ u)) =ᵐ[volume]
    fun ξ => φ (symbol hd ξ) • unitary u ξ

variable (hd : 0 < d)

theorem acts_closed : IsClosed {φ : C(Y,ℝ) | Acts hd φ} := by
  apply IsSeqClosed.isClosed
  intro φ ψ hφ hψ u
  have hc : Continuous (fun q : C(Y,ℝ) => unitary ((positive hd).calculus q u)) :=
    unitary.continuous.comp ((positive hd).calculusCLM.continuous.clm_apply continuous_const)
  have he := (hc.tendsto ψ).comp hψ
  obtain ⟨k,hk,h⟩ := (tendstoInMeasure_of_tendsto_Lp he).exists_seq_tendsto_ae
  have ha (n : ℕ) := (show Acts hd (φ (k n)) from hφ _) u
  filter_upwards [h,ae_all_iff.mpr ha] with ξ ht ha'
  have hv : Tendsto (fun n => φ (k n) (symbol hd ξ)) atTop (𝓝 (ψ (symbol hd ξ))) :=
    ((ContinuousMap.evalCLM ℝ (symbol hd ξ)).continuous.tendsto ψ).comp (hψ.comp hk.tendsto_atTop)
  exact tendsto_nhds_unique (ht.congr' (.of_forall ha')) (hv.smul_const _)

theorem acts (φ : C(Y,ℝ)) : Acts hd φ := by
  induction φ using ContinuousMap.induction_on_of_compact with
  | const a =>
    intro u
    have he : ContinuousMap.const Y a = a • (1 : C(Y,ℝ)) := by ext; simp
    rw [he,map_smul,map_one]
    change ⇑(unitary (a • u)) =ᵐ[volume] _
    rw [show unitary (a • u) = a • unitary u from unitary.map_smul_of_tower a u]
    filter_upwards [Lp.coeFn_smul a (unitary u)] with ξ hx
    rw [hx,Pi.smul_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,mul_one]
  | id =>
    intro u
    change ⇑(unitary ((positive hd).calculus coord u)) =ᵐ[volume] _
    rw [Heat.IsPositiveContraction.calculus_coord]
    exact frequency hd u
  | star_id =>
    intro u
    have he : star coord = coord := by ext; simp
    change ⇑(unitary ((positive hd).calculus (star coord) u)) =ᵐ[volume]
      (fun ξ => star coord (symbol hd ξ) • unitary u ξ)
    rw [he,Heat.IsPositiveContraction.calculus_coord]
    exact frequency hd u
  | add φ ψ hφ hψ =>
    intro u
    rw [map_add,add_apply,map_add]
    refine (Lp.coeFn_add _ _).trans ?_
    filter_upwards [hφ u,hψ u] with ξ h₁ h₂
    rw [Pi.add_apply,h₁,h₂,ContinuousMap.add_apply,add_smul]
  | mul φ ψ hφ hψ =>
    intro u
    rw [map_mul]
    refine (hφ ((positive hd).calculus ψ u)).trans ?_
    filter_upwards [hψ u] with ξ h
    rw [h,ContinuousMap.mul_apply,mul_smul]
  | frequently φ h =>
    exact (acts_closed hd).closure_eq.subset (mem_closure_iff_frequently.mpr h)

theorem power_frequency {β : ℝ} (hβ : 0 ≤ β) (u : H) :
    ⇑(unitary (Heat.Scale.power (positive hd) β u)) =ᵐ[volume]
      fun ξ => weight ξ ^ (-(2*d*β)) • unitary u ξ := by
  refine (acts hd (Heat.Scale.symbol β) u).trans (.of_forall fun ξ => ?_)
  dsimp only
  rw [Heat.Scale.symbol_apply hβ]
  change multiplier d ξ ^ β • unitary u ξ = _
  rw [multiplier_eq,← Real.rpow_mul (weight_pos ξ).le,neg_mul]

end Curvature.Initial.Horizontal.Plane
