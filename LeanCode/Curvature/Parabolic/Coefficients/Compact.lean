import Curvature.Parabolic.Coefficients.Basic

/-!
# Finiteness of the joint coefficient seminorm

Translate between two open exterior neighborhoods before
differentiating. This also treats words containing time derivatives.
-/

open Filter Set Metric
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Parabolic.Coefficients
open Composition (X Z)
open Sobolev (directional)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Domain → E} {y₀ y₁ : X} {r : ℝ}

theorem exterior_word (hf : ∀ t, Composition.Exterior (fun w => f (t,w)) y₀ y₁ r)
    (he : r < ‖y₁-y₀‖) (l : List Domain) (t : ℝ) :
    Composition.Exterior (fun w => directional l f (t,w)) y₀ y₁ r := by
  induction l generalizing t with
  | nil => exact hf t
  | cons v l ih =>
    intro y hy z
    let d : Domain := (0,y₁-y,0)
    have hd : (t,y,z) + d = (t,y₁,z) := by simp [d,Prod.mk_add_mk]
    have ho : IsOpen {w : Domain | r < ‖w.2.1-y₀‖} :=
      isOpen_lt continuous_const (by fun_prop)
    have h₁ := ho.mem_nhds (show (t,y,z) ∈ {w : Domain | r < ‖w.2.1-y₀‖} from hy)
    have h₂ : ∀ᶠ w : Domain in 𝓝 (t,y,z), r < ‖(w+d).2.1-y₀‖ :=
      (continuousAt_id.add_const d).eventually (ho.mem_nhds (by simpa [hd] using he))
    have hh : directional l f =ᶠ[𝓝 (t,y,z)] fun w => directional l f (w+d) := by
      filter_upwards [h₁,h₂] with w hw hw'
      rw [show w + d = (w.1,(w+d).2.1,w.2.2) from Prod.ext (add_zero _) (Prod.ext rfl (add_zero _))]
      exact (ih w.1 w.2.1 hw w.2.2).trans (ih w.1 _ hw' w.2.2).symm
    change fderiv ℝ (directional l f) (t,y,z) v = fderiv ℝ (directional l f) (t,y₁,z) v
    rw [hh.fderiv_eq,fderiv_comp_add_right,hd]

theorem bounded_word (hs : ContDiff ℝ ∞ f)
    (hf : ∀ t, Composition.Exterior (fun w => f (t,w)) y₀ y₁ r)
    (he : r < ‖y₁-y₀‖) (l : List Domain) (ρ : ℝ) :
    ∃ C : ℝ, ∀ t ∈ Icc (0:ℝ) 1, ∀ y z, ‖z‖ ≤ ρ →
      ‖directional l f (t,y,z)‖ ≤ C := by
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod ((Composition.core_compact y₀ y₁ r).prod
    (isCompact_closedBall (0:Z) ρ))).exists_bound_of_continuousOn
      (Composition.smooth_word hs l).continuous.continuousOn
  refine ⟨C,fun t ht y z hz => ?_⟩
  obtain ⟨x,hx,h⟩ := (exterior_word hf he l t).reduce y
  exact (congrArg (‖·‖) (h z)).trans_le (hC (t,x,z) ⟨ht,hx,mem_closedBall_zero_iff.mpr hz⟩)

theorem Data.gamma_lt_top {a : Domain → Mat} {b : Domain → ℝ}
    (h : Data a b y₀ r) (ρ : ℝ) : Γ a b ρ < ⊤ := by
  obtain ⟨y₁,he⟩ := h.exterior_point
  simp only [Γ,ENNReal.sum_lt_top]
  intro k _ u _ v _
  obtain ⟨A,hA⟩ := bounded_word h.smooth_a (fun t => (h.spatial he t).1) he (axes k u v) ρ
  obtain ⟨B,hB⟩ := bounded_word h.smooth_b (fun t => (h.spatial he t).2) he (axes k u v) ρ
  refine lt_of_le_of_lt ?_ (ENNReal.add_lt_top.mpr
    ⟨ENNReal.ofReal_lt_top (r := A),ENNReal.ofReal_lt_top (r := B)⟩)
  refine iSup₂_le fun t ht => iSup_le fun y => iSup₂_le fun z hz => add_le_add ?_ ?_
  · exact (ofReal_norm _).symm.trans_le (ENNReal.ofReal_le_ofReal (hA t ht y z hz))
  · exact (ofReal_norm _).symm.trans_le (ENNReal.ofReal_le_ofReal (hB t ht y z hz))

end Curvature.Parabolic.Coefficients
