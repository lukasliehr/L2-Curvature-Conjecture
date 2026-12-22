import Curvature.Optical.NormalRays.Symbol.Second

/-!
# Transposition of the mixed Hamiltonian blocks

For `st:fd031-1:symbol-derivatives` regard both partial
differentials as restrictions to constant directions in the full
state space. Symmetry of that Hessian gives the mixed identity.
-/

open Filter Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.NormalData

open Angular (Space)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

private theorem mixed_entry {F : State → Space} {G : State → ℝ} {a : Space} {z v : State}
    (hf : ContDiffAt ℝ ∞ F z) (hg : ContDiffAt ℝ ∞ G z)
    (he : (fun y => ⟪F y,a⟫) =ᶠ[𝓝 z] fun y => fderiv ℝ G y v) (u : State) :
    ⟪fderiv ℝ F z u,a⟫ = fderiv ℝ (fderiv ℝ G) z u v := by
  have hd := (hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) u
  rw [fderiv_inner_apply ℝ (hf.differentiableAt (by simp)) (differentiableAt_const a),
    fderiv_clm_apply hd (differentiableAt_const v)] at h
  simpa using h

variable {B : NormalBounds} (D : NormalData B) (σ : Sign)
    {t : ℝ} (ht : t ∈ Icc 0 B.L) (x : Space) {p : Space} (hp : p ≠ 0)

include ht hp

theorem state_partials (u v : Space) :
    let F := fun z : State => D.H σ t z.1 z.2
    ⟪D.Hx σ t x p,u⟫ = fderiv ℝ F (x,p) (u,0) ∧
    ⟪D.Hp σ t x p,v⟫ = fderiv ℝ F (x,p) (0,v) := by
  have hd := ((D.H_smooth σ ht x hp).differentiableAt (by simp)).hasFDerivAt
  rw [Hx,Hp,inner_gradient_left,inner_gradient_left]
  have h₁ := hd.comp x (f := fun y => (y,p)) (hasFDerivAt_prodMk_left (𝕜 := ℝ) x p)
  have h₂ := hd.comp p (f := fun y => (x,y)) (hasFDerivAt_prodMk_right (𝕜 := ℝ) x p)
  exact ⟨DFunLike.congr_fun h₁.fderiv u,DFunLike.congr_fun h₂.fderiv v⟩

theorem Hxp_transpose (u v : Space) :
    ⟪D.Hxp σ t x p v,u⟫ = ⟪D.Hpx σ t x p u,v⟫ := by
  have h := D.H_smooth σ ht x hp
  have hx := D.Hx_smooth σ ht x hp
  have hv := D.Hp_smooth σ ht x hp
  have hn : ∀ᶠ z : State in 𝓝 (x,p), z.2 ≠ 0 := continuous_snd.continuousAt.eventually_ne hp
  have h₁ := mixed_entry (a := u) (v := (u,0)) hx h
    (hn.mono fun z hz => (D.state_partials σ ht z.1 hz u v).1) (0,v)
  have h₂ := mixed_entry (a := v) (v := (0,v)) hv h
    (hn.mono fun z hz => (D.state_partials σ ht z.1 hz u v).2) (u,0)
  have h₃ := DFunLike.congr_fun (((hx.differentiableAt (by simp)).hasFDerivAt.comp p
    (f := fun y => (x,y)) (hasFDerivAt_prodMk_right (𝕜 := ℝ) x p)).fderiv) v
  have h₄ := DFunLike.congr_fun (((hv.differentiableAt (by simp)).hasFDerivAt.comp x
    (f := fun y => (y,p)) (hasFDerivAt_prodMk_left (𝕜 := ℝ) x p)).fderiv) u
  have ha := h.isSymmSndFDerivAt
    (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2) (0,v) (u,0)
  exact (congrArg (fun y => ⟪y,u⟫) h₃).trans
    (h₁.trans (ha.trans (h₂.symm.trans (congrArg (fun y => ⟪y,v⟫) h₄.symm))))

end Curvature.Optical.NormalData
