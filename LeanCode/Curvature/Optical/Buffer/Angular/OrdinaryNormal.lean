import Curvature.Optical.Buffer.Angular.OrdinaryFrame
import Curvature.Optical.PhaseSlab.SecondForm

/-!
# The slice derivative of the normal

For `st:fd115-1:ordinary`. The derivative `∇_XN` is orthogonal to N. For screen X, Y one has
`g(∇_XN,Y) = χ(X,Y) + k_P(X,Y)`, and `g(∇_NN,Y) = κ(Y) - ζ(Y)`. In an adapted frame this gives
`|∇N|² = |χ+k_P|² + |κ-ζ|²`.
-/

open Finset Module Set
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Bel.Null (Index axis)
open Chart (Form Lin)
open PhaseSlab (observer vsize)
open Slab (side)

variable {J : Time.Domain} {D : NormalSlab J Space Space}

/-- Smooth vector fields of the slab are smooth in the global chart. -/
theorem vector_contDiff {Y : ℝ × Space → ℝ × Space} (hY : SmoothVector J Y) :
    ContDiffOn ℝ ∞ Y (side J.carrier Space) :=
  ((hY (chartAt Space 0) (IsManifold.chart_mem_maximalAtlas _)).mono
    fun _ hz => ⟨⟨hz.1,mem_univ _⟩,mem_univ _,mem_univ _⟩).congr fun z _ => by
      change Y z = NormalSlab.frame (preferred z) z (Y z)
      rw [PositivePhase.frame_id]
      rfl

theorem side_unique (J : Time.Domain) : UniqueDiffOn ℝ (side J.carrier Space) :=
  Slab.unique J.connected (NormalSlab.nontrivial J)

/-- The connection is linear in the differentiated field. -/
theorem cov_sub_space {Y Z : ℝ × Space → ℝ × Space} (hY : SmoothVector J Y)
    (hZ : SmoothVector J Z) {p : ℝ × Space} (hp : p.1 ∈ J.carrier) :
    D.cov p (fun q => Y q - Z q) = D.cov p Y - D.cov p Z := by
  have hq : p ∈ side J.carrier Space := ⟨hp,mem_univ _⟩
  have h := fderivWithin_fun_sub (side_unique J p hq)
    ((vector_contDiff hY p hq).differentiableWithinAt (by simp))
    ((vector_contDiff hZ p hq).differentiableWithinAt (by simp))
  refine ContinuousLinearMap.ext fun X => ?_
  rw [_root_.sub_apply,cov_space,cov_space,cov_space,h,sub_apply,map_sub,map_sub]
  abel

variable (P : SpherePhase D) (θ : Sphere) {p : ℝ × Space} (hp : p.1 ∈ J.carrier)
include hp

/-- `𝐃N = 𝐃L - 𝐃T`. -/
theorem cov_normal :
    D.cov p (fun q => P.N q θ) = (P.jet p θ).DL - (P.jet p θ).DT := by
  have he : (fun q => P.N q θ) = fun q => P.L q θ - D.T q :=
    funext fun q => (add_sub_cancel_left (D.T q) (P.N q θ)).symm
  rw [he,cov_sub_space (P.smooth_L (mem_univ θ)) D.smooth_T hp]
  rfl

/-- The slice derivative in the frame. The values are orthogonal to T and N. -/
theorem normal_pairs {b : Basis (Fin 4) ℝ (ℝ × Space)} (hb : Adapted P θ p b) (X : ℝ × Space) :
    vsize D p ((0:ℝ),PhaseSlab.covE D p (fun q => PhaseSlab.normal P q θ) X) ^ 2 =
      ∑ a : Fin 2, D.metric p (((P.jet p θ).DL - (P.jet p θ).DT) X) (axis b a) ^ 2 := by
  have hL := P.laws hp (mem_univ θ)
  set j := P.jet p θ
  set V := (j.DL - j.DT) X with hV
  have hc : D.cov p (fun q => ((0:ℝ),PhaseSlab.normal P q θ)) X = V := by
    rw [hV,← cov_normal P θ hp]
    rfl
  have hz : ((0:ℝ),PhaseSlab.covE D p (fun q => PhaseSlab.normal P q θ) X) =
      V + D.metric p V (D.T p) • D.T p := by
    rw [PhaseSlab.covE_projection D hp,hc]
  have hTT : D.metric p (D.T p) (D.T p) = -1 := hL.TT
  have hTN : D.metric p (D.T p) (P.N p θ) = 0 := hL.TN
  have hs (Y Z : ℝ × Space) : D.metric p Y Z = D.metric p Z Y := hL.symm Y Z
  have hN : D.metric p V (P.N p θ) = 0 := by
    have h₁ : j.g (j.DL X) j.L = 0 := hL.DL_L X
    have h₂ : j.g (j.DL X) j.T = j.k X j.N := hL.DL_T X
    rw [Jet.L,map_add,h₂,Jet.k_apply] at h₁
    change j.g ((j.DL - j.DT) X) j.N = 0
    rw [sub_apply,map_sub,sub_apply]
    linarith
  have ho (Y : ℝ × Space) : observer D p (V + D.metric p V (D.T p) • D.T p) Y =
      D.metric p V Y + D.metric p V (D.T p) * D.metric p (D.T p) Y := by
    rw [PhaseSlab.observer_apply,map_add,map_add,map_smul,map_smul,add_apply,smul_apply,
      smul_eq_mul,smul_eq_mul,hTT,hs (D.T p) V]
    ring
  have h₁ : D.metric p (D.T p) (b 1) = 0 := (P.mem_plane.mp (hb.pair.mem 0)).1
  have h₂ : D.metric p (D.T p) (b 2) = 0 := (P.mem_plane.mp (hb.pair.mem 1)).1
  rw [hz,PhaseSlab.vsize_flat D hp,hb.one_sq hp,Fin.sum_univ_four,ho,ho,ho,ho,hb.time,hb.normal,
    hTT,hTN,hN,h₁,h₂,Fin.sum_univ_two]
  change _ = D.metric p V (b 1) ^ 2 + D.metric p V (b 2) ^ 2
  ring

/-- `|∇N| ≤ |χ| + |k_P| + |κ| + |ζ|`. -/
theorem gradN_le : FixedFace.turnObserver D p (gradN P θ p) ≤
    P.size p θ (two (P.jet p θ).chi) + P.size p θ (two (P.jet p θ).eta) +
      (P.size p θ (one (P.jet p θ).kappa) + P.size p θ (one (P.jet p θ).zeta)) := by
  obtain ⟨b,hb⟩ := exists_adapted hp P θ
  have hL := P.laws hp (mem_univ θ)
  have f₁ : (P.jet p θ).proj (b 1) = b 1 := hb.fix_one hp
  have f₂ : (P.jet p θ).proj (b 2) = b 2 := hb.fix_two hp
  have hX {X Y : ℝ × Space} (hX : (P.jet p θ).proj X = X) (hY : (P.jet p θ).proj Y = Y) :
      D.metric p (((P.jet p θ).DL - (P.jet p θ).DT) X) Y =
        ((P.jet p θ).chi + (P.jet p θ).eta) X Y := by
    rw [add_apply,add_apply,Jet.chi_apply,Jet.eta_apply,Jet.k_apply,hX,hY,sub_apply,map_sub,
      sub_apply]
    exact sub_eq_add_neg _ _
  have hN {Y : ℝ × Space} (hY : (P.jet p θ).proj Y = Y) :
      D.metric p (((P.jet p θ).DL - (P.jet p θ).DT) (P.N p θ)) Y =
        ((P.jet p θ).kappa - (P.jet p θ).zeta) Y := by
    have h₁ : (P.jet p θ).g ((P.jet p θ).DL (P.jet p θ).N) Y = -(P.jet p θ).zeta Y := by
      have h₂ := hL.L_pair Y
      rw [hY] at h₂
      rw [hL.along_N,map_sub,map_smul,sub_apply,smul_apply,h₂,smul_zero,zero_sub,hL.sharp_pair]
    have h₃ : (P.jet p θ).kappa Y = -(P.jet p θ).g ((P.jet p θ).DT (P.jet p θ).N) Y := by
      rw [Jet.kappa_apply,hY,Jet.k_apply]
    rw [sub_apply,map_sub,sub_apply,sub_apply,h₃]
    change (P.jet p θ).g ((P.jet p θ).DL (P.jet p θ).N) Y -
      (P.jet p θ).g ((P.jet p θ).DT (P.jet p θ).N) Y = _
    rw [h₁]
    ring
  have hG (X : ℝ × Space) (h : spatial X = X) : gradN P θ p X =
      ((0:ℝ),PhaseSlab.covE D p (fun q => PhaseSlab.normal P q θ) X) := by
    change ((0:ℝ),PhaseSlab.covE D p (fun q => PhaseSlab.normal P q θ) (spatial X)) = _
    rw [h]
  have h₀ : gradN P θ p (b 0) = 0 := by
    change ((0:ℝ),PhaseSlab.covE D p (fun q => PhaseSlab.normal P q θ) (spatial (b 0))) = _
    rw [hb.spatial_zero,map_zero]
    rfl
  have hv : vsize D p 0 = 0 := by
    rw [vsize,map_zero,Real.sqrt_zero]
  have hq : FixedFace.turnObserver D p (gradN P θ p) ^ 2 =
      P.size p θ (two ((P.jet p θ).chi + (P.jet p θ).eta)) ^ 2 +
        P.size p θ (one ((P.jet p θ).kappa - (P.jet p θ).zeta)) ^ 2 := by
    rw [FixedFace.turnObserver_basis hp _ hb.ortho,Fin.sum_univ_four,h₀,hv,
      hG _ (hb.spatial_one hp),hG _ (hb.spatial_two hp),hG _ hb.spatial_three,
      normal_pairs P θ hp hb,normal_pairs P θ hp hb,normal_pairs P θ hp hb,
      Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two,hb.normal,hb.screen_two hp,
      hb.screen_one hp]
    change 0 ^ 2 + (D.metric p _ (b 1) ^ 2 + D.metric p _ (b 2) ^ 2) +
      (D.metric p _ (b 1) ^ 2 + D.metric p _ (b 2) ^ 2) +
        (D.metric p _ (b 1) ^ 2 + D.metric p _ (b 2) ^ 2) = _
    rw [hX f₁ f₁,hX f₁ f₂,hX f₂ f₁,hX f₂ f₂,hN f₁,hN f₂]
    ring
  have h₁ := root_two_le (P.size_nonneg _) (P.size_nonneg _) hq.le
  refine h₁.trans (add_le_add ?_ ?_)
  · rw [map_add]
    exact P.size_add _ _
  · rw [map_sub]
    exact P.size_sub _ _

end Curvature.Optical.Buffer
