import Curvature.Aggregation.PrefixData.Fields
import Curvature.FIO.Face.Pointwise
import Curvature.Optical.Buffer.Angular.OrdinaryNormal

/-!
# The derivatives of the unit normal along a section and along itself

For `st:angular:single`. The tensor `∇_PN` has a tangential derivative slot and a full spatial value
slot. Since `N` has unit length its values are tangent to the section, where they are `χ + k_P`.
Hence `|∇_PN| = |χ + k_P|` and `|∇N|² = |∇_PN|² + |∇_NN|²` at every point of the closed slab.
-/

open Finset Module Set
noncomputable section

namespace Curvature.Aggregation.Single

open Angular (Space Sphere)
open Bel.Null (axis)
open FIO.Face (thetaLength turnLength)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (Adapted cov_normal exists_adapted)
open Optical.PhaseSlab (covE observer vsize)
open PrefixData (normalScreen normalTurn normalTurnLength screenTurnLength)

variable {J : Time.Domain} {D : NormalSlab J Space Space} (P : SpherePhase D) (θ : Sphere)

/-- The form `(Y,Z) ↦ g_t(∇_YN,Z)` of the full slice derivative of the normal. -/
def fullTurn (p : ℝ × Space) : Chart.Form (ℝ × Space) :=
  (D.slice p).bilinearComp ((covE D p fun q => PhaseSlab.normal P q θ).comp
    ((ContinuousLinearMap.inr ℝ ℝ Space).comp (.snd ℝ ℝ Space))) (.snd ℝ ℝ Space)

/-- The two lengths of `∇_NN` agree. -/
theorem normalTurnLength_eq (p : ℝ × Space) :
    normalTurnLength P θ p = turnLength P θ p := rfl

variable {p : ℝ × Space} (hp : p.1 ∈ J.carrier)
include hp

/-- The values of `∇N` are orthogonal to `N`, and on spatial vectors they are the pairings of
`𝐃L - 𝐃T`. -/
theorem normal_values (Y : ℝ × Space) :
    D.slice p (covE D p (fun q => PhaseSlab.normal P q θ) Y) (PhaseSlab.normal P p θ) = 0 ∧
    ∀ Z : ℝ × Space, D.metric p (D.T p) Z = 0 →
      D.slice p (covE D p (fun q => PhaseSlab.normal P q θ) Y) Z.2 =
        D.metric p (((P.jet p θ).DL - (P.jet p θ).DT) Y) Z := by
  have hL := P.laws hp (mem_univ θ)
  have hc : D.cov p (fun q => ((0:ℝ),PhaseSlab.normal P q θ)) Y =
      ((P.jet p θ).DL - (P.jet p θ).DT) Y := by
    rw [← cov_normal P θ hp]
    rfl
  have h (Z : ℝ × Space) (hZ : D.metric p (D.T p) Z = 0) :
      D.slice p (covE D p (fun q => PhaseSlab.normal P q θ) Y) Z.2 =
        D.metric p (((P.jet p θ).DL - (P.jet p θ).DT) Y) Z := by
    have h₁ : D.metric p ((0:ℝ),covE D p (fun q => PhaseSlab.normal P q θ) Y) Z =
        D.slice p (covE D p (fun q => PhaseSlab.normal P q θ) Y) Z.2 := by
      rw [PhaseSlab.metric_slice]
      simp
    rw [← h₁,PhaseSlab.covE_projection D hp,hc,map_add,add_apply,map_smul,smul_apply,hZ,
      smul_zero,add_zero]
  refine ⟨?_,h⟩
  have h₂ : D.metric p (D.T p) (P.N p θ) = 0 := hL.TN
  refine (h (P.N p θ) h₂).trans ?_
  have h₃ : (P.jet p θ).g ((P.jet p θ).DL Y) (P.jet p θ).L = 0 := hL.DL_L Y
  have h₄ : (P.jet p θ).g ((P.jet p θ).DL Y) (P.jet p θ).T = (P.jet p θ).k Y (P.jet p θ).N :=
    hL.DL_T Y
  rw [Jet.L,map_add,h₄,Jet.k_apply] at h₃
  change (P.jet p θ).g (((P.jet p θ).DL - (P.jet p θ).DT) Y) (P.jet p θ).N = 0
  rw [sub_apply,map_sub,sub_apply]
  linarith

/-- The rows of `∇N` in an adapted frame for the two tangent vectors. -/
private theorem rows {b : Basis (Fin 4) ℝ (ℝ × Space)} (hb : Adapted P θ p b) (Y : ℝ × Space)
    (hY : (P.jet p θ).proj Y = Y) :
    ∑ j, D.slice p (covE D p (fun q => PhaseSlab.normal P q θ) Y) (b j).2 ^ 2 =
      ((P.jet p θ).chi + (P.jet p θ).eta) Y (b 1) ^ 2 +
        ((P.jet p θ).chi + (P.jet p θ).eta) Y (b 2) ^ 2 := by
  obtain ⟨h₀,h⟩ := normal_values P θ hp Y
  have f₁ : (P.jet p θ).proj (b 1) = b 1 := hb.fix_one hp
  have f₂ : (P.jet p θ).proj (b 2) = b 2 := hb.fix_two hp
  have e₀ : (b 0).2 = 0 := by rw [hb.time]; rfl
  have e₃ : (b 3).2 = PhaseSlab.normal P p θ := by rw [hb.normal]; rfl
  have hX {Z : ℝ × Space} (hZ : (P.jet p θ).proj Z = Z) :
      D.metric p (((P.jet p θ).DL - (P.jet p θ).DT) Y) Z =
        ((P.jet p θ).chi + (P.jet p θ).eta) Y Z := by
    rw [add_apply,add_apply,Jet.chi_apply,Jet.eta_apply,Jet.k_apply,hY,hZ,sub_apply,map_sub,
      sub_apply]
    exact sub_eq_add_neg _ _
  have t₁ : D.metric p (D.T p) (b 1) = 0 := (P.mem_plane.mp (hb.pair.mem 0)).1
  have t₂ : D.metric p (D.T p) (b 2) = 0 := (P.mem_plane.mp (hb.pair.mem 1)).1
  rw [Fin.sum_univ_four,e₀,e₃,h₀,map_zero,h _ t₁,h _ t₂,hX f₁,hX f₂]
  ring

/-- `|∇_PN| = |χ + k_P|`. -/
theorem screenTurnLength_eq : screenTurnLength P θ p = thetaLength P θ p := by
  obtain ⟨b,hb⟩ := exists_adapted hp P θ
  have hL := P.laws hp (mem_univ θ)
  refine (sq_eq_sq₀ (PhaseSlab.size_nonneg D _) (P.size_nonneg _)).mp ?_
  have f₁ : P.proj p θ (b 1) = b 1 := hb.fix_one hp
  have f₂ : P.proj p θ (b 2) = b 2 := hb.fix_two hp
  have f₀ : P.proj p θ (b 0) = 0 := by
    rw [hb.time]
    exact hL.proj_T
  have f₃ : P.proj p θ (b 3) = 0 := by
    rw [hb.normal]
    exact hL.proj_N
  have hF (i j : Fin 4) : normalScreen P θ p (b i) (b j) =
      D.slice p (covE D p (fun q => PhaseSlab.normal P q θ) (P.proj p θ (b i))) (b j).2 := rfl
  change PhaseSlab.size D p (two (normalScreen P θ p)) ^ 2 =
    P.size p θ (two ((P.jet p θ).chi + (P.jet p θ).eta)) ^ 2
  rw [hb.two_sq hp,hb.screen_two hp]
  simp only [hF]
  rw [Fin.sum_univ_four,f₀,f₁,f₂,f₃,rows P θ hp hb _ (hb.fix_one hp),
    rows P θ hp hb _ (hb.fix_two hp)]
  simp only [map_zero,zero_apply]
  ring

/-- `|∇N|² = |∇_PN|² + |∇_NN|²`. -/
theorem fullTurn_sq : PhaseSlab.size D p (two (fullTurn P θ p)) ^ 2 =
    screenTurnLength P θ p ^ 2 + normalTurnLength P θ p ^ 2 := by
  obtain ⟨b,hb⟩ := exists_adapted hp P θ
  have hF (i j : Fin 4) : fullTurn P θ p (b i) (b j) =
      D.slice p (covE D p (fun q => PhaseSlab.normal P q θ) (Buffer.spatial (b i))) (b j).2 := rfl
  have h₃ : ∑ j, D.slice p (covE D p (fun q => PhaseSlab.normal P q θ) (b 3)) (b j).2 ^ 2 =
      normalTurnLength P θ p ^ 2 := by
    have e : normalTurnLength P θ p = vsize D p ((0:ℝ),normalTurn P θ p) :=
      (PhaseSlab.vsize_slice (D := D) hp _).symm
    rw [e,PhaseSlab.vsize_flat D hp,hb.one_sq hp,hb.normal]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [PhaseSlab.observer_split D hp,mul_zero,zero_mul,zero_add]
    rfl
  have e : screenTurnLength P θ p ^ 2 =
      P.size p θ (two ((P.jet p θ).chi + (P.jet p θ).eta)) ^ 2 :=
    congrArg (· ^ 2) (screenTurnLength_eq P θ hp)
  rw [e,hb.two_sq hp,hb.screen_two hp]
  simp only [hF]
  rw [Fin.sum_univ_four,hb.spatial_zero,hb.spatial_one hp,hb.spatial_two hp,hb.spatial_three,h₃,
    rows P θ hp hb _ (hb.fix_one hp),rows P θ hp hb _ (hb.fix_two hp)]
  simp only [map_zero,zero_apply]
  ring

end Curvature.Aggregation.Single
