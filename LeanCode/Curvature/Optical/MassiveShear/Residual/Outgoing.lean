import Curvature.Optical.MassiveShear.Localized
import Curvature.Optical.MassiveShear.Residual.Codazzi

/-!
# The outgoing row of the shear on the closed slab

For `st:fd116-2:angular-equations`. In a vacuum `α` is symmetric and trace-free on the screen, and
the square of a symmetric matrix of order two has the trace-free part `τχ̂`. So the outgoing
equation of the null form gives `D_Lχ̂ = -(τ+d)χ̂ - α` at every point of the slab.
-/

open Set Module Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Bel.Null (Index axis)
open _root_.Curvature.Chart (Form)
open PhaseSlab (chiHat tau)

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O}
    {p : ℝ × M} {θ : A} (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O)
include hp hθ

/-- In a vacuum the outgoing curvature has the matrix `(v,w;w,-v)` in a positive frame. -/
theorem alpha_frame (hv : D.Vacuum) {o : Orientation ℝ (ℝ × E) Slot} {b : Basis Slot ℝ (ℝ × E)}
    (h : P.Frame o p θ b) :
    P.alpha p θ (axis b 1) (axis b 0) = P.alpha p θ (axis b 0) (axis b 1) ∧
      P.alpha p θ (axis b 1) (axis b 1) = -P.alpha p θ (axis b 0) (axis b 0) := by
  obtain ⟨he,ha,hd,-,-⟩ := ((h.weyl hp hθ hv).entries (h.lorentz hp hθ)).decomposition
  have ht := Bel.Null.alpha_table he ha hd
  rw [h.alpha hp hθ,h.alpha hp hθ,h.alpha hp hθ,h.alpha hp hθ,ht]
  exact ⟨rfl,rfl⟩

theorem alpha_pull : AngularGeometry.pull (P.proj p θ) (two (P.alpha p θ)) = two (P.alpha p θ) := by
  have hh (X : ℝ × E) : P.proj p θ (P.proj p θ X) = P.proj p θ X := (P.laws hp hθ).proj_proj X
  ext m
  change P.alpha p θ (P.proj p θ (m 0)) (P.proj p θ (m 1)) = P.alpha p θ (m 0) (m 1)
  rw [PositivePhase.alpha_apply,PositivePhase.alpha_apply,hh,hh]

/-- `D_Lχ̂ = -(τ+d)χ̂ - α` in a vacuum, at every point of the slab. -/
theorem shear_outgoing (hv : D.Vacuum) : P.DP θ (fun q => two (chiHat P q θ)) p (P.L p θ) =
    -((tau P p θ + (P.jet p θ).d) • two (chiHat P p θ)) - two (P.alpha p θ) := by
  let o : Orientation ℝ (ℝ × E) Slot := (PhaseSlab.observerBasis D p).orientation
  obtain ⟨b,h⟩ := P.exists_frame hp hθ o
  have hs := h.screenPair hp hθ
  have hL := P.laws hp hθ
  have hr (a c : Index) : P.DP θ (fun q => two (P.jet q θ).chi) p (P.L p θ) ![axis b a,axis b c] =
      -(∑ i, (P.jet p θ).chi (axis b a) (axis b i) * (P.jet p θ).chi (axis b i) (axis b c)) -
        (P.jet p θ).d * (P.jet p θ).chi (axis b a) (axis b c) -
          P.alpha p θ (axis b a) (axis b c) := by
    have h₁ := congrArg (fun S : Form (ℝ × E) => S (axis b a) (axis b c)) (riccati (P := P) hp hθ)
    simp only [DP₂,untwo_apply,sub_apply,neg_apply,smul_apply,smul_eq_mul] at h₁
    rw [h₁,mul_frame hp hθ (hs.proj hp hθ) hL.chi_proj_right]
  have h₀ : P.DP θ (fun q => two (chiHat P q θ)) p (P.L p θ) =
      (P.jet p θ).stf (P.DP θ (fun q => two (P.jet q θ).chi) p (P.L p θ)) := by
    rw [← DP_stf hp hθ (chi_screen P)]
    exact DP_congr hp (fun q hq => chiHat_stf P hq hθ) _
  have h₁ := (chiHat_screen P).screen p hp θ hθ
  obtain ⟨h₂,h₃⟩ := alpha_frame hp hθ hv h
  have h₄ : (P.jet p θ).chi (axis b 1) (axis b 0) = (P.jet p θ).chi (axis b 0) (axis b 1) :=
    hL.chi_symm _ _
  have ht := PhaseSlab.ScreenFrame.tau hp hθ (P := P) (e := axis b)
    ⟨fun a => (PhaseSlab.mem_iff_proj P hp hθ).mpr (hs.fix hp hθ a),hs.pair⟩
  rw [Fin.sum_univ_two] at ht
  have hg (a c : Index) : (P.jet p θ).gamma (axis b a) (axis b c) = if a = c then 1 else 0 := by
    rw [Jet.gamma_apply]
    exact (congrArg₂ (fun X Y => D.metric p X Y) (hs.fix hp hθ a) (hs.fix hp hθ c)).trans
      (hs.pair a c)
  have hc (a c : Index) : chiHat P p θ (axis b a) (axis b c) =
      (P.jet p θ).chi (axis b a) (axis b c) - tau P p θ / 2 * if a = c then 1 else 0 := by
    rw [chiHat,sub_apply,sub_apply,smul_apply,smul_apply,hg,smul_eq_mul]
  have key (a c : Index) : P.DP θ (fun q => two (chiHat P q θ)) p (P.L p θ) ![axis b a,axis b c] =
      -((tau P p θ + (P.jet p θ).d) * chiHat P p θ (axis b a) (axis b c)) -
        P.alpha p θ (axis b a) (axis b c) := by
    rw [h₀,stf_pair hp hθ hs (DP_pull hp hθ _ _)]
    simp only [hr,hc,Fin.sum_univ_two,ht]
    fin_cases a <;> fin_cases c <;> simp [h₂,h₃,h₄] <;> ring
  refine screen_ext hp hθ hs (DP_pull hp hθ _ _) ?_ fun a => ?_
  · ext m
    have h₅ := DFunLike.congr_fun h₁ m
    have h₆ := DFunLike.congr_fun (alpha_pull (P := P) hp hθ) m
    rw [pull_apply] at h₅ h₆ ⊢
    simp only [sub_apply,neg_apply,smul_apply,h₅,h₆]
  · have h₅ : (fun i => axis b (a i)) = ![axis b (a 0),axis b (a 1)] := by
      funext i
      fin_cases i <;> rfl
    rw [h₅,key]
    simp only [sub_apply,neg_apply,smul_apply,two_apply,smul_eq_mul]
    rfl

end Curvature.Optical.MassiveShear
