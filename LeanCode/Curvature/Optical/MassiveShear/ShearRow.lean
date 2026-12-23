import Curvature.Optical.MassiveShear.BlockRules
import Curvature.Optical.MassiveShear.IncomingRow

/-!
# The incoming row of the trace-free shear in a frame

For `st:fd116-2:incoming`. The trace-free shear is the symmetric trace-free part of the null form,
and this projection commutes with the screen derivative. In vacuum the curvature in the incoming
row of the null form has a pure trace as its symmetric part, so it drops.
-/

open Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Bel.Null (Index)
open Chart (Form)
open PhaseSlab (chiHat tau)

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O)
    {p : ℝ × M} {θ : A}

/-- The null form is a screen field. -/
theorem chi_screen : P.ScreenField fun p θ => two (P.jet p θ).chi where
  smooth := .of fun _ hψ => ⟨_,fun _ hθ => comp_chi hψ hθ⟩
  screen p hp θ hθ := ContinuousMultilinearMap.ext fun m => by
    change (P.jet p θ).chi ((P.jet p θ).proj (m 0)) ((P.jet p θ).proj (m 1)) = _
    rw [(P.laws hp hθ).chi_proj_left,(P.laws hp hθ).chi_proj_right]
    rfl

/-- The second fundamental form of the slices is a screen field on the sections. -/
theorem eta_screen : P.ScreenField fun p θ => two (P.jet p θ).eta where
  smooth := .of fun _ hψ => ⟨_,fun _ hθ => comp_eta hψ hθ⟩
  screen p hp θ hθ := ContinuousMultilinearMap.ext fun m => by
    change (P.jet p θ).eta ((P.jet p θ).proj (m 0)) ((P.jet p θ).proj (m 1)) = _
    rw [(P.laws hp hθ).eta_proj_left,(P.laws hp hθ).eta_proj_right]
    rfl

/-- The torsion covector is a screen field. -/
theorem zeta_screen : P.ScreenField fun p θ => one (P.jet p θ).zeta where
  smooth := .of fun _ hψ => ⟨_,fun _ hθ => comp_zeta hψ hθ⟩
  screen _ hp _ hθ := ContinuousMultilinearMap.ext fun m => (P.laws hp hθ).zeta_proj (m 0)

variable {P} in
/-- A screen field is a screen tensor at each angle. -/
theorem screen_tensor {r : ℕ} {T : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ} (hT : P.ScreenField T)
    (hθ : θ ∈ O) : P.ScreenTensor θ fun p => T p θ :=
  ⟨(hT.smooth.comp (chart_mem_maximalAtlas θ) (preferred_angle hθ)).regular (preferred_angle hθ),
    fun p hp => hT.screen p hp θ hθ⟩

/-- The trace-free shear is the symmetric trace-free part of the null form. -/
theorem chiHat_stf (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    two (chiHat P p θ) = (P.jet p θ).stf (two (P.jet p θ).chi) := by
  have h₀ : pairForm (two (P.jet p θ).chi) 0 0 ![] = (P.jet p θ).chi :=
    ContinuousLinearMap.ext fun X => ContinuousLinearMap.ext fun Y => rfl
  have h : contr (P.jet p θ).g 0 0 (two (P.jet p θ).chi) ![] = tau P p θ := by
    rw [contr_apply,h₀]
    rfl
  ext m
  rw [Jet.stf,h]
  simp only [smul_apply,sub_apply,add_apply,swap_apply]
  change (P.jet p θ).chi (m 0) (m 1) - tau P p θ / 2 * (P.jet p θ).gamma (m 0) (m 1) =
    2⁻¹ * ((P.jet p θ).chi (m 0) (m 1) + (P.jet p θ).chi (m 1) (m 0) -
      tau P p θ * (P.jet p θ).gamma (m 0) (m 1))
  rw [(P.laws hp hθ).chi_symm (m 1) (m 0)]
  ring

/-- The trace-free shear is a screen field. -/
theorem chiHat_screen : P.ScreenField fun p θ => two (chiHat P p θ) where
  smooth := .of fun ψ hψ => ⟨_,fun θ hθ => {
    smooth := (AngularGeometry.PositivePhase.Tensor.stf (chi_screen P) hψ hθ).smooth
    value := fun χ hχ p hp hx => (chiHat_stf P hp hθ.2).trans
      ((AngularGeometry.PositivePhase.Tensor.stf (chi_screen P) hψ hθ).value χ hχ p hp hx) }⟩
  screen p hp θ hθ := by
    rw [chiHat_stf P hp hθ]
    exact (chi_screen P).stf.screen p hp θ hθ

/-- The terms of the incoming row before the trace-free projection. -/
def rowSource (p : ℝ × M) (θ : A) (e : Index → ℝ × E) (a c : Index) : ℝ :=
  2 * P.DP θ (fun q => one (P.jet q θ).zeta) p (e a) ![e c] + P.rowB p θ e a c

variable {P}

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] in
/-- The screen derivative depends on the values on the slab alone. -/
theorem DP_congr {r : ℕ} {T T' : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ} (hp : p.1 ∈ J.carrier)
    (h : ∀ q : ℝ × M, q.1 ∈ J.carrier → T q = T' q) (X : ℝ × E) :
    P.DP θ T p X = P.DP θ T' p X := by
  have h' : D.covT p (fun q => AngularGeometry.pull (P.proj q θ) (T q)) =
      D.covT p fun q => AngularGeometry.pull (P.proj q θ) (T' q) :=
    NormalSlab.covT_congr D (fun q hq => congrArg _ (h q hq)) hp
  rw [PositivePhase.DP,h',PositivePhase.DP]

theorem DP_pull {r : ℕ} (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O)
    (T : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ) (X : ℝ × E) :
    AngularGeometry.pull (P.proj p θ) (P.DP θ T p X) = P.DP θ T p X :=
  ContinuousMultilinearMap.ext fun m => DP_proj hp hθ T X m

/-- In vacuum the incoming derivative of the shear is the trace-free part of `2d_Pζ` and
products. -/
theorem shear_incoming (hv : D.Vacuum) (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) {e : Index → ℝ × E}
    (h : P.ScreenPair p θ e) (a c : Index) :
    P.DP θ (fun q => two (chiHat P q θ)) p (P.B p θ) ![e a,e c] =
      (rowSource P p θ e a c + rowSource P p θ e c a -
        if a = c then ∑ b, rowSource P p θ e b b else 0) / 2 := by
  have h₀ : P.DP θ (fun q => two (chiHat P q θ)) p (P.B p θ) =
      (P.jet p θ).stf (P.DP θ (fun q => two (P.jet q θ).chi) p (P.B p θ)) := by
    rw [← DP_stf hp hθ (chi_screen P) (P.B p θ)]
    exact DP_congr hp (fun q hq => chiHat_stf P hq hθ) _
  have hT := DP_pull (P := P) hp hθ (fun q => two (P.jet q θ).chi) (P.B p θ)
  obtain ⟨ρ,hρ⟩ := curvature_cross (P := P) hp hθ hv
  have hx (a c : Index) : P.DP θ (fun q => two (P.jet q θ).chi) p (P.B p θ) ![e a,e c] =
      rowSource P p θ e a c + D.four p (P.B p θ) (e a) (e c) (P.L p θ) := by
    have h₁ := chi_B (P := P) hp hθ (e a) (e c)
    have h₂ : D.mul p ((2:ℝ) • (P.jet p θ).eta + (P.jet p θ).chi) (P.jet p θ).chi (e a) (e c) =
        ∑ b, (2 * (P.jet p θ).eta (e a) (e b) + (P.jet p θ).chi (e a) (e b)) *
          (P.jet p θ).chi (e b) (e c) := by
      change (P.jet p θ).chi (D.sharp p (((2:ℝ) • (P.jet p θ).eta + (P.jet p θ).chi) (e a)))
        (e c) = _
      rw [h.sharp hp hθ fun X => ?_]
      · simp only [map_sum,map_smul,sum_apply,smul_apply,add_apply,smul_eq_mul]
      · change 2 * (P.jet p θ).eta (e a) ((P.jet p θ).proj X) +
          (P.jet p θ).chi (e a) ((P.jet p θ).proj X) = _
        rw [(P.laws hp hθ).eta_proj_right,(P.laws hp hθ).chi_proj_right]
        rfl
    rw [h.fix hp hθ,h.fix hp hθ,h₂] at h₁
    have h₃ : P.DP₂ θ (fun q => (P.jet q θ).chi) p (P.B p θ) (e a) (e c) =
        P.DP θ (fun q => two (P.jet q θ).chi) p (P.B p θ) ![e a,e c] := untwo_apply _ _ _
    have h₄ : P.DP₁ θ (fun q => (P.jet q θ).zeta) p (e a) (e c) =
        P.DP θ (fun q => one (P.jet q θ).zeta) p (e a) ![e c] := unone_apply _ _
    rw [h₃,h₄] at h₁
    rw [h₁,rowSource,PositivePhase.rowB]
    ring
  rw [h₀,stf_pair hp hθ h hT]
  simp only [hx,Finset.sum_add_distrib]
  have h₁ := hρ (e a) (e c) (h.fix hp hθ a) (h.fix hp hθ c)
  have h₂ (b : Index) := hρ (e b) (e b) (h.fix hp hθ b) (h.fix hp hθ b)
  simp only [h.pair,if_true] at h₁ h₂
  have h₃ : ∑ b, D.four p (P.B p θ) (e b) (e b) (P.L p θ) = ρ := by
    simp only [Fin.sum_univ_two]
    linarith [h₂ 0,h₂ 1]
  rw [h₃]
  split_ifs at h₁ ⊢ <;> linarith

end Curvature.Optical.MassiveShear
