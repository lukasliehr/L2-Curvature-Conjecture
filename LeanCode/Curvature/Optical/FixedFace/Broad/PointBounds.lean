import Curvature.Optical.AngularGeometry.Transported
import Curvature.Optical.FixedFace.Broad.Observer

/-!
# Pointwise bounds for the first angular derivatives

Steps 2 and 3 of `st:first-angular:broad-transfer:main` at a point of the slab, caps included. With
`W = d_ωN`, `C = 𝔡χ`, `Z = 𝔡ζ` and `q = d_ωb`, the full angular derivatives of χ and ζ, the
derivative of W in the directions `L`, `B` and X, and the derivatives of q are bounded by the
induced norms of the screen fields. The observer norm of N is one and that of L is `√2`.
-/

open Finset Module Manifold IsManifold
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.FixedFace

open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Bel.Null (Index axis)
open Chart (Form)
open PhaseSlab (vsize)

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O}
    {p : ℝ × M} {θ : A}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem complete_model : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] complete_model

/-! ### Screen fields -/

variable (P) in
/-- The null form χ is a screen field at all angles. -/
theorem chi_field : P.ScreenField (fun p θ => two (P.jet p θ).chi) where
  smooth := JointTensor.of fun _ hψ => ⟨_,fun _ hθ => comp_chi hψ hθ⟩
  screen p hp θ hθ := ContinuousMultilinearMap.ext fun m => by
    change (P.jet p θ).chi ((P.jet p θ).proj (m 0)) ((P.jet p θ).proj (m 1)) = _
    rw [(P.laws hp hθ).chi_proj_left,(P.laws hp hθ).chi_proj_right]
    rfl

variable (P) in
/-- The covector ζ is a screen field at all angles. -/
theorem zeta_field : P.ScreenField (fun p θ => one (P.jet p θ).zeta) where
  smooth := JointTensor.of fun _ hψ => ⟨_,fun _ hθ => comp_zeta hψ hθ⟩
  screen _ hp _ hθ := ContinuousMultilinearMap.ext fun m => (P.laws hp hθ).zeta_proj (m 0)

variable (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) (ϑ : TangentSpace 𝓘(ℝ,G) θ)
include hp hθ

/-- `d_ω a = 𝔡a - a(W)N♭` for a screen covector `a`. -/
theorem angular_covector {a : ℝ × M → A → (ℝ × E) →L[ℝ] ℝ}
    (ha : P.ScreenField (fun p θ => one (a p θ))) : angular G (a p) θ ϑ =
      P.dang₁ p (a p) θ ϑ - a p θ (P.W p θ ϑ) • D.metric p (P.N p θ) := by
  have hf := ha.fibre₁ hp hθ
  have hv := hf.value θ (preferred_angle hθ)
  have hS := ha.screen₁ (P := P) (p := p) (θ := θ)
  have hq := mem_point (P := P) hp hθ
  refine ContinuousLinearMap.ext fun X => ?_
  have h := LocalOptics.dot_split (Θ := G) ϑ hS hq ![X]
  rw [Patch.dot_map (Θ := G) ϑ one hS.smooth_one hq] at h
  simp only [Fin.sum_univ_one] at h
  rw [hf.angular ϑ hp hθ,hf.dang₁ ϑ hp hθ,W_at ϑ hp hθ,N_at hp hθ,metric_at (P := P) hp hθ,hv]
  exact h.trans (congrArg₂ (· - ·) (unone_apply _ X).symm ((mul_comm _ _).trans
    (congrArg₂ (· * ·) rfl ((P.optical p θ).symm _ hq.1 X _))))

theorem dzeta_proj (X : ℝ × E) : P.dzeta p θ ϑ (P.proj p θ X) = P.dzeta p θ ϑ X := by
  simp only [dzeta,dang₁,dang,unone_apply,pull_apply]
  refine congrArg _ (funext fun i => ?_)
  rw [Subsingleton.elim i 0]
  exact (P.laws hp hθ).proj_proj X

/-! ### The full angular derivatives -/

/-- `|d_ωχ| ≤ |C| + 2|W||χ|` in the observer norm. -/
theorem turn_chi_le : PhaseSlab.size D p (two (angular G (fun θ => (P.jet p θ).chi) θ ϑ)) ≤
    P.size p θ (two (P.dchi p θ ϑ)) + 2 * √(D.metric p (P.W p θ ϑ) (P.W p θ ϑ)) *
      P.size p θ (two (P.jet p θ).chi) := by
  have hL := P.laws hp hθ
  obtain ⟨b,-,-,hb,-⟩ := observer_frame (P := P) hp hθ
  have hW := W_screen (P := P) hp hθ ϑ
  let a := (P.jet p θ).chi (P.W p θ ϑ)
  let n := D.metric p (P.N p θ)
  have h : two (angular G (fun θ => (P.jet p θ).chi) θ ϑ) =
      two (P.dchi p θ ϑ) - two (n.smulRight a) - two (a.smulRight n) :=
    ContinuousMultilinearMap.ext fun m => angular_symmetric hp hθ ϑ (chi_field P)
      (hL.chi_symm) (m 0) (m 1)
  have ha : PhaseSlab.size D p (one a) ≤ √(D.metric p (P.W p θ ϑ) (P.W p θ ϑ)) *
      P.size p θ (two (P.jet p θ).chi) :=
    (size_one_screen hp hθ fun X => hL.chi_proj_right _ X).trans_le (hb.row_le hp hθ hW _)
  have hn : PhaseSlab.size D p (one n) = 1 := size_normal hp hθ
  rw [h,sub_eq_add_neg,sub_eq_add_neg,← size_two_screen hp hθ (dchi_left hp hθ ϑ)
    (dchi_right hp hθ ϑ)]
  refine (PhaseSlab.size_add D _ _).trans ?_
  refine (add_le_add_left (PhaseSlab.size_add D _ _) _).trans ?_
  rw [PhaseSlab.size_neg,PhaseSlab.size_neg,size_product hp,size_product hp,hn]
  linarith

/-- `|d_ωζ| ≤ |Z| + |W||ζ|` in the observer norm. -/
theorem turn_zeta_le : PhaseSlab.size D p (one (angular G (fun θ => (P.jet p θ).zeta) θ ϑ)) ≤
    P.size p θ (one (P.dzeta p θ ϑ)) + √(D.metric p (P.W p θ ϑ) (P.W p θ ϑ)) *
      P.size p θ (one (P.jet p θ).zeta) := by
  obtain ⟨b,-,-,hb,-⟩ := observer_frame (P := P) hp hθ
  have hW := W_screen (P := P) hp hθ ϑ
  have h : one (angular G (fun θ => (P.jet p θ).zeta) θ ϑ) = one (P.dzeta p θ ϑ) +
      (-(P.jet p θ).zeta (P.W p θ ϑ)) • one (D.metric p (P.N p θ)) :=
    ContinuousMultilinearMap.ext fun m => by
      rw [angular_covector hp hθ ϑ (zeta_field P)]
      change P.dzeta p θ ϑ (m 0) - _ * D.metric p (P.N p θ) (m 0) = _ + -_ * _
      rw [neg_mul,← sub_eq_add_neg]
      rfl
  rw [h,← size_one_screen hp hθ (dzeta_proj hp hθ ϑ)]
  refine (PhaseSlab.size_add D _ _).trans (add_le_add_right ?_ _)
  rw [PhaseSlab.size_smul,size_normal hp hθ,mul_one,abs_neg]
  exact hb.value_le hp hθ hW _

/-- `|d_ω d| ≤ |W|(|κ|+|κ̄|)`. -/
theorem turn_d_le : |angular G (fun θ => (P.jet p θ).d) θ ϑ| ≤
    √(D.metric p (P.W p θ ϑ) (P.W p θ ϑ)) *
      (P.size p θ (one (P.jet p θ).kappa) + P.size p θ (one (P.jet p θ).U)) := by
  obtain ⟨b,-,-,hb,-⟩ := observer_frame (P := P) hp hθ
  have hW := W_screen (P := P) hp hθ ϑ
  rw [angular_d hp hθ,mul_add]
  exact (abs_add_le _ _).trans (add_le_add (hb.value_le hp hθ hW _) (hb.value_le hp hθ hW _))

/-! ### The derivative of the angular normal -/

/-- `|D_LW| ≤ |W|(|χ|+|d|+√2|κ̄|)`. -/
theorem outgoing_le : vsize D p (D.cov p (fun p => P.W p θ ϑ) (P.L p θ)) ≤
    √(D.metric p (P.W p θ ϑ) (P.W p θ ϑ)) * (P.size p θ (two (P.jet p θ).chi) +
      |(P.jet p θ).d| + √2 * P.size p θ (one (P.jet p θ).U)) := by
  have hL := P.laws hp hθ
  obtain ⟨b,-,-,hb,-⟩ := observer_frame (P := P) hp hθ
  have hW := W_screen (P := P) hp hθ ϑ
  have h₁ : vsize D p (D.sharp p ((P.jet p θ).chi (P.W p θ ϑ))) ≤ _ :=
    (vsize_sharp hp hθ fun X => hL.chi_proj_right _ X).trans_le (hb.row_le hp hθ hW _)
  have h₂ := vsize_smul D hp (P.jet p θ).d (P.W p θ ϑ)
  have h₃ := vsize_smul D hp ((P.jet p θ).U (P.W p θ ϑ)) (P.L p θ)
  have h₄ := mul_le_mul_of_nonneg_right (hb.value_le hp hθ hW (P.jet p θ).U) (Real.sqrt_nonneg 2)
  rw [vsize_screen hp hθ hW] at h₂
  rw [vsize_L hp hθ] at h₃
  rw [transport_W hp hθ]
  refine (vsize_sub D hp _ _).trans ((add_le_add_left (vsize_sub D hp _ _) _).trans ?_)
  rw [vsize_neg D hp,h₂,h₃]
  linarith

/-- `|D_BW| ≤ 2|Z| + |W|(|χ|+|ν|+√2(|κ|+|a_P|)+2|ζ|)`. -/
theorem incoming_le : vsize D p (D.cov p (fun p => P.W p θ ϑ) (P.B p θ)) ≤
    2 * P.size p θ (one (P.dzeta p θ ϑ)) + √(D.metric p (P.W p θ ϑ) (P.W p θ ϑ)) *
      (P.size p θ (two (P.jet p θ).chi) + |(P.jet p θ).nu| +
        √2 * (P.size p θ (one (P.jet p θ).kappa) + P.size p θ (one (P.jet p θ).v)) +
          2 * P.size p θ (one (P.jet p θ).zeta)) := by
  have hL := P.laws hp hθ
  obtain ⟨b,-,-,hb,-⟩ := observer_frame (P := P) hp hθ
  have hW := W_screen (P := P) hp hθ ϑ
  have h₀ := vsize_smul D hp 2 (D.sharp p (P.dzeta p θ ϑ))
  have h₁ : vsize D p (D.sharp p ((P.jet p θ).chi (P.W p θ ϑ))) ≤ _ :=
    (vsize_sharp hp hθ fun X => hL.chi_proj_right _ X).trans_le (hb.row_le hp hθ hW _)
  have h₂ := vsize_smul D hp (P.jet p θ).nu (P.W p θ ϑ)
  have h₃ := vsize_smul D hp ((P.jet p θ).kappa (P.W p θ ϑ) + (P.jet p θ).v (P.W p θ ϑ)) (P.L p θ)
  have h₄ := vsize_smul D hp (2 * (P.jet p θ).zeta (P.W p θ ϑ)) (P.N p θ)
  have h₅ := mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add
    (hb.value_le hp hθ hW (P.jet p θ).kappa) (hb.value_le hp hθ hW (P.jet p θ).v)))
      (Real.sqrt_nonneg 2)
  have h₆ := hb.value_le hp hθ hW (P.jet p θ).zeta
  rw [vsize_sharp hp hθ (dzeta_proj hp hθ ϑ),abs_two] at h₀
  rw [vsize_screen hp hθ hW] at h₂
  rw [vsize_L hp hθ] at h₃
  rw [vsize_N hp hθ,abs_mul,abs_two,mul_one] at h₄
  rw [incoming_W hp hθ]
  refine (vsize_sub D hp _ _).trans ((add_le_add_left ((vsize_add D hp _ _).trans
    (add_le_add_left ((vsize_add D hp _ _).trans
      (add_le_add_left (vsize_add D hp _ _) _)) _)) _).trans ?_)
  rw [h₀,h₂,h₃,h₄]
  linarith

/-- `|D_XW| ≤ |X|(|C|+|W|(|κ|+|ζ|+|χ|+√2|k_P|))` for screen vectors X. -/
theorem section_le {X : ℝ × E} (hX : P.proj p θ X = X) :
    vsize D p (D.cov p (fun p => P.W p θ ϑ) X) ≤ √(D.metric p X X) *
      (P.size p θ (two (P.dchi p θ ϑ)) + √(D.metric p (P.W p θ ϑ) (P.W p θ ϑ)) *
        (P.size p θ (one (P.jet p θ).kappa) + P.size p θ (one (P.jet p θ).zeta) +
          P.size p θ (two (P.jet p θ).chi) + √2 * P.size p θ (two (P.jet p θ).eta))) := by
  have hL := P.laws hp hθ
  obtain ⟨b,-,-,hb,-⟩ := observer_frame (P := P) hp hθ
  have hW := W_screen (P := P) hp hθ ϑ
  have hw := Real.sqrt_nonneg (D.metric p (P.W p θ ϑ) (P.W p θ ϑ))
  have h₀ : vsize D p (D.sharp p (P.dchi p θ ϑ X)) ≤ _ :=
    (vsize_sharp hp hθ fun Y => dchi_right hp hθ ϑ X Y).trans_le (hb.row_le hp hθ hX _)
  have h₁ := vsize_smul D hp ((P.jet p θ).kappa X) (P.W p θ ϑ)
  have h₂ := vsize_smul D hp (D.metric p X (P.W p θ ϑ)) (D.sharp p (P.jet p θ).zeta)
  have h₃ := vsize_smul D hp ((P.jet p θ).chi X (P.W p θ ϑ)) (P.N p θ)
  have h₄ := vsize_smul D hp ((P.jet p θ).eta X (P.W p θ ϑ)) (P.L p θ)
  have hs (S : Form (ℝ × E)) : |S X (P.W p θ ϑ)| ≤ √(D.metric p (P.W p θ ϑ) (P.W p θ ϑ)) *
      (√(D.metric p X X) * P.size p θ (two S)) :=
    (hb.value_le hp hθ hW (S X)).trans (mul_le_mul_of_nonneg_left (hb.row_le hp hθ hX S) hw)
  have hm : |D.metric p X (P.W p θ ϑ)| ≤
      √(D.metric p (P.W p θ ϑ) (P.W p θ ϑ)) * √(D.metric p X X) := by
    have h := hb.value_le hp hθ hW (D.metric p X)
    rwa [size_flat hp hθ ((P.plane_proj hp hθ).mpr hX) hb] at h
  have h₅ := mul_le_mul_of_nonneg_right (hb.value_le hp hθ hX (P.jet p θ).kappa) hw
  have h₆ := mul_le_mul_of_nonneg_right hm (P.size_nonneg (p := p) (θ := θ) (one (P.jet p θ).zeta))
  have h₇ := hs (P.jet p θ).chi
  have h₈ := mul_le_mul_of_nonneg_right (hs (P.jet p θ).eta) (Real.sqrt_nonneg 2)
  rw [vsize_screen hp hθ hW] at h₁
  rw [vsize_sharp hp hθ fun Y => hL.zeta_proj Y] at h₂
  rw [vsize_N hp hθ,mul_one] at h₃
  rw [vsize_L hp hθ] at h₄
  rw [section_W hp hθ ϑ hX]
  refine (vsize_sub D hp _ _).trans ((add_le_add_left ((vsize_sub D hp _ _).trans
    (add_le_add_left ((vsize_sub D hp _ _).trans
      (add_le_add_left (vsize_sub D hp _ _) _)) _)) _).trans ?_)
  rw [h₁,h₂,h₃,h₄]
  linarith

/-! ### The angular derivative of the lapse -/

/-- `Lq = -dq - b(ζ+κ̄)(W)` gives `|Lq| ≤ |d||q| + b|W|(|ζ|+|κ̄|)`. -/
theorem rate_le : |diff J (fun p => P.bdot p θ ϑ) p (P.L p θ)| ≤
    |(P.jet p θ).d| * |P.bdot p θ ϑ| + P.b p θ * (√(D.metric p (P.W p θ ϑ) (P.W p θ ϑ)) *
      (P.size p θ (one (P.jet p θ).zeta) + P.size p θ (one (P.jet p θ).U))) := by
  obtain ⟨b,-,-,hb,-⟩ := observer_frame (P := P) hp hθ
  have hW := W_screen (P := P) hp hθ ϑ
  have hb₀ : 0 ≤ P.b p θ := (P.b_pos hp hθ).le
  rw [transport_bdot hp hθ]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg,abs_mul,abs_mul,abs_of_nonneg hb₀,mul_add (√_)]
  gcongr
  exact (abs_add_le _ _).trans (add_le_add (hb.value_le hp hθ hW _) (hb.value_le hp hθ hW _))

/-- `|∇̸q| ≤ |W|(|Nb|+b|δ|) + |q|(|ζ|+|κ|) + b(|Z|+|W||k_P|)`. -/
theorem slope_le : P.size p θ (one (P.gradP θ (fun p => P.bdot p θ ϑ) p)) ≤
    √(D.metric p (P.W p θ ϑ) (P.W p θ ϑ)) * (|diff J (fun p => P.b p θ) p (P.N p θ)| +
        P.b p θ * |(P.jet p θ).delta|) +
      |P.bdot p θ ϑ| * (P.size p θ (one (P.jet p θ).zeta) + P.size p θ (one (P.jet p θ).kappa)) +
        P.b p θ * (P.size p θ (one (P.dzeta p θ ϑ)) + √(D.metric p (P.W p θ ϑ) (P.W p θ ϑ)) *
          P.size p θ (two (P.jet p θ).eta)) := by
  obtain ⟨b,-,-,hb,-⟩ := observer_frame (P := P) hp hθ
  have hW := W_screen (P := P) hp hθ ϑ
  have hb₀ : 0 ≤ P.b p θ := (P.b_pos hp hθ).le
  let W := one (D.metric p (P.W p θ ϑ))
  let c := diff J (fun p => P.b p θ) p (P.N p θ) + P.b p θ * (P.jet p θ).delta
  have h : one (P.gradP θ (fun p => P.bdot p θ ϑ) p) = c • W +
      P.bdot p θ ϑ • (one (P.jet p θ).zeta - one (P.jet p θ).kappa) +
        P.b p θ • (one (P.dzeta p θ ϑ) - one ((P.jet p θ).eta (P.W p θ ϑ))) := by
    rw [gradP_bdot hp hθ]
    rfl
  have hc : |c| ≤ |diff J (fun p => P.b p θ) p (P.N p θ)| + P.b p θ * |(P.jet p θ).delta| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_of_nonneg hb₀])
  have hw : P.size p θ W = √(D.metric p (P.W p θ ϑ) (P.W p θ ϑ)) :=
    size_flat hp hθ ((P.plane_proj hp hθ).mpr hW) hb
  rw [h]
  refine (P.size_add _ _).trans (add_le_add ((P.size_add _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [P.size_smul,hw,mul_comm]
    exact mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg _)
  · rw [P.size_smul]
    exact mul_le_mul_of_nonneg_left (P.size_sub _ _) (abs_nonneg _)
  · rw [P.size_smul,abs_of_nonneg hb₀]
    exact mul_le_mul_of_nonneg_left ((P.size_sub _ _).trans
      (add_le_add_right (hb.row_le hp hθ hW _) _)) hb₀

end Curvature.Optical.FixedFace
