import Curvature.Optical.MassiveShear.Differentiation.ScreenRules
import Curvature.Optical.MassiveShear.Residual.Outgoing

/-!
# The radial derivative of the expansion

For `st:fd116-2:transverse`. The expansion is a screen tensor of rank zero, the contraction of the
null form. The commutator of rank zero gives `D_Z d_Pτ = d_P(Zτ) - K_Z·d_Pτ`, and the trace of the
Riccati equation in a vacuum gives `|Lτ| ≤ |χ|² + √2|d||χ|`.
-/

open Set Module Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Bel.Null (Index axis)
open _root_.Curvature.Chart (Form)
open PhaseSlab (tau)

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A}

/-- The expansion as a screen tensor of rank zero. -/
def expansionT (P : PositivePhase D G O) (p : ℝ × M) (θ : A) : (ℝ × E) [×0]→L[ℝ] ℝ :=
  D.contract p 0 0 (two (P.jet p θ).chi)

/-- The radial derivative `Zτ` of the expansion as a screen tensor of rank zero. -/
def expansionZ (P : PositivePhase D G O) (p : ℝ × M) (θ : A) : (ℝ × E) [×0]→L[ℝ] ℝ :=
  radialD P (expansionT P) p θ

variable {P : PositivePhase D G O} {p : ℝ × M} {θ : A}

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] in
theorem expansionT_apply (p : ℝ × M) (θ : A) (m : Fin 0 → ℝ × E) :
    expansionT P p θ m = tau P p θ := by
  have h₀ : pairForm (two (P.jet p θ).chi) 0 0 m = (P.jet p θ).chi :=
    ContinuousLinearMap.ext fun X => ContinuousLinearMap.ext fun Y => rfl
  rw [expansionT,NormalSlab.contract,contr_apply,h₀]
  rfl

theorem expansionT_screen : P.ScreenField (expansionT P) := (chi_screen P).contract 0 0

theorem expansionZ_screen : P.ScreenField (expansionZ P) := radialD_screen expansionT_screen

variable (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O)
include hp hθ

/-- The derivative of the expansion in rank zero. -/
theorem expansion_along (X : ℝ × E) (m : Fin 0 → ℝ × E) :
    P.DP θ (fun q => expansionT P q θ) p X m = NormalSlab.diff J (fun q => tau P q θ) p X := by
  have h := trace_along hp hθ (chi_screen P) X
  have h₁ := congrArg (fun S : (ℝ × E) [×0]→L[ℝ] ℝ => S ![])
    (DP_contract hp hθ (chi_screen P) 0 0 X)
  have h₂ : (fun q => D.contract q 0 0 (two (P.jet q θ).chi) ![]) = fun q => tau P q θ :=
    funext fun q => expansionT_apply q θ ![]
  rw [h₂] at h
  rw [h,Subsingleton.elim m ![]]
  exact h₁

/-- The gradient of the expansion as the derivative in rank zero. -/
theorem nabla_expansion : P.nabla θ (fun q => expansionT P q θ) p =
    one (P.gradP θ (fun q => tau P q θ) p) := by
  ext m
  rw [nabla_apply,expansion_along hp hθ]
  rfl

/-- `D_Z d_Pτ = d_P(Zτ) - K_Z·d_Pτ` in an orthonormal pair. -/
theorem radial_gradient (hv : D.Vacuum) {e : Index → ℝ × E} (h : P.ScreenPair p θ e) (a : Index) :
    P.DP θ (fun q => one (P.gradP θ (fun q => tau P q θ) q)) p (radial P θ p) ![e a] =
      P.DP θ (fun q => expansionZ P q θ) p (e a) ![] -
        ∑ c, KZ P p θ (e a) (e c) * P.gradP θ (fun q => tau P q θ) p (e c) := by
  have hL := P.laws hp hθ
  have hc := radialCommutator_apply hp hθ hv (expansionT_screen (P := P)) ![e a]
  have h₁ : radialCommutator P (expansionT P) p θ ![e a] =
      P.DP θ (fun q => one (P.gradP θ (fun q => tau P q θ) q)) p (radial P θ p) ![e a] -
        P.DP θ (fun q => expansionZ P q θ) p (e a) ![] := by
    rw [radialCommutator,sub_apply,nabla_apply,
      DP_congr hp (fun q hq => nabla_expansion (P := P) hq hθ) (radial P θ p)]
    refine congrArg _ ?_
    change P.DP θ _ p (P.proj p θ (e a)) (Fin.tail ![e a]) = _
    rw [h.fix hp hθ,Subsingleton.elim (Fin.tail ![e a]) ![]]
    rfl
  have hK (Y : ℝ × E) : KZ P p θ (e a) (P.proj p θ Y) = KZ P p θ (e a) Y :=
    congrArg (P.b p θ * ·) (hL.theta_proj_right (e a) Y)
  have h₂ : P.DP θ (fun q => expansionT P q θ) p (D.sharp p (KZ P p θ (e a))) (Fin.tail ![e a]) =
      ∑ c, KZ P p θ (e a) (e c) * P.gradP θ (fun q => tau P q θ) p (e c) := by
    rw [expansion_along hp hθ,h.sharp hp hθ hK,map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul,smul_eq_mul]
    refine congrArg _ ?_
    change _ = NormalSlab.diff J _ p (P.proj p θ (e c))
    rw [h.fix hp hθ]
  rw [h₁] at hc
  rw [Finset.univ_eq_empty,Finset.sum_empty,sub_zero] at hc
  have h₃ := h₂
  change P.DP θ (fun q => expansionT P q θ) p (D.sharp p (KZ P p θ (![e a] 0))) _ = _ at h₃
  rw [h₃] at hc
  linarith

/-- The radial derivative of the expansion in the null frame. -/
theorem expansionZ_apply : expansionZ P p θ ![] = P.b p θ / 2 *
    (NormalSlab.diff J (fun q => tau P q θ) p (P.L p θ) -
      NormalSlab.diff J (fun q => tau P q θ) p (P.B p θ)) := by
  rw [expansionZ,radialD,expansion_along hp hθ,← map_sub]
  have h : P.L p θ - P.B p θ = (2:ℝ) • P.N p θ := by
    change D.T p + P.N p θ - (D.T p - P.N p θ) = _
    module
  rw [h,radial,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

/-- The derivative of the expansion is the trace of the one of the null form. -/
theorem expansion_trace {e : Index → ℝ × E} (h : P.ScreenPair p θ e) (X : ℝ × E) :
    NormalSlab.diff J (fun q => tau P q θ) p X =
      ∑ a, P.DP θ (fun q => two (P.jet q θ).chi) p X ![e a,e a] := by
  have h₇ := trace_along hp hθ (chi_screen P) X
  have h₈ : (fun q => D.contract q 0 0 (two (P.jet q θ).chi) ![]) = fun q => tau P q θ :=
    funext fun q => expansionT_apply q θ ![]
  rw [h₈,contract_pair hp hθ h (DP_pull hp hθ _ X)] at h₇
  rw [h₇]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine congrArg (fun m => P.DP θ (fun q => two (P.jet q θ).chi) p X m) (funext fun i => ?_)
  fin_cases i <;> rfl

/-- The outgoing derivative of the expansion in a vacuum. -/
theorem expansion_outgoing (hv : D.Vacuum) :
    |NormalSlab.diff J (fun q => tau P q θ) p (P.L p θ)| ≤
      P.size p θ (two (P.jet p θ).chi) ^ 2 +
        √2 * (|(P.jet p θ).d| * P.size p θ (two (P.jet p θ).chi)) := by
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
  obtain ⟨h₂,h₃⟩ := alpha_frame hp hθ hv h
  have h₄ : (P.jet p θ).chi (axis b 1) (axis b 0) = (P.jet p θ).chi (axis b 0) (axis b 1) :=
    hL.chi_symm _ _
  have hz := hs.size_two hp hθ (P.jet p θ).chi
  have h₅ : P.size p θ (two (P.jet p θ).chi) ^ 2 =
      ∑ a, ∑ c, (P.jet p θ).chi (axis b a) (axis b c) ^ 2 := by
    rw [hz,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have h₆ := expansion_trace hp hθ hs (P.L p θ)
  have h₈ := P.size_nonneg (p := p) (θ := θ) (two (P.jet p θ).chi)
  rw [h₆]
  simp only [hr,Fin.sum_univ_two,h₃,h₄] at h₅ ⊢
  set x := (P.jet p θ).chi (axis b 0) (axis b 0)
  set y := (P.jet p θ).chi (axis b 0) (axis b 1)
  set z := (P.jet p θ).chi (axis b 1) (axis b 1)
  set s := P.size p θ (two (P.jet p θ).chi)
  have h₉ : |x + z| ≤ √2 * s := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,Real.sq_sqrt zero_le_two,h₅]
    nlinarith [sq_nonneg (x-z),sq_nonneg y]
  have h₁₀ : -(x*x+y*y) - (P.jet p θ).d*x - P.alpha p θ (axis b 0) (axis b 0) +
      (-(y*y+z*z) - (P.jet p θ).d*z - -P.alpha p θ (axis b 0) (axis b 0)) =
        -(s^2) - (P.jet p θ).d*(x+z) := by
    rw [h₅]
    ring
  rw [h₁₀]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg,abs_of_nonneg (sq_nonneg s),abs_mul]
  refine add_le_add le_rfl ?_
  calc |(P.jet p θ).d| * |x+z| ≤ |(P.jet p θ).d| * (√2*s) :=
        mul_le_mul_of_nonneg_left h₉ (abs_nonneg _)
    _ = √2 * (|(P.jet p θ).d| * s) := by ring

end Curvature.Optical.MassiveShear
