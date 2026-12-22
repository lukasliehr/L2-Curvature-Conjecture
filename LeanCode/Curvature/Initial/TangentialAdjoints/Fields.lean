import Curvature.Initial.DiagonalFrame
import Curvature.Initial.TangentialAdjoints.Integral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The transverse differential operators

For `st:initial-dd:twice-lemma`, keep the two real vector fields
free of the constant frequency factors. Their phase derivatives
are constant on U. Their complex divergence operators preserve
compact support there and lose just one derivative.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Double
open Parabolic.Graph (Ambient)

variable {M : Metric} {U K : Set Ambient} {V : Ambient → Ambient} {F : Ambient → ℂ}

theorem zero_off_support {x : Ambient} (hx : x ∈ U \ support U F) : F x = 0 := by
  by_contra he
  exact hx.2 ⟨hx.1,subset_closure ⟨hx.1,he⟩⟩

theorem compact_of_zero_off (hk : IsCompact K) (hs : K ⊆ U)
    (hz : ∀ x ∈ U \ K, F x = 0) : IsCompact (support U F) ∧ support U F ⊆ K := by
  have he : closure (U ∩ Function.support F) ⊆ K := by
    refine closure_minimal (fun x hx => ?_) hk.isClosed
    by_contra hyn
    exact hx.2 (hz x ⟨hx.1,hyn⟩)
  rw [support,inter_eq_self_of_subset_right (he.trans hs)]
  exact ⟨hk.of_isClosed_subset isClosed_closure he,he⟩

theorem multiple_regular {n : ℕ∞ω} (hf : ContDiffOn ℝ n F U) (hv : ContDiffOn ℝ n V U) :
    ContDiffOn ℝ n (multiple F V).1 U ∧ ContDiffOn ℝ n (multiple F V).2 U :=
  ⟨(Complex.reCLM.contDiff.comp_contDiffOn hf).smul hv,
    (Complex.imCLM.contDiff.comp_contDiffOn hf).smul hv⟩

theorem multiple_zero {x : Ambient} (hf : F x = 0) (V : Ambient → Ambient) :
    (multiple F V).1 x = 0 ∧ (multiple F V).2 x = 0 := by
  simp [multiple,hf]

namespace Data
variable (D : Data M)

theorem U_subset : D.U ⊆ M.Ω := fun _ hx => hx.1

def A₁ (x : Ambient) := (D.second.a x / D.h x) • D.X x
def A₂ (x : Ambient) := (D.first.a x / D.h x) • D.Y x

def osc (x : Ambient) := Complex.exp (Complex.I * (D.Φ x : ℂ))

def adjoint₁ (B : Ambient → ℂ) := M.complexDiv (multiple B D.A₁)
def adjoint₂ (G : Ambient → ℂ) := M.complexDiv (multiple G D.A₂)

theorem A₁_regular : ContDiffOn ℝ 2 D.A₁ D.U :=
  ((D.second.a_regular.mono D.U_subset).div (D.h_regular.mono D.U_subset)
    (fun _ hx => hx.2.ne')).smul (D.X_regular.mono D.U_subset)

theorem A₂_regular : ContDiffOn ℝ 2 D.A₂ D.U :=
  ((D.first.a_regular.mono D.U_subset).div (D.h_regular.mono D.U_subset)
    (fun _ hx => hx.2.ne')).smul (D.Y_regular.mono D.U_subset)

theorem phase_derivative {x : Ambient} (hx : x ∈ M.Ω) (v : Ambient) :
    fderiv ℝ D.Φ x v = D.frequency * fderiv ℝ D.first.u x v -
      D.frequency' * fderiv ℝ D.second.u x v := by
  have hd := ((D.first.diff hx).hasFDerivAt.const_mul D.frequency).sub
    ((D.second.diff hx).hasFDerivAt.const_mul D.frequency')
  exact DFunLike.congr_fun hd.fderiv v

theorem phase_A₁ {x : Ambient} (hx : x ∈ D.U) :
    fderiv ℝ D.Φ x (D.A₁ x) = -D.frequency' := by
  rw [A₁,map_smul,smul_eq_mul,D.phase_derivative hx.1,D.X_u hx.1,D.X_u' hx.1,mul_zero]
  have ha := D.second.a_pos hx.1
  have hh := hx.2
  field_simp
  ring

theorem phase_A₂ {x : Ambient} (hx : x ∈ D.U) :
    fderiv ℝ D.Φ x (D.A₂ x) = D.frequency := by
  rw [A₂,map_smul,smul_eq_mul,D.phase_derivative hx.1,D.Y_u hx.1,D.Y_u' hx.1,mul_zero]
  have ha := D.first.a_pos hx.1
  have hh := hx.2
  field_simp
  ring

theorem osc_regular : ContDiffOn ℝ 1 D.osc D.U :=
  (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
    ((D.phase_regular.mono D.U_subset).of_le (by norm_num : (1:ℕ∞ω) ≤ 3)))).cexp

theorem osc_derivative {x : Ambient} (hx : x ∈ M.Ω) (v : Ambient) :
    fderiv ℝ D.osc x v = D.osc x * (Complex.I * (fderiv ℝ D.Φ x v : ℂ)) := by
  have hd := (D.phase_regular.contDiffAt (M.open_set.mem_nhds hx)).differentiableAt
    (by norm_num)
  have he := ((Complex.ofRealCLM.hasFDerivAt.comp x hd.hasFDerivAt).const_mul Complex.I).cexp
  change (fderiv ℝ (fun y => Complex.exp (Complex.I * (Complex.ofRealCLM ∘ D.Φ) y)) x) v = _
  rw [he.fderiv]
  rfl

theorem adjoint_regular {n : ℕ∞ω} (hn : n + 1 ≤ 2) (hv : ContDiffOn ℝ 2 V D.U)
    (hf : ContDiffOn ℝ (n + 1) F D.U) : ContDiffOn ℝ n (M.complexDiv (multiple F V)) D.U :=
  M.complexDiv_regular D.open_U D.U_subset hn (multiple_regular hf (hv.of_le hn)).1
    (multiple_regular hf (hv.of_le hn)).2

theorem adjoint_zero (hc : IsCompact (support D.U F)) (V : Ambient → Ambient)
    {x : Ambient} (hx : x ∈ D.U \ support D.U F) : M.complexDiv (multiple F V) x = 0 :=
  M.complexDiv_zero D.open_U hc (fun _ hy => multiple_zero (zero_off_support hy) V) hx

theorem adjoint_support (hc : IsCompact (support D.U F)) (V : Ambient → Ambient) :
    IsCompact (support D.U (M.complexDiv (multiple F V))) ∧
    support D.U (M.complexDiv (multiple F V)) ⊆ support D.U F :=
  compact_of_zero_off hc inter_subset_left fun _ hx => D.adjoint_zero hc V hx

theorem adjoint₁_compact (hf : ContDiffOn ℝ 2 F D.U) (hc : IsCompact (support D.U F)) :
    ContDiffOn ℝ 1 (D.adjoint₁ F) D.U ∧ IsCompact (support D.U (D.adjoint₁ F)) ∧
      support D.U (D.adjoint₁ F) ⊆ support D.U F :=
  ⟨D.adjoint_regular (by norm_num : (1:ℕ∞ω)+1 ≤ 2) D.A₁_regular hf,D.adjoint_support hc D.A₁⟩

end Data
end Curvature.Initial.Double
