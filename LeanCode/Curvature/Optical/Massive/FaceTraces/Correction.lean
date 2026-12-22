import Curvature.Optical.Massive.FaceTraces.Ordinary
import Curvature.Optical.Massive.FaceTraces.Half
import Curvature.Optical.Massive.FaceTraces.Matrix
import Curvature.Optical.Massive.FaceTraces.Neumann

/-!
# The two perturbative estimates

The correction maps use only the fibre norms of the contraction
and of the fixed endomorphism. The pivot estimate uses Hölder.
The half-order estimate uses the bounded chart representative of
the ordinary inverse as a multiplier.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.FaceTraces

open Sharp (X Cutoff)
open Sobolev (L2Class Hs Gradient HasWeakGradient)
open Slice (half ChartEstimate)
open Graph (read Models)
attribute [local instance] InnerProductSpace.complexToReal

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 650000

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] {C₀ h η C K s : ℝ} {D : Block W}
    {P : Small C₀ h η} (M : Models D P C) (Λ : G W →L[ℂ] G W)

def L (z : Z) := grad M - (Λ.compLpL 2 volume).comp (tensor z)

def perturb (z : Z) : H W →L[ℂ] H W :=
  ((D.A.comp Λ).compLpL 2 volume).comp ((tensor z).comp (B M).toContinuousLinearMap)

theorem perturb_apply (z : Z) (v : H W) :
    perturb M Λ z v = (D.A.comp Λ).compLpL 2 volume (tensor z (B M v)) := rfl

omit [FiniteDimensional ℂ W] [CompleteSpace W] in
theorem contract_comp (v : H (G W)) :
    (D.A.comp Λ).compLpL 2 volume v = D.A.compLpL 2 volume (Λ.compLpL 2 volume v) := by
  apply Lp.ext
  filter_upwards [(D.A.comp Λ).coeFn_compLpL v,D.A.coeFn_compLpL (Λ.compLpL 2 volume v),
    Λ.coeFn_compLpL v] with x h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  rfl

def corrected {z : Z} (N : Correction (perturb M Λ z)) : H W ≃L[ℂ] V W :=
  N.e.symm.trans (B M)

theorem corrected_shift (hd : D.Clifford) {z : Z} (N : Correction (perturb M Λ z)) (u : V W) :
    (corrected M Λ N).symm u = D.A.compLpL 2 volume (L M Λ z u) +
      Complex.I • Hs.physical zero_le_one u := by
  change N.e ((B M).symm u) = _
  rw [N.apply,perturb_apply,ContinuousLinearEquiv.apply_symm_apply,contract_comp,shift_apply M hd,
    L,sub_apply,ContinuousLinearMap.comp_apply,map_sub]
  abel

omit [CompleteSpace W] in
theorem AΛ_bound (hd : D.Clifford) (hΛ : ‖Λ‖ ≤ 2) : ‖D.A.comp Λ‖ ≤ 4 :=
  (D.A.opNorm_comp_le Λ).trans ((mul_le_mul (Graph.contraction_norm hd) hΛ
    (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))

def loss (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] (K : ℝ) :=
  max (8 * quarticCost) (4 * tensorCost W * (K+2))

omit [FiniteDimensional ℂ W] [CompleteSpace W] in
theorem loss_pos : 0 < loss W K :=
  lt_of_lt_of_le (mul_pos (by norm_num) quarticCost_pos) (le_max_left _ _)

theorem perturb_bound (hd : D.Clifford) (hΛ : ‖Λ‖ ≤ 2) (z : Z) :
    ‖perturb M Λ z‖ ≤ 8 * quarticCost * ‖z‖ := by
  have hq := quarticCost_pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  rw [perturb_apply]
  refine ((D.A.comp Λ).norm_compLp_le _).trans ?_
  refine (mul_le_mul (AΛ_bound Λ hd hΛ)
    ((tensor_bound z (B M u)).trans (mul_le_mul_of_nonneg_left (B_bound M u) (by positivity)))
    (norm_nonneg _) (by norm_num)).trans_eq ?_
  ring

theorem ordinary_half (hc : ChartEstimate M K) (f : Y W) :
    let u := B M (Hs.physical half.1.le f)
    ∃ (v : Y (G W)) (g : H (G W)),
      Hs.physical half.1.le v = grad M u ∧
      HasWeakGradient ⊤ (Hs.physical zero_le_one u) g ∧
      MemLp (Hs.physical zero_le_one u) ⊤ volume ∧ MemLp g 4 volume ∧
      lpNorm (Hs.physical zero_le_one u) ⊤ volume + lpNorm g 4 volume + ‖v‖ ≤ K * ‖f‖ := by
  intro u
  obtain ⟨v,g,he,hw,hi,_,hg,hb⟩ := hc M.plus (Or.inl rfl) f
  have hh : u = M.plus.e.symm (Hs.lower half.1.le f) :=
    congrArg M.plus.e.symm (Slice.Transfer.physical_input _ rfl)
  rw [hh]
  rw [Hs.physical_zero] at he
  exact ⟨v,g,he,hw,hi,hg,(add_le_add (add_le_add (le_add_of_nonneg_right lpNorm_nonneg) le_rfl) le_rfl).trans hb⟩

theorem ordinary_bound (f : Y W) : ‖B M (Hs.physical half.1.le f)‖ ≤ 2 * ‖f‖ :=
  (B_bound M _).trans (mul_le_mul_of_nonneg_left (Hs.physical_norm_le _ _) (by norm_num))

theorem tensor_B (χ : Cutoff) (hc : ChartEstimate M K) (z : Z) (f : Y W) :
    ∃ w : Y (G W), Hs.physical half.1.le w = tensor z (B M (Hs.physical half.1.le f)) ∧
      ‖w‖ ≤ tensorCost W * (K+2) * ‖z‖ * ‖f‖ := by
  obtain ⟨v,g,_,hw,hi,_,hb⟩ := ordinary_half M hc f
  obtain ⟨w,he,hn⟩ := tensor_half χ z _ hi hw
  refine ⟨w,he,hn.trans ?_⟩
  have hh := add_le_add (le_trans (le_trans (le_add_of_nonneg_right lpNorm_nonneg)
    (le_add_of_nonneg_right (norm_nonneg v))) hb) (ordinary_bound M f)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh tensorCost_pos.le)
    (norm_nonneg z)).trans_eq ?_
  ring

theorem correct (χ : Cutoff) (hd : D.Clifford) (hΛ : ‖Λ‖ ≤ 2) (hc : ChartEstimate M K)
    (z : Z) (hz : loss W K * ‖z‖ ≤ 1/2) :
    ∃ N : Correction (perturb M Λ z), ∀ f : Y W, ∃ p : Y W,
      Hs.physical half.1.le p = N.e.symm (Hs.physical half.1.le f) ∧ ‖p‖ ≤ 2 * ‖f‖ := by
  have he := (perturb_bound M Λ hd hΛ z).trans ((mul_le_mul_of_nonneg_right
    (le_max_left _ _) (norm_nonneg z)).trans hz)
  let N := Correction.of_bound he
  refine ⟨N,Correction.compatible N (Hs.physical half.1.le) (Hs.physical_injective _) ?_⟩
  intro f
  obtain ⟨w,hw,hn⟩ := tensor_B M χ hc z f
  refine ⟨Flat.matrix (1/2) (D.A.comp Λ) w,?_,?_⟩
  · rw [matrix_physical,hw,perturb_apply]
  refine (Flat.matrix_bound _ _).trans ((mul_le_mul (AΛ_bound Λ hd hΛ) hn
    (norm_nonneg _) (by norm_num)).trans ?_)
  rw [← mul_assoc,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
    (le_max_right _ _) (norm_nonneg z)).trans hz) (norm_nonneg f)

end Curvature.Optical.Massive.FaceTraces
