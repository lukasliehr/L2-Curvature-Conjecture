import Curvature.Optical.MassiveShear.Transverse.Commuted
import Curvature.Optical.MassiveShear.Transverse.Parts
import Curvature.Optical.Massive.Rows.Column

/-!
# The terms of the radial equation

For `st:fd116-2:transverse`. The right side `D_ZF_τ - [D_Z,D]U` consists of the section gradient of
`Zτ`, the curvature part of the commutator and a remainder. The remainder is at most
`q(|d_Pτ| + |∇U| + q|U|)` with the sum `q` of the optical sizes, so its pairing with a section
costs `Cη²`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Manifold Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Angular (Sphere Space)
open Heat.Parameter (Time)
open Massive (W₂ block₂)
open PhaseSlab (tau)
open Sharp (X)
open Sharp.Frame (Word)
open Transverse (Sized covec covec_norm covec_fst covec_snd triple_integral)

attribute [local instance] InnerProductSpace.complexToReal

namespace Transverse

theorem covec_sub (a c : Fin 2 → ℝ) : covec a - covec c = covec fun i => a i - c i := by
  refine Massive.W₂_ext ?_ ?_ ?_ ?_
  · exact sub_zero _
  · exact sub_zero _
  · exact (Complex.ofReal_sub _ _).symm
  · exact (Complex.ofReal_sub _ _).symm

/-- The constant of the fixed maps of the block. -/
def blockCost : ℝ := (‖block₂.row 0‖ + ‖block₂.row 1‖) * (1 + ‖block₂.S‖)

theorem blockCost_nonneg : 0 ≤ blockCost := by
  unfold blockCost
  positivity

end Transverse

open Transverse (blockCost blockCost_nonneg covec_sub)

namespace Sheet

variable {S : ℝ} {G : Geometry S} {t : ℝ} {θ : Sphere} (C : Sheet G t θ) (y : X)

/-- The commutator without its curvature part. -/
theorem commuted_le {K q : ℝ} (w : X → W₂) (hq : 0 ≤ q) (hK : 0 ≤ K)
    (h₁ : ∀ i c, |C.rate y i c| ≤ K * q) (h₂ : ∀ i, |C.turn y i 0 1 - C.curl y i| ≤ 4*(K*q^2)) :
    ‖block₂.A (C.radialGradient y w) - ∑ i, C.curl y i • block₂.row i (block₂.S (w y))‖ ≤
      4*K*blockCost * (q * (‖block₂.grad C.L w y‖ + q * ‖w y‖)) := by
  have e : block₂.A (C.radialGradient y w) - ∑ i, C.curl y i • block₂.row i (block₂.S (w y)) =
      ∑ i, block₂.row i (-(∑ c, C.rate y i c • block₂.grad C.L w y c) +
        (C.turn y i 0 1 - C.curl y i) • block₂.S (w y)) := by
    rw [block₂.expand,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h (r : ℝ) (u : W₂) : block₂.row i (r • u) = r • block₂.row i u :=
      ((block₂.row i).restrictScalars ℝ).map_smul r u
    rw [← h,← map_sub]
    refine congrArg _ ?_
    change -(∑ c, C.rate y i c • block₂.grad C.L w y c) + C.turn y i 0 1 • block₂.S (w y) -
      C.curl y i • block₂.S (w y) = _
    rw [sub_smul]
    abel
  have g (c : Fin 2) : ‖block₂.grad C.L w y c‖ ≤ ‖block₂.grad C.L w y‖ := PiLp.norm_apply_le _ c
  have b₁ (i : Fin 2) : ‖∑ c, C.rate y i c • block₂.grad C.L w y c‖ ≤
      2*(K*q*‖block₂.grad C.L w y‖) := by
    rw [Fin.sum_univ_two,two_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
    · rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (h₁ i _) (g _) (norm_nonneg _) (mul_nonneg hK hq)
  have b₂ (i : Fin 2) : ‖(C.turn y i 0 1 - C.curl y i) • block₂.S (w y)‖ ≤
      4*(K*q^2) * (‖block₂.S‖ * ‖w y‖) := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (h₂ i) (block₂.S.le_opNorm _) (norm_nonneg _) (by positivity)
  have b₃ (i : Fin 2) : ‖block₂.row i (-(∑ c, C.rate y i c • block₂.grad C.L w y c) +
      (C.turn y i 0 1 - C.curl y i) • block₂.S (w y))‖ ≤ ‖block₂.row i‖ *
        (2*(K*q*‖block₂.grad C.L w y‖) + 4*(K*q^2) * (‖block₂.S‖ * ‖w y‖)) := by
    refine ((block₂.row i).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_
      (ContinuousLinearMap.opNorm_nonneg _))
    refine (norm_add_le _ _).trans (add_le_add ?_ (b₂ i))
    rw [norm_neg]
    exact b₁ i
  rw [e,Fin.sum_univ_two]
  refine (norm_add_le _ _).trans ((add_le_add (b₃ 0) (b₃ 1)).trans ?_)
  rw [← add_mul,blockCost]
  have n₁ := norm_nonneg (block₂.grad C.L w y)
  have n₂ := norm_nonneg (w y)
  have n₃ := norm_nonneg block₂.S
  have n₄ : 0 ≤ ‖block₂.row 0‖ + ‖block₂.row 1‖ := by positivity
  have n₅ : 2*(K*q*‖block₂.grad C.L w y‖) + 4*(K*q^2) * (‖block₂.S‖ * ‖w y‖) ≤
      (1 + ‖block₂.S‖) * (4*K*(q * (‖block₂.grad C.L w y‖ + q * ‖w y‖))) := by
    have m₁ : 0 ≤ K*q*‖block₂.grad C.L w y‖ := by positivity
    have m₂ : 0 ≤ K*q^2*‖w y‖ := by positivity
    have m₃ : 0 ≤ ‖block₂.S‖ * (K*q*‖block₂.grad C.L w y‖) := by positivity
    nlinarith
  refine (mul_le_mul_of_nonneg_left n₅ n₄).trans_eq ?_
  ring

end Sheet

namespace Prepared

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    (D : Prepared K T prof S h η) (v : ℝ) (θ : Sphere) (t : Time S)

/-- `Zτ` in the chart of a cut. -/
def radialExpansion : X → ℝ :=
  (D.sheet v θ t).entry (fun p => expansionZ D.phase p θ) ![]

theorem radialExpansion_smooth : ContDiff ℝ ∞ (D.radialExpansion v θ t) :=
  (D.sheet v θ t).entry_smooth (screen_tensor (expansionZ_screen (P := D.phase)) (mem_univ θ)) ![]

theorem radialExpansion_sized : Sized 2 (D.radialExpansion v θ t) (expansionZCost K * η) := by
  have e : D.radialExpansion v θ t =
      fun y => expansionZ D.phase ((D.sheet v θ t).Φ y) θ ![] := funext fun y =>
    congrArg (expansionZ D.phase ((D.sheet v θ t).Φ y) θ) (Subsingleton.elim _ _)
  rw [e]
  exact D.expansion_two v θ t

theorem radialExpansion_deriv (y : X) (a : Fin 2) :
    fderiv ℝ (D.radialExpansion v θ t) y ((D.cut v θ t).e y a) =
      D.phase.DP θ (fun p => expansionZ D.phase p θ) ((D.sheet v θ t).Φ y)
        ((D.sheet v θ t).E y a) ![] := by
  have h := (D.sheet v θ t).entry_deriv y
    (screen_tensor (expansionZ_screen (P := D.phase)) (mem_univ θ)) ((D.cut v θ t).e y a) ![]
  rw [Finset.univ_eq_empty,Finset.sum_empty,add_zero] at h
  exact h.trans (congrArg (D.phase.DP θ (fun p => expansionZ D.phase p θ) ((D.sheet v θ t).Φ y)
    ((D.sheet v θ t).E y a)) (Subsingleton.elim _ _))

/-- The gradient of the expansion in the frame of a cut. -/
def expansionEntry (c : Fin 2) (y : X) : ℝ :=
  D.phase.gradP θ (fun q => tau D.phase q θ) ((D.sheet v θ t).Φ y) ((D.sheet v θ t).E y c)

theorem expansionEntry_le (c : Fin 2) (y : X) : |D.expansionEntry v θ t c y| ≤
    D.mag θ (D.expansionGradient θ) ((D.sheet v θ t).Φ y) :=
  (D.sheet v θ t).component_one y _ c

/-- The radial derivative of the source by the commutator of rank zero. -/
theorem radialSource_eq (y : X) : D.radialSource v θ t y = covec fun a => (√2)⁻¹ *
    (fderiv ℝ (D.radialExpansion v θ t) y ((D.cut v θ t).e y a) -
      ∑ c, (D.sheet v θ t).rate y a c * D.expansionEntry v θ t c y) := by
  refine ((D.sheet v θ t).pair_ext y (fun i j => ?_) fun a => ?_).symm
  · rw [covec_fst]
    exact Complex.ofReal_zero.symm
  · rw [covec_snd]
    refine congrArg Complex.ofReal ?_
    have hp : ((D.sheet v θ t).Φ y).1 ∈ Icc 0 S := (D.sheet v θ t).time
    have h₁ := radial_gradient (P := D.phase) (p := (D.sheet v θ t).Φ y) hp (mem_univ θ) D.vacuum
      ((D.sheet v θ t).screenPair y) a
    have h₂ := DP_const_smul (P := D.phase) (p := (D.sheet v θ t).Φ y) hp (mem_univ θ)
      (gradP_screen (PhaseSlab.joint_tau D.phase)) (√2)⁻¹
        (radial D.phase θ ((D.sheet v θ t).Φ y))
    have h₃ : radialD D.phase D.sourceT ((D.sheet v θ t).Φ y) θ ![(D.sheet v θ t).E y a] =
        (√2)⁻¹ * D.phase.DP θ
          (fun q => AngularGeometry.one (D.phase.gradP θ (fun q => tau D.phase q θ) q))
          ((D.sheet v θ t).Φ y) (radial D.phase θ ((D.sheet v θ t).Φ y))
            ![(D.sheet v θ t).E y a] :=
      congrArg (fun A : (ℝ × Space) [×1]→L[ℝ] ℝ => A ![(D.sheet v θ t).E y a]) h₂
    rw [h₃,h₁,D.radialExpansion_deriv v θ t y a]
    simp only [Sheet.rate_eq]
    rfl

variable {D} {U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ}
    {Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ} (H : D.Split U Z)

include H in
/-- The commutator term as the contraction of a gradient. -/
theorem Split.radialCommuted_eq (y : X) : D.radialCommuted U Z v θ t y =
    block₂.A ((D.sheet v θ t).radialGradient y fun y => D.components v θ U Z (t.val,y)) := by
  have h := (D.sheet v θ t).commuted_eq y (H.fields t).1 (H.fields t).2
    fun y => H.at_stf t ((D.sheet v θ t).κ y) θ
  rw [funext (H.components_eq v θ t)]
  exact h

variable (D U Z) in
/-- The part of the right side of the radial equation without curvature and without the gradient of
`Zτ`. -/
def radialRest (y : X) : W₂ :=
  D.radialSource v θ t y - D.radialCommuted U Z v θ t y -
    covec (fun a => (√2)⁻¹ * fderiv ℝ (D.radialExpansion v θ t) y ((D.cut v θ t).e y a)) +
      ∑ i, (D.sheet v θ t).curl y i • block₂.row i (block₂.S (D.components v θ U Z (t.val,y)))

/-- The constant of the remainder. -/
def restCost (K : ℝ) : ℝ := 4*K*(1 + blockCost)

include H in
theorem Split.radialRest_le (y : X) : ‖D.radialRest v θ t U Z y‖ ≤
    restCost K * (D.opticalSize θ ((D.sheet v θ t).Φ y) *
      (D.mag θ (D.expansionGradient θ) ((D.sheet v θ t).Φ y) +
        ‖block₂.grad (D.cut v θ t) (fun y => D.components v θ U Z (t.val,y)) y‖ +
          D.opticalSize θ ((D.sheet v θ t).Φ y) * ‖D.components v θ U Z (t.val,y)‖)) := by
  have hK := D.K_pos.le
  have hq := D.opticalSize_nonneg θ ((D.sheet v θ t).Φ y)
  have h₁ (i c : Fin 2) := (D.sheet v θ t).rate_le y (D.lapse_le v θ t y) i c
  have h₂ := (D.sheet v θ t).commuted_le y (fun y => D.components v θ U Z (t.val,y)) hq hK h₁
    fun i => (D.sheet v θ t).turn_le y (D.lapse_le v θ t y) i
  have h₃ (c : Fin 2) := D.expansionEntry_le v θ t c y
  have hm : 0 ≤ D.mag θ (D.expansionGradient θ) ((D.sheet v θ t).Φ y) := (abs_nonneg _).trans (h₃ 0)
  have e : D.radialRest v θ t U Z y = covec (fun a => -((√2)⁻¹ *
      ∑ c, (D.sheet v θ t).rate y a c * D.expansionEntry v θ t c y)) -
        (block₂.A ((D.sheet v θ t).radialGradient y fun y => D.components v θ U Z (t.val,y)) -
          ∑ i, (D.sheet v θ t).curl y i •
            block₂.row i (block₂.S (D.components v θ U Z (t.val,y)))) := by
    have e₁ : (covec fun a => -((√2)⁻¹ *
        ∑ c, (D.sheet v θ t).rate y a c * D.expansionEntry v θ t c y)) =
        D.radialSource v θ t y - covec (fun a => (√2)⁻¹ *
          fderiv ℝ (D.radialExpansion v θ t) y ((D.cut v θ t).e y a)) := by
      rw [D.radialSource_eq v θ t y,covec_sub]
      exact congrArg covec (funext fun a => by ring)
    rw [radialRest,H.radialCommuted_eq v θ t y,e₁]
    abel
  set q := D.opticalSize θ ((D.sheet v θ t).Φ y)
  set m := D.mag θ (D.expansionGradient θ) ((D.sheet v θ t).Φ y)
  have h₄ (a : Fin 2) : |-((√2)⁻¹ *
      ∑ c, (D.sheet v θ t).rate y a c * D.expansionEntry v θ t c y)| ≤ 2*(K*q*m) := by
    have r₀ : 0 ≤ (√2)⁻¹ := by positivity
    have r₁ : (√2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr one_le_two)
    have r₂ : |∑ c, (D.sheet v θ t).rate y a c * D.expansionEntry v θ t c y| ≤ 2*(K*q*m) := by
      rw [Fin.sum_univ_two,two_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;>
      · rw [abs_mul]
        exact mul_le_mul (h₁ a _) (h₃ _) (abs_nonneg _) (mul_nonneg hK hq)
    rw [abs_neg,abs_mul,abs_of_nonneg r₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) r₁).trans r₂
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add ((covec_norm _).trans
    (Finset.sum_le_sum fun a _ => h₄ a)) h₂).trans ?_)
  rw [Fin.sum_univ_two,restCost]
  have n₁ := norm_nonneg (block₂.grad (D.cut v θ t) (fun y => D.components v θ U Z (t.val,y)) y)
  have n₂ := norm_nonneg (D.components v θ U Z (t.val,y))
  have n₃ := blockCost_nonneg
  change 2*(K*q*m) + 2*(K*q*m) + 4*K*blockCost * (q *
    (‖block₂.grad (D.cut v θ t) (fun y => D.components v θ U Z (t.val,y)) y‖ +
      q * ‖D.components v θ U Z (t.val,y)‖)) ≤ _
  set g := ‖block₂.grad (D.cut v θ t) (fun y => D.components v θ U Z (t.val,y)) y‖
  set w := ‖D.components v θ U Z (t.val,y)‖
  have m₁ : 0 ≤ K*(q*(g+q*w)) := by positivity
  have m₂ : 0 ≤ K*blockCost*(q*m) := by positivity
  nlinarith

include H in
/-- The pairing of the remainder with a section. -/
theorem Split.rest_integral {φ : X → W₂} {A B : ℝ}
    (hw : Transverse.Order block₂ (D.cut v θ t) (fun y => D.components v θ U Z (t.val,y)) A)
    (hφ : Transverse.Order block₂ (D.cut v θ t) φ B) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ‖∫ y, ((D.cut v θ t).J y : ℂ) * ⟪D.radialRest v θ t U Z y,φ y⟫_ℂ‖ ≤
      2*restCost K*(10*(K*η)) *
        (4*(|expansionCost K prof| * η) + A + 10*(K*η)*A) * B := by
  have hK := D.K_pos.le
  have hR : 0 ≤ 2*restCost K := by
    have := blockCost_nonneg
    unfold restCost
    positivity
  have hq := D.optical_four v θ t
  have hf := hq.of_le (g := fun y => 2*restCost K * D.opticalSize θ ((D.sheet v θ t).Φ y)) hR
    (continuous_const.mul hq.continuous) fun y => by rw [abs_mul,abs_of_nonneg hR]
  have hg := ((D.gradient_two v θ t).add (hw.sized hA).2.2 one_le_two).add
    (hq.mul (hw.sized hA).2.1) one_le_two
  have hk := (hφ.sized hB).2.1
  refine triple_integral hf.continuous.aestronglyMeasurable hg.continuous.aestronglyMeasurable
    hk.continuous.aestronglyMeasurable hf.nonneg hg.nonneg hB hf.bound hg.bound hk.bound
      fun y => ?_
  have h₁ := H.radialRest_le v θ t y
  have h₂ : ‖((D.cut v θ t).J y : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real,Real.norm_of_nonneg ((D.plane v θ t).J_pos y).le]
    exact ((D.plane v θ t).J_range y).2
  have h₃ := D.opticalSize_nonneg θ ((D.sheet v θ t).Φ y)
  have h₄ : 0 ≤ D.mag θ (D.expansionGradient θ) ((D.sheet v θ t).Φ y) :=
    (abs_nonneg _).trans (D.expansionEntry_le v θ t 0 y)
  rw [norm_mul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul h₂ ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h₁
    (norm_nonneg _))) (norm_nonneg _) zero_le_two).trans_eq ?_
  ring

end Prepared

end Curvature.Optical.MassiveShear
