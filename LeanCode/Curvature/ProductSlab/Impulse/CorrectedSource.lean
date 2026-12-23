import Curvature.ProductSlab.Impulse.CutSplit
import Curvature.ProductSlab.Impulse.SpectralImpulses

/-!
# The corrected source of a later interval

For `st:fd161-2:correction`. In the norm `‖dG‖_{L²(dV;I)}` the residual map satisfies
`‖K_I‖ ≤ q_I ≤ 1/2`, so `1 + K_I` is invertible on the sources on I. The corrected source
`F̂ = (1+K_I)⁻¹(F-(RA(a)⁻¹z)|_I)` is a bounded linear function of `(z,F)`. The coefficients satisfy
`‖h_in‖ + ∫_I‖h_s(F̂)‖ds ≤ C_i(1+2q_I)(‖z‖_{*,a}+M_nB_F)` by absorption of the residual.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.Impulse

open Restart.Completed (HomOne Graph)

/-- The left end of a window. -/
def windowLeft {S : ℝ} (W : Window S) : Icc W.a W.b := ⟨W.a,left_mem_Icc.mpr W.lt.le⟩

namespace ShortData

variable {S : ℝ} {D : ProductSlab.Data S} {Λ K ε M η N : ℝ} {h : ShortChart D Λ K ε M η N}
    {C_S Kb : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [SeparableSpace X] (P : ShortData h C_S Kb X) (W : Window S)

/-- The source norm `‖dG‖_{L²(dV;I)}` on the window as a seminorm. -/
def windowNorm : Seminorm ℂ (HomForcing W.a W.b) := P.impulse.src.comp (extend W.sub).toLinearMap

theorem windowNorm_eq (F : HomForcing W.a W.b) :
    ENNReal.ofReal (P.windowNorm W F) = D.homNorm W F :=
  (P.src_eq (extend W.sub F)).trans
    (homNorm_extend D.toFramed (V := W) (W := D.full) W.sub F)

theorem windowNorm_cap : CapNorm (P.windowNorm W) P.impulse.Q := fun F => by
  have h := P.impulse.src_norm (extend W.sub F)
  rwa [(extend W.sub).norm_map] at h

theorem windowNorm_source (F : HomForcing W.a W.b) :
    P.windowNorm W (P.impulse.impulseSource W F) ≤ P.q W * P.windowNorm W F := by
  have h := P.source_contraction W F
  rw [← P.windowNorm_eq,← P.windowNorm_eq,← ENNReal.ofReal_mul (P.q_bounds W).1] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (P.q_bounds W).1 (apply_nonneg _ _))).mp h

theorem correction_isUnit : IsUnit (1 + P.impulse.impulseSource W) := by
  refine isUnit_of_close P.impulse.one_le_Q (P.windowNorm_cap W) fun F => ?_
  have he : (1 + P.impulse.impulseSource W) F - F = P.impulse.impulseSource W F :=
    add_sub_cancel_left F _
  rw [he]
  exact (P.windowNorm_source W F).trans
    (mul_le_mul_of_nonneg_right (P.q_bounds W).2 (apply_nonneg _ _))

/-- The initial coefficient `h_in = A(a)⁻¹z`. -/
def initial : Graph (chartWeight η) →L[ℂ] X := (P.impulse.A (windowIn W (windowLeft W))).inverse

/-- The corrected source `F̂ = (1+K_I)⁻¹(F-(RA(a)⁻¹z)|_I)` as a bounded linear map of `(z,F)`. -/
def corrected : Graph (chartWeight η) × HomForcing W.a W.b →L[ℂ] HomForcing W.a W.b :=
  (resolve (P.impulse.impulseSource W)).comp (ContinuousLinearMap.snd ℂ _ _ -
    ((P.impulse.windowR W).comp (P.initial W)).comp (ContinuousLinearMap.fst ℂ _ _))

variable (z : Graph (chartWeight η)) (F : HomForcing W.a W.b)

/-- The corrected source is the unique solution of the correction equation. -/
theorem corrected_iff {G : HomForcing W.a W.b} : G + P.impulse.impulseSource W G =
    F - P.impulse.windowR W (P.initial W z) ↔ G = P.corrected W (z,F) :=
  resolve_iff (P.correction_isUnit W)

theorem corrected_eq : P.corrected W (z,F) + P.impulse.impulseSource W (P.corrected W (z,F)) =
    F - P.impulse.windowR W (P.initial W z) := (P.corrected_iff W z F).mpr rfl

theorem initial_le : ‖P.initial W z‖ₑ ≤ ENNReal.ofReal P.C_i *
    ENNReal.ofReal (P.impulse.cap (windowIn W (windowLeft W)) z) := by
  rw [← ENNReal.ofReal_mul P.C_i_nonneg,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (P.inverse_le _ z)

theorem windowR_size (k : X) :
    D.homNorm W (P.impulse.windowR W k) ≤ ENNReal.ofReal P.alpha * ‖k‖ₑ := by
  refine (homNorm_shrink D.toFramed (V := W) (W := D.full) W.sub _).trans
    ((P.src_eq (P.impulse.R k)).symm.trans_le ?_)
  rw [← ofReal_norm,← ENNReal.ofReal_mul P.alpha_nonneg]
  refine ENNReal.ofReal_le_ofReal ((P.impulse.source_bound k).trans_eq ?_)
  rw [h.weight]
  rfl

/-- The residual of the full spectral state is small in the source norm. -/
theorem residual_size (k : X) (G : HomForcing W.a W.b) :
    D.homNorm W (-(P.impulse.windowR W k + P.impulse.impulseSource W G) : HomForcing W.a W.b) ≤
      ENNReal.ofReal P.alpha * (‖k‖ₑ + ∫⁻ s in Icc W.a W.b, ‖P.impulse.birth G s‖ₑ) := by
  rw [← P.windowNorm_eq,map_neg_eq_map,mul_add]
  refine (ENNReal.ofReal_le_ofReal (map_add_le_add (P.windowNorm W) _ _)).trans ?_
  rw [ENNReal.ofReal_add (apply_nonneg _ _) (apply_nonneg _ _),P.windowNorm_eq,P.windowNorm_eq]
  exact add_le_add (P.windowR_size W k) (P.source_size W G)

/-- The slice norms of the residual are absorbed with the factor `q_I`. -/
theorem residual_mass (k : X) (G : HomForcing W.a W.b) : ENNReal.ofReal (P.C_i * P.M_n) *
    sliceMass D.toFramed W
      (-(P.impulse.windowR W k + P.impulse.impulseSource W G) : HomForcing W.a W.b) ≤
        ENNReal.ofReal (P.q W) * (‖k‖ₑ + ∫⁻ s in Icc W.a W.b, ‖P.impulse.birth G s‖ₑ) := by
  refine (P.mass_bound W _).trans ((mul_le_mul_right (P.residual_size W k G) _).trans_eq ?_)
  rw [← mul_assoc,← ENNReal.ofReal_mul (mul_nonneg P.C_c_nonneg (Real.sqrt_nonneg _)),q]
  congr 2
  ring

theorem corrected_split : sliceMass D.toFramed W (P.corrected W (z,F)) ≤
    sliceMass D.toFramed W F + sliceMass D.toFramed W (-(P.impulse.windowR W (P.initial W z) +
      P.impulse.impulseSource W (P.corrected W (z,F))) : HomForcing W.a W.b) := by
  have h₁ := eq_sub_of_add_eq (P.corrected_eq W z F)
  have he : P.corrected W (z,F) = F + -(P.impulse.windowR W (P.initial W z) +
      P.impulse.impulseSource W (P.corrected W (z,F))) := by
    rw [neg_add,← add_assoc,← sub_eq_add_neg,← sub_eq_add_neg]
    exact h₁
  exact (congrArg (fun H : HomForcing W.a W.b => sliceMass D.toFramed W H) he).trans_le
    (sliceMass_add (h.cut W) F _)

omit P in
/-- The bookkeeping of the coefficient bound. -/
theorem mass_combine {t₁ t₂ A' c m m' m'' q' : ℝ≥0∞} (h₁ : t₁ ≤ A') (h₂ : t₂ ≤ c * m)
    (h₃ : m ≤ m' + m'') (h₄ : c * m'' ≤ q' * (t₁ + t₂)) :
    t₁ + t₂ ≤ A' + c * m' + q' * (t₁ + t₂) := by
  refine (add_le_add h₁ (h₂.trans (mul_le_mul_right h₃ c))).trans ?_
  rw [mul_add,← add_assoc]
  exact add_le_add_right h₄ _

/-- The coefficient bound `‖h_in‖ + ∫_I‖h_s(F̂)‖ds ≤ C_i(1+2q_I)(‖z‖_{*,a}+M_nB_F)`. -/
theorem corrected_mass : ‖P.initial W z‖ₑ +
    ∫⁻ s in Icc W.a W.b, ‖P.impulse.birth (P.corrected W (z,F)) s‖ₑ ≤
      ENNReal.ofReal (P.C_i * (1 + 2 * P.q W)) *
        (ENNReal.ofReal (P.impulse.cap (windowIn W (windowLeft W)) z) +
          ENNReal.ofReal P.M_n * sliceMass D.toFramed W F) := by
  have h₁ := mass_combine (P.initial_le W z) (P.birth_integral W (P.corrected W (z,F)))
    (P.corrected_split W z F) (P.residual_mass W (P.initial W z) (P.corrected W (z,F)))
  have hf : ‖P.initial W z‖ₑ + ∫⁻ s in Icc W.a W.b,
      ‖P.impulse.birth (P.corrected W (z,F)) s‖ₑ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨enorm_ne_top,(P.impulse.birth_source (P.corrected W (z,F))).2.ne⟩
  refine (absorb (P.q_bounds W).1 (P.q_bounds W).2 hf h₁).trans_eq ?_
  rw [ENNReal.ofReal_mul (q := P.M_n) P.C_i_nonneg,ENNReal.ofReal_mul P.C_i_nonneg,mul_assoc,
    mul_assoc,← mul_add,← mul_assoc,mul_comm (ENNReal.ofReal (1 + 2 * P.q W)),mul_assoc]

end ShortData

end Curvature.ProductSlab.Impulse
