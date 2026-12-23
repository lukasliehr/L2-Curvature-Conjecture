import Curvature.Optical.MassiveShear.Coefficients.PhaseError

/-!
# The flat label map of a patch

For `st:fd116-1:coefficients`. The matrix `O(θ)` with rows `ω`, `a₁`, `a₂` is the spatial
differential of the flat phase coordinates, and its transpose is the inverse. Both depend smoothly
on the angle.
-/

open Set
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Space)
open AngularGeometry (innerForm)
open Sharp (X)
open Sobolev (axis)

/-- Labels in `ℝ³` as a level and a plane vector. -/
def join : Space ≃L[ℝ] ℝ × X :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x 0,WithLp.toLp 2 fun m : Fin 2 => x m.succ)
      invFun := fun z => WithLp.toLp 2 (Fin.cons z.1 fun m : Fin 2 => z.2 m)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => PiLp.ext fun i => Fin.cases rfl (fun _ => rfl) i
      right_inv := fun _ => rfl }

theorem join_fst (x : Space) : (join x).1 = x 0 := rfl

theorem join_snd (x : Space) (m : Fin 2) : (join x).2 m = x m.succ := rfl

/-- The coordinates of a sum over the axes. -/
theorem sum_axis_apply (c : Fin 2 → ℝ) (m : Fin 2) : (∑ i, c i • (axis i : X)) m = c m := by
  fin_cases m <;> simp [Fin.sum_univ_two,axis]

namespace Patch

variable (P : Patch) (ϑ : X)

/-- The flat label map `O(θ)`. -/
def frameL : Space →L[ℝ] ℝ × X :=
  (innerForm Space (P.dir ϑ)).prod (∑ m, (innerForm Space (P.e m ϑ)).smulRight (axis m))

/-- The transpose of the flat label map. -/
def frameT : ℝ × X →L[ℝ] Space :=
  (ContinuousLinearMap.fst ℝ ℝ X).smulRight (P.dir ϑ) +
    ∑ m, ((EuclideanSpace.proj m).comp (ContinuousLinearMap.snd ℝ ℝ X)).smulRight (P.e m ϑ)

theorem frameL_fst (v : Space) : (P.frameL ϑ v).1 = ⟪P.dir ϑ,v⟫ := rfl

theorem frameL_snd (v : Space) (m : Fin 2) : (P.frameL ϑ v).2 m = ⟪P.e m ϑ,v⟫ := by
  change (∑ m, (innerForm Space (P.e m ϑ)).smulRight (axis m : X)) v m = _
  rw [_root_.sum_apply]
  exact sum_axis_apply (fun m => ⟪P.e m ϑ,v⟫) m

theorem frameT_apply (w : ℝ × X) : P.frameT ϑ w = w.1 • P.dir ϑ + ∑ m, w.2 m • P.e m ϑ := by
  rw [frameT,add_apply,_root_.sum_apply]
  rfl

theorem frameT_frameL (v : Space) : P.frameT ϑ (P.frameL ϑ v) = v := by
  rw [frameT_apply]
  simp only [frameL_fst,frameL_snd,real_inner_comm v]
  exact P.expand ϑ v

theorem frameL_frameT (w : ℝ × X) : P.frameL ϑ (P.frameT ϑ w) = w := by
  rw [frameT_apply]
  refine Prod.ext ?_ (PiLp.ext fun m => ?_)
  · rw [frameL_fst,inner_add_right,inner_sum,real_inner_smul_right,P.dir_unit,mul_one]
    simp [real_inner_smul_right,P.dir_e]
  · rw [frameL_snd,inner_add_right,inner_sum,real_inner_smul_right,P.e_dir,mul_zero,zero_add]
    simp [real_inner_smul_right,P.e_ortho]

/-- The flat label map preserves the square sums. -/
theorem frameL_sq (v : Space) : ‖v‖^2 = (P.frameL ϑ v).1^2 + ‖(P.frameL ϑ v).2‖^2 := by
  rw [P.norm_sq ϑ v,EuclideanSpace.real_norm_sq_eq]
  simp only [frameL_fst,frameL_snd,real_inner_comm v]

theorem frameL_le (v : Space) : ‖P.frameL ϑ v‖ ≤ ‖v‖ := by
  have h := P.frameL_sq ϑ v
  refine max_le (abs_le_of_sq_le_sq (h ▸ le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg v)) ?_
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg v)).mp
    (h ▸ le_add_of_nonneg_left (sq_nonneg _))

theorem le_frameL (v : Space) : ‖v‖ ≤ ‖(P.frameL ϑ v).1‖ + ‖(P.frameL ϑ v).2‖ := by
  refine (sq_le_sq₀ (norm_nonneg v) (by positivity)).mp ?_
  rw [P.frameL_sq ϑ v,add_sq,Real.norm_eq_abs,sq_abs]
  have h : 0 ≤ 2 * |(P.frameL ϑ v).1| * ‖(P.frameL ϑ v).2‖ := by positivity
  linarith

theorem frameL_smooth : ContDiffOn ℝ ∞ P.frameL P.W := by
  have hi : ContDiff ℝ ∞ fun v : Space => innerForm Space v := (innerForm Space).contDiff
  have he : P.frameL = fun ϑ => (ContinuousLinearMap.inl ℝ ℝ X).comp (innerForm Space (P.dir ϑ)) +
      (ContinuousLinearMap.inr ℝ ℝ X).comp
        (∑ m, (innerForm Space (P.e m ϑ)).smulRight (axis m)) := funext fun ϑ =>
    ContinuousLinearMap.ext fun v => Prod.ext (add_zero _).symm (zero_add _).symm
  rw [he]
  exact (contDiffOn_const.clm_comp (hi.comp_contDiffOn P.dir_smooth)).add
    (contDiffOn_const.clm_comp (ContDiffOn.sum fun m _ =>
      (hi.comp_contDiffOn (P.e_smooth m)).smulRight contDiffOn_const))

theorem frameT_smooth : ContDiffOn ℝ ∞ P.frameT P.W :=
  (contDiffOn_const.smulRight P.dir_smooth).add
    (ContDiffOn.sum fun m _ => contDiffOn_const.smulRight (P.e_smooth m))

theorem frameL_inverse : (P.frameL ϑ).inverse = P.frameT ϑ :=
  ContinuousLinearMap.inverse_eq (ContinuousLinearMap.ext (P.frameL_frameT ϑ))
    (ContinuousLinearMap.ext (P.frameT_frameL ϑ))

end Patch

/-- Differentials which are bounded in both directions. -/
def Bilipschitz (Λ : ℝ) : Set (Space →L[ℝ] ℝ × X) :=
  {A | (∀ v, ‖A v‖ ≤ Λ * ‖v‖) ∧ ∀ v, ‖v‖ ≤ Λ * ‖A v‖}

theorem Bilipschitz.mono {Λ Λ' : ℝ} (h : Λ ≤ Λ') : Bilipschitz Λ ⊆ Bilipschitz Λ' := fun _ hA =>
  ⟨fun v => (hA.1 v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)),
    fun v => (hA.2 v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))⟩

theorem bilipschitz_compact {Λ : ℝ} (hΛ : 0 ≤ Λ) : IsCompact (Bilipschitz Λ) := by
  have : ProperSpace (Space →L[ℝ] ℝ × X) := FiniteDimensional.proper_real _
  have he (v : Space) : Continuous fun A : Space →L[ℝ] ℝ × X => ‖A v‖ :=
    (ContinuousLinearMap.apply ℝ (ℝ × X) v).continuous.norm
  refine (isCompact_closedBall (0 : Space →L[ℝ] ℝ × X) Λ).of_isClosed_subset ?_
    fun A hA => mem_closedBall_zero_iff.mpr (A.opNorm_le_bound hΛ hA.1)
  have h₁ : IsClosed {A : Space →L[ℝ] ℝ × X | ∀ v, ‖A v‖ ≤ Λ * ‖v‖} := by
    rw [setOf_forall]
    exact isClosed_iInter fun v => isClosed_le (he v) continuous_const
  have h₂ : IsClosed {A : Space →L[ℝ] ℝ × X | ∀ v, ‖v‖ ≤ Λ * ‖A v‖} := by
    rw [setOf_forall]
    exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_const.mul (he v))
  exact h₁.inter h₂

theorem bilipschitz_invertible (Λ : ℝ) : Bilipschitz Λ ⊆ {A | A.IsInvertible} := by
  intro A hA
  have hi : Function.Injective A.toLinearMap := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v hv
    have h := hA.2 v
    rw [show A v = 0 from hv,norm_zero,mul_zero] at h
    exact norm_le_zero_iff.mp h
  have hr : Module.finrank ℝ Space = Module.finrank ℝ (ℝ × X) := by simp
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq A.toLinearMap hi hr).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

theorem Patch.frameL_bilipschitz (P : Patch) (ϑ : X) : P.frameL ϑ ∈ Bilipschitz 2 := by
  refine ⟨fun v => (P.frameL_le ϑ v).trans (by linarith [norm_nonneg v]),fun v => ?_⟩
  refine (P.le_frameL ϑ v).trans ?_
  rw [two_mul]
  exact add_le_add (norm_fst_le _) (norm_snd_le _)

end Curvature.Optical.MassiveShear
