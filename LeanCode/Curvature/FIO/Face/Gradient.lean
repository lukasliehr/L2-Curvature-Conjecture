import Curvature.FIO.Face.NormalD
import Curvature.FIO.Face.Norms
import Curvature.Optical.CapProducts.RayTransport.Lengths
import Curvature.Optical.MassiveShear.Differentiation.ScreenRules

/-!
# Full slice gradient of the nonaffinity

Lemma `st:fd140-1:d-gradient`. The formula for `Nd` is estimated pointwise with `|ℓ_P|,|q_n| ≤ |ℓ|`,
`|∇_NN| ≤ |∇N|` and `|k(N,·)| ≤ |k|`. The products are estimated in `L⁴ · L⁴`, and
`|∇d|² = |d_Pd|² + |Nd|²`.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.FIO.Face

open Angular (Space Sphere)
open Dispersive.Rays (joint_L joint_d joint_diff joint_gradP joint_nu)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (BufferSlab exists_adapted ordinaryLength ordinaryLength_nonneg secondForm)
open Optical.MassiveShear (zeta_screen)

section Lengths
variable {S K : ℝ} (B : BufferSlab S K) (θ : Sphere)

local notation "Jt" => Time.Domain.closedInterval B.pos

/-- The length `|d_Pd|` of the section differential of the nonaffinity `d`. -/
def sectionDLength (p : ℝ × Space) : ℝ :=
  B.phase.size p θ (one (B.phase.gradP θ (fun q => (B.phase.jet q θ).d) p))

/-- The length `|∇d|` of the slice gradient of the nonaffinity `d`. -/
def gradDLength (p : ℝ × Space) : ℝ :=
  B.slab.length p (B.slab.grad p fun q => (B.phase.jet q θ).d)

variable {B θ} {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S)
include hp

omit hp in
private theorem acc_eq : B.slab.length p (accel B p) = ordinaryLength B.phase θ .acc p := rfl

theorem qn_le : |(B.phase.jet p θ).qn| ≤ ordinaryLength B.phase θ .acc p := by
  have h : (B.phase.jet p θ).qn = B.slab.slice p (accel B p) (PhaseSlab.normal B.phase p θ) :=
    (accel_pair hp _).symm
  rw [h]
  refine (Buffer.slice_abs_le hp _ _).trans_eq ?_
  rw [Buffer.normal_length_one hp,mul_one]
  rfl

theorem accelP_le : B.slab.length p (accelP B θ p) ≤ ordinaryLength B.phase θ .acc p := by
  obtain ⟨-,h₁,h₂⟩ := dual_spec (B := B) (θ := θ) hp
  have h₃ := (h₂ _ h₁).2
  have h₄ : B.slab.length p (accelP B θ p) ^ 2 =
      B.slab.slice p (accel B p) (accelP B θ p) := by
    rw [Buffer.length_eq_sqrt,Real.sq_sqrt (PhaseSlab.slice_nonneg hp _)]
    exact h₃
  have h₅ := (le_abs_self _).trans (Buffer.slice_abs_le (D := B.slab) hp (accel B p)
    (accelP B θ p))
  rw [← h₄,sq] at h₅
  have hl : 0 ≤ B.slab.length p (accelP B θ p) := Real.sqrt_nonneg _
  rcases hl.eq_or_lt with h | h
  · rw [← h]
    exact ordinaryLength_nonneg _ _ _ _
  · exact le_of_mul_le_mul_right h₅ h

theorem zetaSharp_length : B.slab.length p (zetaSharp B θ p) =
    ordinaryLength B.phase θ .zeta p := by
  have h := FixedFace.vsize_sharp hp (mem_univ θ) (B.phase.laws hp (mem_univ θ)).zeta_proj
  rw [← PhaseSlab.vsize_slice B.slab hp,zetaSharp_eq hp]
  exact h

theorem normalK_le : normalK B θ p ≤ ordinaryLength B.phase θ .k p := by
  have h := CapProducts.row_size B.slab hp (secondForm B.slab p) (B.phase.N p θ)
  rw [FixedFace.vsize_N hp (mem_univ θ),mul_one] at h
  exact h

theorem second_le (v w : Space) : |B.slab.k p v w| ≤
    ordinaryLength B.phase θ .k p * (B.slab.length p v * B.slab.length p w) := by
  have h := CapProducts.value_le B.slab hp (two (secondForm B.slab p)) ![((0:ℝ),v),((0:ℝ),w)]
  rw [Fin.prod_univ_two] at h
  change |B.slab.k p v w| ≤ _ * (PhaseSlab.vsize B.slab p ((0:ℝ),v) *
    PhaseSlab.vsize B.slab p ((0:ℝ),w)) at h
  rw [PhaseSlab.vsize_slice B.slab hp,PhaseSlab.vsize_slice B.slab hp] at h
  exact h

theorem turn_normal_le : B.slab.length p (PhaseSlab.nabla B.slab hp
    (fun x => PhaseSlab.normal B.phase (p.1,x) θ) p.2 (PhaseSlab.normal B.phase p θ)) ≤
      ordinaryLength B.phase θ .gradN p := by
  obtain ⟨b,hb⟩ := exists_adapted hp B.phase θ
  have h := hb.column_le hp ((PhaseSlab.covE B.slab p fun q =>
    PhaseSlab.normal B.phase q θ).comp (.inr ℝ ℝ Space)) 3
  rw [hb.normal] at h
  have h₁ := PhaseSlab.covE_slice B.slab hp (Y := fun q => PhaseSlab.normal B.phase q θ)
    (Buffer.smooth_N B.phase θ) (PhaseSlab.normal B.phase p θ)
  exact (congrArg (B.slab.length p) h₁).symm.trans_le h

/-- The pointwise estimate of `Nd`. -/
theorem normal_d_le : |diff Jt (fun q => (B.phase.jet q θ).d) p (B.phase.N p θ)| ≤
    1/2 * (|diff Jt (fun q => (B.phase.jet q θ).d) p (B.phase.L p θ)| +
        |diff Jt (fun q => (B.phase.jet q θ).nu) p (B.phase.L p θ)|) + |B.phase.rho p θ| +
      ordinaryLength B.phase θ .acc p ^ 2 + ordinaryLength B.phase θ .k p ^ 2 +
      2 * (ordinaryLength B.phase θ .k p * (ordinaryLength B.phase θ .zeta p +
        ordinaryLength B.phase θ .acc p)) +
      ordinaryLength B.phase θ .acc p * ordinaryLength B.phase θ .gradN p := by
  have hn (m) : 0 ≤ ordinaryLength B.phase θ m p := ordinaryLength_nonneg B.phase θ m p
  have h₁ : (B.phase.jet p θ).qn ^ 2 ≤ ordinaryLength B.phase θ .acc p ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (qn_le hp) 2
  have h₂ : normalK B θ p ^ 2 ≤ ordinaryLength B.phase θ .k p ^ 2 :=
    pow_le_pow_left₀ (PhaseSlab.size_nonneg _ _) (normalK_le hp) 2
  have h₃ : |B.slab.k p (zetaSharp B θ p - accelP B θ p) (PhaseSlab.normal B.phase p θ)| ≤
      ordinaryLength B.phase θ .k p * (ordinaryLength B.phase θ .zeta p +
        ordinaryLength B.phase θ .acc p) := by
    refine (second_le (θ := θ) hp _ _).trans (mul_le_mul_of_nonneg_left ?_ (hn .k))
    rw [Buffer.normal_length_one hp,mul_one,sub_eq_add_neg]
    refine (PhaseSlab.length_add_le hp _ _).trans ?_
    have h₄ : B.slab.length p (-accelP B θ p) = B.slab.length p (accelP B θ p) := by
      rw [← neg_one_smul ℝ,PhaseSlab.length_smul,abs_neg,abs_one,one_mul]
    rw [h₄,zetaSharp_length hp]
    exact add_le_add le_rfl (accelP_le hp)
  have h₅ := (Buffer.slice_abs_le (D := B.slab) hp (accel B p) (PhaseSlab.nabla B.slab hp
    (fun x => PhaseSlab.normal B.phase (p.1,x) θ) p.2 (PhaseSlab.normal B.phase p θ))).trans
      (mul_le_mul_of_nonneg_left (turn_normal_le hp) (Real.sqrt_nonneg _))
  rw [acc_eq (θ := θ)] at h₅
  rw [normal_d B θ hp,abs_le]
  have a₁ := abs_le.mp (le_refl |diff Jt (fun q => (B.phase.jet q θ).d) p (B.phase.L p θ)|)
  have a₂ := abs_le.mp (le_refl |diff Jt (fun q => (B.phase.jet q θ).nu) p (B.phase.L p θ)|)
  have a₃ := abs_le.mp (le_refl |B.phase.rho p θ|)
  have a₄ := abs_le.mp h₃
  have a₅ := abs_le.mp h₅
  constructor <;> linarith [sq_nonneg (B.phase.jet p θ).qn,sq_nonneg (normalK B θ p),
    sq_nonneg (ordinaryLength B.phase θ .acc p),sq_nonneg (ordinaryLength B.phase θ .k p),
    a₁.1,a₁.2,a₂.1,a₂.2,a₃.1,a₃.2,a₄.1,a₄.2,a₅.1,a₅.2]

/-- `|∇d| ≤ |d_Pd| + |Nd|`. -/
theorem gradD_le : gradDLength B θ p ≤ sectionDLength B θ p +
    |diff Jt (fun q => (B.phase.jet q θ).d) p (B.phase.N p θ)| := by
  obtain ⟨b,hb⟩ := exists_adapted hp B.phase θ
  have h : SmoothFunction Jt Space fun q => (B.phase.jet q θ).d :=
    PhaseSlab.joint_slab joint_d (mem_univ θ)
  refine Buffer.root_two_le (B.phase.size_nonneg _) (abs_nonneg _) ?_
  rw [sq_abs]
  exact (hb.gradient_sq hp h).le

end Lengths

section Norms
variable {S K : ℝ} (B : BufferSlab S K) (θ : Sphere)

local notation "Jt" => Time.Domain.closedInterval B.pos

private theorem continuous_sectionD : ContinuousOn (sectionDLength B θ) (Icc 0 S ×ˢ univ) :=
  at_angle (screen_size B (MassiveShear.gradP_screen joint_d)) θ

private theorem continuous_Ld : ContinuousOn (fun p =>
    |diff Jt (fun q => (B.phase.jet q θ).d) p (B.phase.L p θ)|) (Icc 0 S ×ˢ univ) :=
  at_angle (scalar_size B (joint_diff joint_d joint_L)) θ

private theorem continuous_Lnu : ContinuousOn (fun p =>
    |diff Jt (fun q => (B.phase.jet q θ).nu) p (B.phase.L p θ)|) (Icc 0 S ×ˢ univ) :=
  at_angle (scalar_size B (joint_diff joint_nu joint_L)) θ

private theorem continuous_rho :
    ContinuousOn (fun p => |B.phase.rho p θ|) (Icc 0 S ×ˢ univ) :=
  at_angle (scalar_size B PositivePhase.joint_rho) θ

private theorem continuous_acc :
    ContinuousOn (ordinaryLength B.phase θ .acc) (Icc 0 S ×ˢ univ) :=
  B.gradLength_continuous B.log_contDiff

private theorem continuous_k :
    ContinuousOn (ordinaryLength B.phase θ .k) (Icc 0 S ×ˢ univ) :=
  at_angle (second_size B) θ

private theorem continuous_zeta :
    ContinuousOn (ordinaryLength B.phase θ .zeta) (Icc 0 S ×ˢ univ) :=
  at_angle (screen_size B (zeta_screen B.phase)) θ

private theorem continuous_turn :
    ContinuousOn (ordinaryLength B.phase θ .gradN) (Icc 0 S ×ˢ univ) :=
  at_angle (turn_size B) θ

private theorem face_abs {f : ℝ × Space → ℝ} (z : ℝ) {c : ℝ≥0∞} (h : norm B θ z 2 f ≤ c) :
    norm B θ z 2 (fun p => |f p|) ≤ c :=
  (face_mono z fun p _ => (abs_abs (f p)).le).trans ((eLpNorm_norm f).trans_le h)

/-- **Lemma** `st:fd140-1:d-gradient`. For `0 < η ≤ 1` and `M ≥ 0` the bounds
`‖d_Pd‖₂+‖Ld‖₂+‖Lν₀‖₂+‖ρ‖₂ ≤ Mη` and `max(‖ℓ‖₄,‖k‖₄,‖ζ‖₄,‖∇N‖₄) ≤ Mη` on a level give
`‖∇d‖₂ ≤ 7(M+M²)η`. -/
theorem nonaffinity_gradient (z : ℝ) {η M : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) (hM : 0 ≤ M)
    (h₁ : norm B θ z 2 (sectionDLength B θ) +
      norm B θ z 2 (fun p => diff Jt (fun q => (B.phase.jet q θ).d) p (B.phase.L p θ)) +
      norm B θ z 2 (fun p => diff Jt (fun q => (B.phase.jet q θ).nu) p (B.phase.L p θ)) +
      norm B θ z 2 (fun p => B.phase.rho p θ) ≤ ENNReal.ofReal (M * η))
    (h₂ : max (max (norm B θ z 4 (ordinaryLength B.phase θ .acc))
        (norm B θ z 4 (ordinaryLength B.phase θ .k)))
      (max (norm B θ z 4 (ordinaryLength B.phase θ .zeta))
        (norm B θ z 4 (ordinaryLength B.phase θ .gradN))) ≤ ENNReal.ofReal (M * η)) :
    norm B θ z 2 (gradDLength B θ) ≤ ENNReal.ofReal (7 * (M + M ^ 2) * η) := by
  haveI := holder_four
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  obtain ⟨a₁,a₂⟩ := max_le_iff.mp h₃
  obtain ⟨a₃,a₄⟩ := max_le_iff.mp h₄
  have hb : 0 ≤ M * η := by positivity
  have hc : 0 ≤ M * η * (M * η) := by positivity
  have hn (m) (p : ℝ × Space) : 0 ≤ ordinaryLength B.phase θ m p :=
    ordinaryLength_nonneg B.phase θ m p
  have hm {f : ℝ × Space → ℝ} (hf : ContinuousOn f (Icc 0 S ×ˢ univ)) :
      AEStronglyMeasurable f (measure B θ z) := Buffer.BufferSlab.face_measurable (B := B) hf z
  have n₁ := (le_add_right (le_add_right (le_add_right le_rfl))).trans h₁
  have n₂ := face_abs B θ z ((le_add_right (le_add_right (le_add_left le_rfl))).trans h₁)
  have n₃ := face_abs B θ z ((le_add_right (le_add_left le_rfl)).trans h₁)
  have n₄ := face_abs B θ z ((le_add_left le_rfl).trans h₁)
  have m₁ := hm (continuous_sectionD B θ)
  have m₂ := hm (continuous_Ld B θ)
  have m₃ := hm (continuous_Lnu B θ)
  have m₄ := hm (continuous_rho B θ)
  have m₅ := hm (continuous_acc B θ)
  have m₆ := hm (continuous_k B θ)
  have m₇ := hm (continuous_zeta B θ)
  have m₈ := hm (continuous_turn B θ)
  -- the linear terms
  have l₁ := bound_scale (a := 1/2) (by norm_num) (bound_add one_le_two m₂ m₃ hb hb n₂ n₃)
  have l₂ := bound_add one_le_two ((m₂.add m₃).const_mul (1/2)) m₄ (by positivity) hb l₁ n₄
  have l₃ := bound_add one_le_two m₁ (((m₂.add m₃).const_mul (1/2)).add m₄) hb (by positivity)
    n₁ l₂
  -- the products
  have q₁ := bound_product (s := 2) m₅ m₅ hb a₁ a₁
  have q₂ := bound_product (s := 2) m₆ m₆ hb a₂ a₂
  have q₃ := bound_scale zero_le_two (bound_product (s := 2) m₆ m₇ hb a₂ a₃)
  have q₄ := bound_scale zero_le_two (bound_product (s := 2) m₆ m₅ hb a₂ a₁)
  have q₅ := bound_product (s := 2) m₅ m₈ hb a₁ a₄
  have s₁ := bound_add one_le_two (m₅.mul m₅) (m₆.mul m₆) hc hc q₁ q₂
  have s₂ := bound_add one_le_two ((m₆.mul m₇).const_mul 2) ((m₆.mul m₅).const_mul 2)
    (by positivity) (by positivity) q₃ q₄
  have s₃ := bound_add one_le_two ((m₅.mul m₅).add (m₆.mul m₆))
    (((m₆.mul m₇).const_mul 2).add ((m₆.mul m₅).const_mul 2)) (by positivity) (by positivity)
    s₁ s₂
  have s₄ := bound_add one_le_two (((m₅.mul m₅).add (m₆.mul m₆)).add
    (((m₆.mul m₇).const_mul 2).add ((m₆.mul m₅).const_mul 2))) (m₅.mul m₈) (by positivity) hc
    s₃ q₅
  have s₅ := bound_add one_le_two (m₁.add (((m₂.add m₃).const_mul (1/2)).add m₄))
    ((((m₅.mul m₅).add (m₆.mul m₆)).add (((m₆.mul m₇).const_mul 2).add
      ((m₆.mul m₅).const_mul 2))).add (m₅.mul m₈)) (by positivity) (by positivity) l₃ s₄
  refine (face_mono z fun p hp => ?_).trans (s₅.trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [abs_of_nonneg (show 0 ≤ gradDLength B θ p from Real.sqrt_nonneg _)]
    refine (gradD_le hp).trans ((add_le_add le_rfl (normal_d_le hp)).trans (le_of_eq ?_))
    simp only [Pi.add_apply,Pi.mul_apply]
    ring
  · have e : M * η * (M * η) ≤ M ^ 2 * η := by nlinarith [mul_nonneg (sq_nonneg M) hη.le]
    nlinarith

end Norms
end Curvature.FIO.Face
