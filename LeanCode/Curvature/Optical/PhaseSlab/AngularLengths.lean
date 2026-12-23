import Curvature.Optical.PhaseSlab.AngularCommute
import Curvature.Optical.PhaseSlab.AngularProducts

/-!
# Lengths of angular derivatives of products

For `st:fd115-1:exterior-input`. The product rule for the round Hessian of a function times a map to
`ℝ³`, the rule for an inverse, and the resulting bounds for the square-sum lengths. A linear map of
the values changes the lengths by its bound.
-/

open Filter Module Set Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.PhaseSlab

open Angular (Space Sphere planeAt)
open Chart (Form)
open Dispersive (angularD)

/-! ### Product and inverse rules -/

section Rules

variable {θ : Sphere} {c : Sphere → ℝ} {Y Z : Sphere → Space}

/-- The round Hessian of `cY`. -/
theorem roundH_smul (hc : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ c θ) (hY : ContMDiffAt (𝓡 2) 𝓘(ℝ,Space) ∞ Y θ)
    (v e : planeAt θ) : roundH (fun ν => c ν • Y ν) θ v e =
      c θ • roundH Y θ v e + roundH c θ v e • Y θ +
        (angularD c θ v • angularD Y θ e + angularD c θ e • angularD Y θ v) := by
  refine PiLp.ext fun i => ?_
  let π := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i
  have hp : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun ν => π (Y ν)) θ :=
    π.contDiff.contMDiff.contMDiffAt.comp θ hY
  have h1 : π (roundH (fun ν => c ν • Y ν) θ v e) = roundH (fun ν => c ν * π (Y ν)) θ v e := by
    have h := roundH_clm (f := fun ν => c ν • Y ν) π (hc.smul hY) v e
    rw [← h]
    rfl
  have h2 := (angular_mul hc hp v e).2
  rw [roundH_clm π hY,angularD_clm π hY,angularD_clm π hY] at h2
  change π (roundH (fun ν => c ν • Y ν) θ v e) = _
  rw [h1,h2]
  change _ = c θ * π (roundH Y θ v e) + roundH c θ v e * π (Y θ) +
    (angularD c θ v * π (angularD Y θ e) + angularD c θ e * π (angularD Y θ v))
  ring

/-- The round Hessian depends on the germ of the function. -/
theorem roundH_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : Sphere → F}
    (h : f =ᶠ[𝓝 θ] g) : roundH f θ = roundH g θ := by
  have hr : Tendsto Initial.Coercivity.radial (𝓝 θ.val) (𝓝 θ) := by
    have h1 := (radial_smooth_at (ne_zero_of_mem_unit_sphere θ)).continuousAt.tendsto
    rwa [Initial.Coercivity.radial_unit] at h1
  have h1 : f ∘ Initial.Coercivity.radial =ᶠ[𝓝 θ.val] g ∘ Initial.Coercivity.radial :=
    hr.eventually h
  rw [roundH,roundH,h1.fderiv.fderiv_eq,h1.fderiv_eq]

theorem roundH_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : F) :
    roundH (fun _ : Sphere => a) θ = 0 := by
  have h1 : (fun _ : Sphere => a) ∘ Initial.Coercivity.radial = fun _ => a := rfl
  have h2 : fderiv ℝ (fun _ : Space => a) = fun _ => 0 := funext fun x => fderiv_const_apply a
  have h3 : fderiv ℝ (fun _ : Space => (0 : Space →L[ℝ] F)) θ.val = 0 := fderiv_const_apply _
  rw [roundH,h1,h2,h3]
  ext v e
  simp

section Sums

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : Sphere → F}

theorem roundH_sub_const (f : Sphere → F) (a : F) : roundH (fun ν => f ν - a) θ = roundH f θ := by
  have h1 : (fun ν => f ν - a) ∘ Initial.Coercivity.radial =
      fun x => (f ∘ Initial.Coercivity.radial) x - a := rfl
  have h2 : fderiv ℝ (fun x => (f ∘ Initial.Coercivity.radial) x - a) =
      fderiv ℝ (f ∘ Initial.Coercivity.radial) := funext fun x => fderiv_sub_const a
  rw [roundH,h1,h2]
  rfl

/-- The first two angular derivatives of a sum. -/
theorem angular_jets_add (hf : ContMDiffAt (𝓡 2) 𝓘(ℝ,F) ∞ f θ)
    (hg : ContMDiffAt (𝓡 2) 𝓘(ℝ,F) ∞ g θ) :
    angularD (fun ν => f ν + g ν) θ = angularD f θ + angularD g θ ∧
    roundH (fun ν => f ν + g ν) θ = roundH f θ + roundH g θ := by
  have hz : ContMDiffAt (𝓡 2) 𝓘(ℝ,F × F) ∞ (fun ν => (f ν,g ν)) θ := hf.prodMk_space hg
  let L : F × F →L[ℝ] F := .fst ℝ F F + .snd ℝ F F
  constructor
  · ext v
    have h1 := angularD_clm (.fst ℝ F F) hz v
    have h2 := angularD_clm (.snd ℝ F F) hz v
    exact (angularD_clm L hz v).trans (congrArg₂ (· + ·) h1.symm h2.symm)
  · ext v e
    have h1 := roundH_clm (.fst ℝ F F) hz v e
    have h2 := roundH_clm (.snd ℝ F F) hz v e
    exact (roundH_clm L hz v e).trans (congrArg₂ (· + ·) h1.symm h2.symm)

end Sums

/-- `∇^σd c⁻¹ = 2c⁻³ dc ⊗ dc - c⁻² ∇^σd c`. -/
theorem roundH_inv (hc : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ c θ) (h0 : c θ ≠ 0) (v e : planeAt θ) :
    roundH (fun ν => (c ν)⁻¹) θ v e =
      2 * (c θ ^ 3)⁻¹ * (angularD c θ v * angularD c θ e) - (c θ ^ 2)⁻¹ * roundH c θ v e := by
  have hi : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun ν => (c ν)⁻¹) θ :=
    (contDiffAt_inv ℝ h0).contMDiffAt.comp θ hc
  have h1 := (angular_mul hc hi v e).2
  have h2 : (fun ν => c ν * (c ν)⁻¹) =ᶠ[𝓝 θ] fun _ => (1:ℝ) := by
    filter_upwards [hc.continuousAt.eventually_ne h0] with ν hν
    exact mul_inv_cancel₀ hν
  have h3 : roundH (fun ν => c ν * (c ν)⁻¹) θ v e = 0 := by
    rw [roundH_congr h2,roundH_const]
    rfl
  rw [h3,angularD_inv (hc.mdifferentiableAt (by simp)) h0,
    angularD_inv (hc.mdifferentiableAt (by simp)) h0] at h1
  field_simp at h1 ⊢
  linarith

end Rules

/-! ### Lengths as norms of arrays -/

section Lengths

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {g : Form V} {g' : Form W} {θ : Sphere}

/-- The square sum of the values on the basis of the plane. -/
def valueLength (b : planeAt θ → planeAt θ → V) : ℝ :=
  √(∑ a, ∑ c, ‖b (planeBasis θ a) (planeBasis θ c)‖^2)

omit [NormedSpace ℝ V] in
private theorem valueLength_norm (b : planeAt θ → planeAt θ → V) : valueLength b =
    ‖(WithLp.toLp 2 fun z => b (planeBasis θ z.1) (planeBasis θ z.2) :
      PiLp 2 fun _ : Fin 2 × Fin 2 => V)‖ := by
  rw [PiLp.norm_eq_of_L2,Fintype.sum_prod_type]
  rfl

omit [NormedSpace ℝ V] in
theorem valueLength_add (b b' : planeAt θ → planeAt θ → V) :
    valueLength (fun v e => b v e + b' v e) ≤ valueLength b + valueLength b' := by
  simp only [valueLength_norm]
  exact norm_add_le (WithLp.toLp 2 fun z => b (planeBasis θ z.1) (planeBasis θ z.2) :
    PiLp 2 fun _ : Fin 2 × Fin 2 => V) (WithLp.toLp 2 fun z =>
      b' (planeBasis θ z.1) (planeBasis θ z.2))

theorem length₂_value (hg : ∀ x, g x x = ‖x‖^2) (B : planeAt θ →L[ℝ] planeAt θ →L[ℝ] V) :
    length₂ g B = valueLength fun v e => B v e := by
  simp only [length₂,hg]
  rfl

theorem length₁_nonneg (g : Form V) (A : planeAt θ →L[ℝ] V) : 0 ≤ length₁ g A := Real.sqrt_nonneg _

theorem length₂_nonneg (g : Form V) (B : planeAt θ →L[ℝ] planeAt θ →L[ℝ] V) : 0 ≤ length₂ g B :=
  Real.sqrt_nonneg _

theorem length₁_sq_eq (hg : ∀ x, g x x = ‖x‖^2) (A : planeAt θ →L[ℝ] V) :
    length₁ g A ^ 2 = ∑ a, ‖A (planeBasis θ a)‖^2 := by
  rw [length₁,Real.sq_sqrt (Finset.sum_nonneg fun a _ => by rw [hg]; positivity)]
  simp only [hg]

theorem length₁_add_le (hg : ∀ x, g x x = ‖x‖^2) (A A' : planeAt θ →L[ℝ] V) :
    length₁ g (A + A') ≤ length₁ g A + length₁ g A' := by
  have h (A : planeAt θ →L[ℝ] V) : length₁ g A =
      ‖(WithLp.toLp 2 fun a => A (planeBasis θ a) : PiLp 2 fun _ : Fin 2 => V)‖ := by
    rw [PiLp.norm_eq_of_L2,length₁]
    simp only [hg]
  rw [h,h,h]
  exact norm_add_le (WithLp.toLp 2 fun a => A (planeBasis θ a) : PiLp 2 fun _ : Fin 2 => V)
    (WithLp.toLp 2 fun a => A' (planeBasis θ a))

theorem length₂_add_le (hg : ∀ x, g x x = ‖x‖^2) (B B' : planeAt θ →L[ℝ] planeAt θ →L[ℝ] V) :
    length₂ g (B + B') ≤ length₂ g B + length₂ g B' := by
  rw [length₂_value hg,length₂_value hg,length₂_value hg]
  exact valueLength_add (fun v e => B v e) fun v e => B' v e

/-- Bounds on the values pass to the lengths. -/
theorem length₂_le_mul (hg : ∀ x, g x x = ‖x‖^2) {B : planeAt θ →L[ℝ] planeAt θ →L[ℝ] V}
    {B' : planeAt θ →L[ℝ] planeAt θ →L[ℝ] W} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ v e, √(g' (B' v e) (B' v e)) ≤ K * ‖B v e‖) : length₂ g' B' ≤ K * length₂ g B := by
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hK (length₂_nonneg _ _),?_⟩
  rw [mul_pow,length₂,Real.sq_sqrt (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ => by
    rw [hg]; positivity),Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [hg,← mul_pow]
  exact (Real.sqrt_le_left (by positivity)).mp (h _ _)

/-- The length of a tensor product of two linear maps on the plane. -/
theorem valueLength_tensor (hg : ∀ x, g x x = ‖x‖^2) (α : planeAt θ →L[ℝ] ℝ)
    (A : planeAt θ →L[ℝ] V) : valueLength (fun v e => α v • A e) =
      length₁ (ContinuousLinearMap.mul ℝ ℝ) α * length₁ g A := by
  have hm (x : ℝ) : ContinuousLinearMap.mul ℝ ℝ x x = ‖x‖^2 := by
    rw [ContinuousLinearMap.mul_apply',Real.norm_eq_abs,sq_abs,sq]
  refine (Real.sqrt_eq_iff_eq_sq (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ => by
    positivity) (mul_nonneg (length₁_nonneg _ _) (length₁_nonneg _ _))).mpr ?_
  rw [mul_pow,length₁_sq_eq hm,length₁_sq_eq hg,Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by rw [norm_smul,mul_pow]

omit [NormedSpace ℝ V] in
theorem valueLength_flip (b : planeAt θ → planeAt θ → V) :
    valueLength (fun v e => b e v) = valueLength b :=
  congrArg Real.sqrt Finset.sum_comm

theorem valueLength_smul (c : ℝ) (b : planeAt θ → planeAt θ → V) :
    valueLength (fun v e => c • b v e) = |c| * valueLength b := by
  rw [valueLength,valueLength,← Real.sqrt_sq (abs_nonneg c),← Real.sqrt_mul (sq_nonneg _),
    Finset.mul_sum]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun a _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c' _ => by rw [norm_smul,mul_pow,Real.norm_eq_abs]

theorem valueLength_const (β : planeAt θ → planeAt θ → ℝ) (y : V) :
    valueLength (fun v e => β v e • y) = valueLength β * ‖y‖ := by
  rw [valueLength,valueLength,← Real.sqrt_sq (norm_nonneg y),← Real.sqrt_mul
    (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ => by positivity),Finset.sum_mul]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun a _ => ?_)
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => by rw [norm_smul,mul_pow]

/-- The operator norm controls the length of a linear functional up to `√2`. -/
theorem length₁_le_norm (hg : ∀ x, g x x = ‖x‖^2) (A : planeAt θ →L[ℝ] V) :
    length₁ g A ≤ √2 * ‖A‖ := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt zero_le_two]
  have h1 (a : Fin 2) : g (A (planeBasis θ a)) (A (planeBasis θ a)) ≤ ‖A‖^2 := by
    rw [hg]
    refine pow_le_pow_left₀ (norm_nonneg _) ((A.le_opNorm _).trans_eq ?_) 2
    rw [(planeBasis θ).norm_eq_one,mul_one]
  exact (Finset.sum_le_sum fun a _ => h1 a).trans_eq (by simp)

end Lengths

/-! ### Bounds for products -/

section Bounds

variable {θ : Sphere} {c : Sphere → ℝ} {Y : Sphere → Space}

local notation "ε" => innerSL ℝ (E := Space)
local notation "μ" => ContinuousLinearMap.mul ℝ ℝ

theorem euclid_sq (x : Space) : innerSL ℝ x x = ‖x‖^2 := real_inner_self_eq_norm_sq x

theorem scalar_sq (x : ℝ) : ContinuousLinearMap.mul ℝ ℝ x x = ‖x‖^2 := by
  rw [ContinuousLinearMap.mul_apply',Real.norm_eq_abs,sq_abs,sq]

/-- `|∇^σd(cY)| ≤ |c||∇^σdY| + |∇^σdc||Y| + 2|dc||dY|`. -/
theorem length₂_roundH_smul (hc : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ c θ)
    (hY : ContMDiffAt (𝓡 2) 𝓘(ℝ,Space) ∞ Y θ) :
    length₂ ε (roundH (fun ν => c ν • Y ν) θ) ≤
      |c θ| * length₂ ε (roundH Y θ) + length₂ μ (roundH c θ) * ‖Y θ‖ +
        2 * (length₁ μ (angularD c θ) * length₁ ε (angularD Y θ)) := by
  rw [length₂_value euclid_sq,length₂_value euclid_sq,length₂_value scalar_sq,
    ← valueLength_smul,← valueLength_const]
  simp only [roundH_smul hc hY]
  refine (valueLength_add _ _).trans (add_le_add (valueLength_add _ _) ?_)
  refine (valueLength_add _ _).trans_eq ?_
  rw [valueLength_flip (fun v e => angularD c θ v • angularD Y θ e),
    valueLength_tensor euclid_sq]
  ring

/-- `|dc⁻¹| = c⁻²|dc|` and `|∇^σdc⁻¹| ≤ c⁻²|∇^σdc| + 2|c|⁻³|dc|²`. -/
theorem length_inverse (hc : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ c θ) (h0 : c θ ≠ 0) :
    length₁ μ (angularD (fun ν => (c ν)⁻¹) θ) = (c θ ^ 2)⁻¹ * length₁ μ (angularD c θ) ∧
    length₂ μ (roundH (fun ν => (c ν)⁻¹) θ) ≤
      (c θ ^ 2)⁻¹ * length₂ μ (roundH c θ) + 2 * (|c θ| ^ 3)⁻¹ * length₁ μ (angularD c θ) ^ 2 := by
  constructor
  · refine (pow_left_inj₀ (length₁_nonneg _ _) (mul_nonneg (by positivity) (length₁_nonneg _ _))
      two_ne_zero).mp ?_
    rw [mul_pow,length₁_sq_eq scalar_sq,length₁_sq_eq scalar_sq,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [angularD_inv (hc.mdifferentiableAt (by simp)) h0,norm_neg,norm_mul,mul_pow,
      Real.norm_of_nonneg (by positivity : 0 ≤ (c θ ^ 2)⁻¹)]
  · have h1 : (fun v e : planeAt θ => roundH (fun ν => (c ν)⁻¹) θ v e) = fun v e =>
        (2 * (c θ ^ 3)⁻¹) • (angularD c θ v • angularD c θ e) +
          (-(c θ ^ 2)⁻¹) • roundH c θ v e := by
      funext v e
      rw [roundH_inv hc h0]
      simp only [smul_eq_mul]
      ring
    rw [length₂_value scalar_sq,length₂_value scalar_sq,h1]
    refine (valueLength_add _ _).trans_eq ?_
    rw [valueLength_smul,valueLength_smul,valueLength_tensor scalar_sq,abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ (c θ ^ 2)⁻¹),abs_mul,abs_inv,abs_pow,
      abs_of_nonneg (zero_le_two (α := ℝ))]
    ring

/-- The Hessian of the inclusion has length `√2`, as its differential. -/
theorem length_position : length₁ ε (angularD (fun ν : Sphere => (ν : Space)) θ) = √2 ∧
    length₂ ε (roundH (fun ν : Sphere => (ν : Space)) θ) = √2 := by
  constructor
  · refine congrArg Real.sqrt ?_
    have h (a : Fin 2) : ε (angularD (fun ν : Sphere => (ν : Space)) θ (planeBasis θ a))
        (angularD (fun ν : Sphere => (ν : Space)) θ (planeBasis θ a)) = 1 := by
      rw [angularD_position,euclid_sq]
      change ‖planeBasis θ a‖^2 = 1
      rw [(planeBasis θ).norm_eq_one,one_pow]
    simp only [h]
    norm_num
  · refine congrArg Real.sqrt ?_
    have h (a b : Fin 2) : ε (roundH (fun ν : Sphere => (ν : Space)) θ (planeBasis θ a)
        (planeBasis θ b)) (roundH (fun ν : Sphere => (ν : Space)) θ (planeBasis θ a)
          (planeBasis θ b)) = if a = b then 1 else 0 := by
      rw [roundH_position,euclid_sq,norm_neg,norm_smul,norm_eq_of_mem_sphere θ,mul_one,
        orthonormal_iff_ite.mp (planeBasis θ).orthonormal a b]
      split_ifs <;> simp
    simp only [h,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    norm_num

end Bounds
end Curvature.Optical.PhaseSlab
