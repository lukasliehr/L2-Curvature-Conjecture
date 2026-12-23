import Curvature.Measure.ChartDensity.Metric
import Curvature.Restart.Completed.Spaces.Comparison

/-!
# The leaf volume and the comparison factors

For `st:restart:completed-wave:spaces`. In dimension three the density `√det g` lies between
`Λ^{-3/2}` and `Λ^{3/2}`. Together with the pointwise factor `Λ^{k/2}` for covariant rank `k`
the comparison factor in `Lᵖ` is `Λ^{k/2+3/(2p)}` in both directions, for finite `p`.
-/

open MeasureTheory Module Set
open scoped ENNReal RealInnerProductSpace Matrix
noncomputable section

namespace Curvature.Restart.Completed

open Chart (Form gram)
open Sobolev (Domain axis Gradient)

variable {B : Form (Domain 3)} {Λ : ℝ}

/-- Products of powers of the comparison constant. -/
theorem power_mul (hΛ : 0 < Λ) (s t : ℝ) :
    ENNReal.ofReal (Λ ^ s) * ENNReal.ofReal (Λ ^ t) = ENNReal.ofReal (Λ ^ (s + t)) := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hΛ.le _),Real.rpow_add hΛ]

theorem power_mono (hΛ : 1 ≤ Λ) {s t : ℝ} (h : s ≤ t) :
    ENNReal.ofReal (Λ ^ s) ≤ ENNReal.ofReal (Λ ^ t) :=
  ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hΛ h)

/-- The determinant of a form between `Λ⁻¹` and `Λ`. -/
theorem Elliptic.det_bounds (h : Elliptic B Λ) :
    (gram B (axes 3)).det ∈ Icc (Λ⁻¹ ^ 3) (Λ ^ 3) := by
  have hs : (gram B (axes 3)).IsSymm := Matrix.IsSymm.ext fun i j => h.symm _ _
  have hq (v : Domain 3) : v.ofLp ⬝ᵥ gram B (axes 3) *ᵥ v.ofLp = B v v := by
    conv_rhs => rw [← sum_axis v]
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,dotProduct,Matrix.mulVec,
      Chart.gram_apply,axes_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  refine (elliptic_matrix_bounds hs h.one_le fun v => ?_).2.1
  rw [hq]
  exact ⟨h.lower v,h.upper v⟩

/-- The volume density of a form in the coordinate basis. -/
abbrev density (B : Form (Domain 3)) : ℝ := metricDensity (EuclideanSpace.basisFun (Fin 3) ℝ) B

theorem Elliptic.density_bounds (h : Elliptic B Λ) :
    1 ≤ Λ ^ (3/2:ℝ) * density B ∧ density B ≤ Λ ^ (3/2:ℝ) := by
  obtain ⟨h₁,h₂⟩ := h.det_bounds
  have hΛ := h.pos
  have hd : 0 < (gram B (axes 3)).det := (pow_pos (inv_pos.mpr hΛ) 3).trans_le h₁
  have he : density B = √(gram B (axes 3)).det := by
    rw [density,metricDensity,abs_of_pos hd]
  have hq : √(Λ ^ 3) = Λ ^ (3/2:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul hΛ.le]
    norm_num
  rw [he,← hq]
  refine ⟨?_,Real.sqrt_le_sqrt h₂⟩
  rw [← Real.sqrt_mul (pow_nonneg hΛ.le 3)]
  refine Real.one_le_sqrt.mpr ?_
  calc (1:ℝ) = Λ ^ 3 * Λ⁻¹ ^ 3 := by rw [← mul_pow,mul_inv_cancel₀ hΛ.ne',one_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (pow_nonneg hΛ.le 3)

/-- The leaf volume `√det g dx`. -/
def leafVolume (G : Domain 3 → Form (Domain 3)) : Measure (Domain 3) :=
  volume.withDensity fun x => ENNReal.ofReal (density (G x))

section Measure

variable {G : Domain 3 → Form (Domain 3)} (h : ∀ x, Elliptic (G x) Λ)
include h

theorem leafVolume_le : leafVolume G ≤ ENNReal.ofReal (Λ ^ (3/2:ℝ)) • volume := by
  rw [← withDensity_const]
  exact withDensity_mono (.of_forall fun x => ENNReal.ofReal_le_ofReal (h x).density_bounds.2)

theorem le_leafVolume : volume ≤ ENNReal.ofReal (Λ ^ (3/2:ℝ)) • leafVolume G := by
  rw [leafVolume,← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  conv_lhs => rw [← withDensity_one (μ := (volume : Measure (Domain 3)))]
  refine withDensity_mono (.of_forall fun x => ?_)
  rw [Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_mul (Real.rpow_nonneg (h x).pos.le _)]
  exact ENNReal.one_le_ofReal.mpr (h x).density_bounds.1

omit h in
theorem leafVolume_ac : leafVolume G ≪ volume := withDensity_absolutelyContinuous _ _

theorem ac_leafVolume : volume ≪ leafVolume G :=
  Measure.absolutelyContinuous_of_le_smul (le_leafVolume h)

theorem ae_leafVolume {P : Domain 3 → Prop} : (∀ᵐ x ∂leafVolume G, P x) ↔ ∀ᵐ x, P x :=
  ⟨fun hP => (ac_leafVolume h).ae_le hP,fun hP => leafVolume_ac.ae_le hP⟩

theorem measurable_leafVolume {E : Type*} [TopologicalSpace E] {f : Domain 3 → E} :
    AEStronglyMeasurable f (leafVolume G) ↔ AEStronglyMeasurable f volume :=
  ⟨fun hf => hf.mono_ac (ac_leafVolume h),fun hf => hf.mono_ac leafVolume_ac⟩

variable {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} (hp : p ≠ ⊤)
include hp

omit hp in
theorem power_measure : ENNReal.ofReal (Λ ^ (3/2:ℝ)) ^ (1 / p).toReal =
    ENNReal.ofReal (Λ ^ (3 / (2 * p.toReal))) := by
  have hΛ := (h 0).pos
  rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hΛ _),← Real.rpow_mul hΛ.le,one_div,
    ENNReal.toReal_inv,← div_eq_mul_inv,div_div]

/-- Rank zero, from coordinate to leaf volume. -/
theorem eLpNorm_leaf_le (f : Domain 3 → E) : eLpNorm f p (leafVolume G) ≤
    ENNReal.ofReal (Λ ^ (3 / (2 * p.toReal))) * eLpNorm f p volume := by
  refine (eLpNorm_mono_measure f (leafVolume_le h)).trans (le_of_eq ?_)
  rw [eLpNorm_smul_measure_of_ne_top hp,power_measure h,smul_eq_mul]

/-- Rank zero, from leaf to coordinate volume. -/
theorem eLpNorm_le_leaf (f : Domain 3 → E) : eLpNorm f p volume ≤
    ENNReal.ofReal (Λ ^ (3 / (2 * p.toReal))) * eLpNorm f p (leafVolume G) := by
  refine (eLpNorm_mono_measure f (le_leafVolume h)).trans (le_of_eq ?_)
  rw [eLpNorm_smul_measure_of_ne_top hp,power_measure h,smul_eq_mul]

theorem memLp_leaf {f : Domain 3 → E} : MemLp f p (leafVolume G) ↔ MemLp f p volume :=
  ⟨fun hf => ⟨(measurable_leafVolume h).mp hf.1,(eLpNorm_le_leaf h hp f).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)⟩,
    fun hf => ⟨(measurable_leafVolume h).mpr hf.1,(eLpNorm_leaf_le h hp f).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)⟩⟩

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit h hp in
theorem pointwise_norm {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedAddCommGroup F₂]
    {u : Domain 3 → F₁} {w : Domain 3 → F₂} {s : ℝ} {μ : Measure (Domain 3)}
    (hu : ∀ x, ‖u x‖ ≤ Λ ^ s * ‖w x‖) :
    eLpNorm u p μ ≤ ENNReal.ofReal (Λ ^ s) * eLpNorm w p μ :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall hu) p

/-- Rank one, in both directions. -/
theorem eLpNorm_length (U : Domain 3 → Domain 3 →L[ℝ] F) :
    eLpNorm (fun x => length (G x) (U x)) p (leafVolume G) ≤
        ENNReal.ofReal (Λ ^ (1/2 + 3 / (2 * p.toReal))) * eLpNorm (fun x => arr (U x)) p volume ∧
      eLpNorm (fun x => arr (U x)) p volume ≤
        ENNReal.ofReal (Λ ^ (1/2 + 3 / (2 * p.toReal))) *
          eLpNorm (fun x => length (G x) (U x)) p (leafVolume G) := by
  have hΛ := (h 0).pos
  have hl (x) : ‖length (G x) (U x)‖ = length (G x) (U x) :=
    Real.norm_of_nonneg (Real.sqrt_nonneg _)
  constructor
  · refine (eLpNorm_leaf_le h hp _).trans ?_
    rw [← power_mul hΛ,mul_comm (ENNReal.ofReal (Λ ^ (1/2:ℝ))),mul_assoc]
    refine mul_le_mul_right (pointwise_norm fun x => ?_) _
    rw [hl,← Real.sqrt_eq_rpow]
    exact ((h x).length_bounds (U x)).2
  · refine (pointwise_norm (Λ := Λ) (w := fun x => length (G x) (U x)) (s := 1/2)
      fun x => ?_).trans ?_
    · rw [hl,← Real.sqrt_eq_rpow]
      exact ((h x).length_bounds (U x)).1
    · rw [← power_mul hΛ,mul_assoc]
      exact mul_le_mul_right (eLpNorm_le_leaf h hp _) _

/-- Rank two, in both directions. -/
theorem eLpNorm_length₂ (A : Domain 3 → Domain 3 →L[ℝ] Domain 3 →L[ℝ] F) :
    eLpNorm (fun x => length₂ (G x) (A x)) p (leafVolume G) ≤
        ENNReal.ofReal (Λ ^ (1 + 3 / (2 * p.toReal))) * eLpNorm (fun x => arr₂ (A x)) p volume ∧
      eLpNorm (fun x => arr₂ (A x)) p volume ≤
        ENNReal.ofReal (Λ ^ (1 + 3 / (2 * p.toReal))) *
          eLpNorm (fun x => length₂ (G x) (A x)) p (leafVolume G) := by
  have hΛ := (h 0).pos
  have hl (x) : ‖length₂ (G x) (A x)‖ = length₂ (G x) (A x) :=
    Real.norm_of_nonneg (Real.sqrt_nonneg _)
  constructor
  · refine (eLpNorm_leaf_le h hp _).trans ?_
    rw [← power_mul hΛ,mul_comm (ENNReal.ofReal (Λ ^ (1:ℝ))),mul_assoc]
    refine mul_le_mul_right (pointwise_norm fun x => ?_) _
    rw [hl,Real.rpow_one]
    exact ((h x).length₂_bounds (A x)).2
  · refine (pointwise_norm (Λ := Λ) (w := fun x => length₂ (G x) (A x)) (s := 1)
      fun x => ?_).trans ?_
    · rw [hl,Real.rpow_one]
      exact ((h x).length₂_bounds (A x)).1
    · rw [← power_mul hΛ,mul_assoc]
      exact mul_le_mul_right (eLpNorm_le_leaf h hp _) _

end Measure

end Curvature.Restart.Completed
