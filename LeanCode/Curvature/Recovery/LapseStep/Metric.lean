import Curvature.Coulomb.Window.Inclusions.WeakPoisson

/-!
# The metric coefficients of a path of finite order

Step 1 of Lemma `st:classical-lapse:recovery-step`. The values of the metric matrices stay in a
compact set of positive matrices, on which the inverse, the density `√(det g)` and the flux
`√(det g) g⁻¹` are smooth functions. Substitution along the path gives paths of the same finite
order in time in every `C_b^m`. The flux has the ellipticity bounds `Λ^{-5/2}` and `Λ^{5/2}`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix Matrix.Norms.Frobenius RealInnerProductSpace
open scoped Curvature.Coulomb
noncomputable section

namespace Curvature.Recovery.LapseStep

open Coulomb (Mat₃ det_open fluxMap fluxMap_smooth)
open Coulomb.Window (BoundedPath densityMap densityMap_smooth)
open Elliptic.WindowEnergy (Bounds)
open Weighted (X)

/-- Spatially smooth metric matrices comparable to the identity, whose values form a path of class
`Cˡ` in every `C_b^m`. -/
structure MetricArray (s₀ s₁ Λ : ℝ) (l : ℕ∞) (G : ℝ → X → Mat₃) : Prop where
  one_le : 1 ≤ Λ
  smooth : ∀ t ∈ Icc s₀ s₁, ContDiff ℝ ∞ (G t)
  symm : ∀ t ∈ Icc s₀ s₁, ∀ x, (G t x).IsSymm
  bounds : ∀ t ∈ Icc s₀ s₁, ∀ x (v : X), Λ⁻¹ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ G t x *ᵥ v.ofLp ∧
    v.ofLp ⬝ᵥ G t x *ᵥ v.ofLp ≤ Λ * ‖v‖ ^ 2
  bounded : ∀ m, BoundedPath s₀ s₁ l m G

namespace MetricArray

variable {s₀ s₁ Λ t : ℝ} {l : ℕ∞} {G : ℝ → X → Mat₃}

theorem pos (h : MetricArray s₀ s₁ Λ l G) : 0 < Λ := zero_lt_one.trans_le h.one_le

theorem order (h : MetricArray s₀ s₁ Λ l G) : Λ⁻¹ ≤ Λ :=
  (inv_le_one_of_one_le₀ h.one_le).trans h.one_le

theorem det_lower (h : MetricArray s₀ s₁ Λ l G) (ht : t ∈ Icc s₀ s₁) (x : X) :
    Λ⁻¹ ^ 3 ≤ (G t x).det :=
  (positive_matrix_bounds (h.symm t ht x) (inv_pos.mpr h.pos) h.order (h.bounds t ht x)).2.1.1

theorem det_pos (h : MetricArray s₀ s₁ Λ l G) (ht : t ∈ Icc s₀ s₁) (x : X) : 0 < (G t x).det :=
  (pow_pos (inv_pos.mpr h.pos) 3).trans_le (h.det_lower ht x)

/-- The values stay in a compact set of matrices of positive determinant. -/
theorem compact_range (h : MetricArray s₀ s₁ Λ l G) (hs : s₀ ≤ s₁) : ∃ K : Set Mat₃,
    IsCompact K ∧ K ⊆ {A | 0 < A.det} ∧ ∀ t ∈ Icc s₀ s₁, ∀ x, G t x ∈ K := by
  obtain ⟨C, -, hC⟩ := (h.bounded 0).uniform hs
  have hc : Continuous fun A : Mat₃ => A.det := Continuous.matrix_det continuous_id
  refine ⟨Metric.closedBall 0 C ∩ {A | Λ⁻¹ ^ 3 ≤ A.det},
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const hc),
    fun A hA => (pow_pos (inv_pos.mpr h.pos) 3).trans_le hA.2, fun t ht x =>
      ⟨?_, h.det_lower ht x⟩⟩
  have := hC (Connection.Buffer.zero 0) t ht x
  rw [show Mixed.derivs Sobolev.axis (Connection.Buffer.zero 0).val (G t) = G t from rfl] at this
  exact mem_closedBall_zero_iff.mpr this

theorem inverse_smooth : ContDiffOn ℝ ∞ (fun A : Mat₃ => A⁻¹) {A : Mat₃ | 0 < A.det} :=
  ((densityMap_smooth.inv fun _ hA => (Real.sqrt_pos.mpr hA).ne').smul fluxMap_smooth).congr
    fun A hA => by
      have h₀ : densityMap A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
      change _ = (densityMap A)⁻¹ • fluxMap A
      rw [Coulomb.Window.fluxMap_eq, smul_smul, inv_mul_cancel₀ h₀, one_smul]

theorem inverse_field (h : MetricArray s₀ s₁ Λ l G) (ht : t ∈ Icc s₀ s₁) :
    ContDiff ℝ ∞ fun x => (G t x)⁻¹ :=
  inverse_smooth.comp_contDiff (h.smooth t ht) (h.det_pos ht)

theorem density_field (h : MetricArray s₀ s₁ Λ l G) (ht : t ∈ Icc s₀ s₁) :
    ContDiff ℝ ∞ fun x => densityMap (G t x) :=
  densityMap_smooth.comp_contDiff (h.smooth t ht) (h.det_pos ht)

theorem flux_field (h : MetricArray s₀ s₁ Λ l G) (ht : t ∈ Icc s₀ s₁) :
    ContDiff ℝ ∞ fun x => fluxMap (G t x) :=
  fluxMap_smooth.comp_contDiff (h.smooth t ht) (h.det_pos ht)

theorem inverse_symm (h : MetricArray s₀ s₁ Λ l G) (ht : t ∈ Icc s₀ s₁) (x : X) :
    ((G t x)⁻¹).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (h.symm t ht x).eq]

theorem flux_symm (h : MetricArray s₀ s₁ Λ l G) (ht : t ∈ Icc s₀ s₁) (x : X) :
    (fluxMap (G t x)).IsSymm := by
  rw [Matrix.IsSymm, fluxMap, Matrix.transpose_smul, (h.inverse_symm ht x).eq]

theorem inverse_path (h : MetricArray s₀ s₁ Λ l G) (hs : s₀ ≤ s₁) (m : ℕ) :
    BoundedPath s₀ s₁ l m fun t x => (G t x)⁻¹ := by
  obtain ⟨K, hK, hp, hm⟩ := h.compact_range hs
  exact (h.bounded m).comp_compact hK det_open hp inverse_smooth hm

theorem density_path (h : MetricArray s₀ s₁ Λ l G) (hs : s₀ ≤ s₁) (m : ℕ) :
    BoundedPath s₀ s₁ l m fun t x => densityMap (G t x) := by
  obtain ⟨K, hK, hp, hm⟩ := h.compact_range hs
  exact (h.bounded m).comp_compact hK det_open hp densityMap_smooth hm

theorem flux_path (h : MetricArray s₀ s₁ Λ l G) (hs : s₀ ≤ s₁) (m : ℕ) :
    BoundedPath s₀ s₁ l m fun t x => fluxMap (G t x) := by
  obtain ⟨K, hK, hp, hm⟩ := h.compact_range hs
  exact (h.bounded m).comp_compact hK det_open hp fluxMap_smooth hm

/-- The lower and the upper ellipticity constant of the flux. -/
def lower (Λ : ℝ) : ℝ := Λ⁻¹ ^ (3/2:ℝ) / Λ

/-- The upper ellipticity constant of the flux. -/
def upper (Λ : ℝ) : ℝ := Λ ^ (3/2:ℝ) / Λ⁻¹

/-- The constants are `Λ^{-5/2}` and `Λ^{5/2}`. -/
theorem ellipticity (hΛ : 0 < Λ) : lower Λ = Λ ^ (-(5:ℝ)/2) ∧ upper Λ = Λ ^ (5/2:ℝ) := by
  constructor
  · rw [lower, Real.inv_rpow hΛ.le, ← Real.rpow_neg hΛ.le, ← Real.rpow_sub_one hΛ.ne']
    norm_num
  · rw [upper, div_inv_eq_mul, ← Real.rpow_add_one hΛ.ne']
    norm_num

theorem lower_pos (hΛ : 0 < Λ) : 0 < lower Λ :=
  div_pos (Real.rpow_pos_of_pos (inv_pos.mpr hΛ) _) hΛ

theorem flux_form (h : MetricArray s₀ s₁ Λ l G) (ht : t ∈ Icc s₀ s₁) (x v : X) :
    lower Λ * ‖v‖ ^ 2 ≤ ⟪euclideanOperator (fluxMap (G t x)) v, v⟫ ∧
      ⟪euclideanOperator (fluxMap (G t x)) v, v⟫ ≤ upper Λ * ‖v‖ ^ 2 := by
  have he : ⟪euclideanOperator (fluxMap (G t x)) v, v⟫ =
      v.ofLp ⬝ᵥ fluxMap (G t x) *ᵥ v.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rfl
  rw [he]
  exact (Elliptic.LocalBackground.metric_matrix (h.symm t ht x) (inv_pos.mpr h.pos) h.order
    (h.bounds t ht x)).2.2.1 v

theorem lower_le (h : MetricArray s₀ s₁ Λ l G) : lower Λ ≤ upper Λ :=
  div_le_div₀ (Real.rpow_nonneg h.pos.le _) (Real.rpow_le_rpow (inv_pos.mpr h.pos).le h.order
    (by norm_num)) (inv_pos.mpr h.pos) h.order

/-- The flux is uniformly elliptic. -/
theorem flux_bounds (h : MetricArray s₀ s₁ Λ l G) (ht : t ∈ Icc s₀ s₁) :
    Bounds (fun x => fluxMap (G t x)) (lower Λ) (upper Λ) where
  measurable := (h.flux_field ht).continuous.aestronglyMeasurable
  positive := lower_pos h.pos
  order := h.lower_le
  symmetric := .of_forall (h.flux_symm ht)
  lower := .of_forall fun x v => ((h.flux_form ht x v).1)
  upper := .of_forall fun x => (Elliptic.LocalBackground.metric_matrix (h.symm t ht x)
    (inv_pos.mpr h.pos) h.order (h.bounds t ht x)).2.2.2

end MetricArray
end Curvature.Recovery.LapseStep
