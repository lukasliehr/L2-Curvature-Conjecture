import Curvature.Coulomb.Window.Coefficients
import Curvature.Coulomb.Window.Inclusions.Paths
import Curvature.Elliptic.LocalBackground

/-!
# Coefficients of a uniformly controlled coordinate metric

Lemma `st:fd007-1:window-metric`. The matrices of the metric lie in one compact set of matrices of
positive determinant, on which the density, the flux and the gradient of the density are smooth
functions of the matrix. Hence all of them are paths of bounded fields of every order. The gradient
of the metric is a path in `L³` by the inclusion of `H²`, and the chain rule gives the gradient of
the density.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Window

open Sobolev (axis classicalGradient)
open Weighted (X)

/-- The density `√(det G)` as a function of the metric matrix. -/
def densityMap (G : Mat₃) : ℝ := √G.det

theorem fluxMap_eq (G : Mat₃) : fluxMap G = densityMap G • G⁻¹ := rfl

theorem densityMap_smooth : ContDiffOn ℝ ∞ densityMap {G : Mat₃ | 0 < G.det} := by
  have hd : ContDiff ℝ ∞ fun G : Mat₃ => G.det := by
    simp only [Matrix.det_apply]
    exact ContDiff.sum fun σ _ => (contDiff_prod fun i _ =>
      (Matrix.entryLinearMap ℝ ℝ (σ i) i).toContinuousLinearMap.contDiff).const_smul _
  exact fun G hG => (hd.contDiffAt.sqrt (ne_of_gt hG)).contDiffWithinAt

/-- The gradient of the density with respect to the matrix, for the Frobenius product. -/
def densitySlope (G : Mat₃) : Mat₃ :=
  (InnerProductSpace.toDual ℝ Mat₃).symm (fderiv ℝ densityMap G)

theorem densitySlope_inner (G H : Mat₃) : ⟪densitySlope G, H⟫ = fderiv ℝ densityMap G H :=
  InnerProductSpace.toDual_symm_apply

theorem densitySlope_smooth : ContDiffOn ℝ ∞ densitySlope {G : Mat₃ | 0 < G.det} :=
  (InnerProductSpace.toDual ℝ Mat₃).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (densityMap_smooth.fderiv_of_isOpen det_open (by simp))

/-- A spatially smooth metric with uniform bounds whose values and gradients are paths of every
order. For positive length these are smooth paths, and on a singleton interval they are the
memberships at the single time. -/
structure MetricPath (s₀ s₁ a b : ℝ) (g : ℝ → X → Mat₃) : Prop where
  lower : 0 < a
  order : a ≤ b
  smooth : ∀ t ∈ Icc s₀ s₁, ContDiff ℝ ∞ (g t)
  symm : ∀ t ∈ Icc s₀ s₁, ∀ x, (g t x).IsSymm
  bounds : ∀ t ∈ Icc s₀ s₁, ∀ x (v : X), a * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ g t x *ᵥ v.ofLp ∧
    v.ofLp ⬝ᵥ g t x *ᵥ v.ofLp ≤ b * ‖v‖ ^ 2
  bounded : ∀ m, BoundedPath s₀ s₁ ⊤ m g
  gradient : ∀ m, SobolevPath s₀ s₁ ⊤ m fun t => classicalGradient (g t)

namespace MetricPath

variable {s₀ s₁ a b : ℝ} {g : ℝ → X → Mat₃}

theorem det_lower (h : MetricPath s₀ s₁ a b g) {t : ℝ} (ht : t ∈ Icc s₀ s₁) (x : X) :
    a ^ 3 ≤ (g t x).det :=
  (positive_matrix_bounds (h.symm t ht x) h.lower h.order (h.bounds t ht x)).2.1.1

theorem det_pos (h : MetricPath s₀ s₁ a b g) {t : ℝ} (ht : t ∈ Icc s₀ s₁) (x : X) :
    0 < (g t x).det := (pow_pos h.lower 3).trans_le (h.det_lower ht x)

theorem compact_range (h : MetricPath s₀ s₁ a b g) (hs : s₀ ≤ s₁) : ∃ K : Set Mat₃, IsCompact K ∧
    K ⊆ {G | 0 < G.det} ∧ ∀ t ∈ Icc s₀ s₁, ∀ x, g t x ∈ K := by
  obtain ⟨C, -, hC⟩ := (h.bounded 0).uniform hs
  have hc : Continuous fun G : Mat₃ => G.det := Continuous.matrix_det continuous_id
  refine ⟨Metric.closedBall 0 C ∩ {G | a ^ 3 ≤ G.det},
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const hc),
    fun G hG => (pow_pos h.lower 3).trans_le hG.2, fun t ht x => ⟨?_, h.det_lower ht x⟩⟩
  have := hC (Connection.Buffer.zero 0) t ht x
  rw [show Mixed.derivs axis (Connection.Buffer.zero 0).val (g t) = g t from rfl] at this
  exact mem_closedBall_zero_iff.mpr this

theorem density_smooth (h : MetricPath s₀ s₁ a b g) {t : ℝ} (ht : t ∈ Icc s₀ s₁) :
    ContDiff ℝ ∞ fun x => densityMap (g t x) :=
  densityMap_smooth.comp_contDiff (h.smooth t ht) (h.det_pos ht)

theorem flux_smooth (h : MetricPath s₀ s₁ a b g) {t : ℝ} (ht : t ∈ Icc s₀ s₁) :
    ContDiff ℝ ∞ fun x => fluxMap (g t x) :=
  fluxMap_smooth.comp_contDiff (h.smooth t ht) (h.det_pos ht)

theorem flux_symm (h : MetricPath s₀ s₁ a b g) {t : ℝ} (ht : t ∈ Icc s₀ s₁) (x : X) :
    (fluxMap (g t x)).IsSymm := by
  rw [Matrix.IsSymm, fluxMap, Matrix.transpose_smul, Matrix.transpose_nonsing_inv,
    (h.symm t ht x).eq]

theorem density_path (h : MetricPath s₀ s₁ a b g) (hs : s₀ ≤ s₁) (m : ℕ) :
    BoundedPath s₀ s₁ ⊤ m fun t x => densityMap (g t x) := by
  obtain ⟨K, hK, hp, hm⟩ := h.compact_range hs
  exact (h.bounded m).comp_compact hK det_open hp densityMap_smooth hm

theorem flux_path (h : MetricPath s₀ s₁ a b g) (hs : s₀ ≤ s₁) (m : ℕ) :
    BoundedPath s₀ s₁ ⊤ m fun t x => fluxMap (g t x) := by
  obtain ⟨K, hK, hp, hm⟩ := h.compact_range hs
  exact (h.bounded m).comp_compact hK det_open hp fluxMap_smooth hm

theorem slope_path (h : MetricPath s₀ s₁ a b g) (hs : s₀ ≤ s₁) (m : ℕ) :
    BoundedPath s₀ s₁ ⊤ m fun t x => densitySlope (g t x) := by
  obtain ⟨K, hK, hp, hm⟩ := h.compact_range hs
  exact (h.bounded m).comp_compact hK det_open hp densitySlope_smooth hm

theorem density_gradient (h : MetricPath s₀ s₁ a b g) {t : ℝ} (ht : t ∈ Icc s₀ s₁) (x : X) :
    classicalGradient (fun y => densityMap (g t y)) x =
      ∑ i, slotL ℝ i ⟪densitySlope (g t x), classicalGradient (g t) x i⟫ := by
  rw [sum_slotL]
  refine congrArg (WithLp.toLp 2) (funext fun i => ?_)
  have h₁ : DifferentiableAt ℝ densityMap (g t x) :=
    ((densityMap_smooth.contDiffAt (det_open.mem_nhds (h.det_pos ht x))).differentiableAt
      (by simp))
  have h₂ : DifferentiableAt ℝ (g t) x := (h.smooth t ht).differentiable (by simp) x
  rw [densitySlope_inner, show (fun y => densityMap (g t y)) = densityMap ∘ g t from rfl,
    fderiv_comp x h₁ h₂]
  rfl

theorem gradient_cube (h : MetricPath s₀ s₁ a b g) (hs : s₀ ≤ s₁) :
    LebesguePath 3 s₀ s₁ ⊤ fun t => classicalGradient fun x => densityMap (g t x) := by
  have h₁ : LebesguePath 3 s₀ s₁ ⊤ fun t => classicalGradient (g t) :=
    (h.gradient 2).power 3 (by norm_num)
  have h₂ : LebesguePath ⊤ s₀ s₁ ⊤ fun t x => densitySlope (g t x) :=
    (h.slope_path hs 0).toMultiplier.lebesgue
  refine (LebesguePath.sum Finset.univ fun i _ => ((h₂.apply₂ (q := 3) (s := 3)
    (innerSL ℝ : Mat₃ →L[ℝ] Mat₃ →L[ℝ] ℝ)
      (h₁.linear (PiLp.proj 2 (fun _ : Fin 3 => Mat₃) i : _ →L[ℝ] Mat₃))).linear
        (slotL ℝ i))).congr fun t ht => .of_forall fun x => ?_
  exact (h.density_gradient ht x).symm

/-- **Lemma `st:fd007-1:window-metric`.** The density `ρ = √(det g)` and the flux `q = ρ g⁻¹` are
paths of bounded fields of every order, the gradient of the density is a path in `L³`, and the
pointwise bounds hold with `λ = a^{3/2}/b` and `Λ = b^{3/2}/a`. -/
theorem window_metric (h : MetricPath s₀ s₁ a b g) (hs : s₀ ≤ s₁) :
    (∀ m, BoundedPath s₀ s₁ ⊤ m fun t x => densityMap (g t x)) ∧
      (∀ m, BoundedPath s₀ s₁ ⊤ m fun t x => fluxMap (g t x)) ∧
      (LebesguePath 3 s₀ s₁ ⊤ fun t => classicalGradient fun x => densityMap (g t x)) ∧
      ∀ t ∈ Icc s₀ s₁, ∀ x,
        (a ^ (3/2:ℝ) ≤ densityMap (g t x) ∧ densityMap (g t x) ≤ b ^ (3/2:ℝ)) ∧
        (fluxMap (g t x)).IsSymm ∧
        (∀ v : X, a ^ (3/2:ℝ) / b * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ fluxMap (g t x) *ᵥ v.ofLp ∧
          v.ofLp ⬝ᵥ fluxMap (g t x) *ᵥ v.ofLp ≤ b ^ (3/2:ℝ) / a * ‖v‖ ^ 2) ∧
        ‖euclideanOperator (fluxMap (g t x))‖ ≤ b ^ (3/2:ℝ) / a := by
  refine ⟨h.density_path hs, h.flux_path hs, h.gradient_cube hs, fun t ht x => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := Elliptic.LocalBackground.metric_matrix (h.symm t ht x) h.lower h.order
    (h.bounds t ht x)
  exact ⟨⟨h₁, h₂⟩, h.flux_symm ht x, h₃, h₄⟩

end MetricPath
end Curvature.Coulomb.Window
