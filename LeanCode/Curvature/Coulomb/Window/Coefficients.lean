import Curvature.Analysis.PositiveMatrix
import Curvature.Coulomb.Data.ConnectionPaths
import Curvature.Coulomb.Data.Coordinate
import Curvature.Coulomb.Data.Singleton
import Curvature.Coulomb.Window.ClassDerivative
import Curvature.Coulomb.Window.DivergenceTrace
import Curvature.Einstein.Reduction
import Curvature.Sobolev.Multipliers.Classical

/-!
# Divergence coefficients of a window

Lemma `st:fd043-1:window-coefficients`. The eigenvalues of the metric lie in `[Λ⁻¹, Λ]`, which
bounds the density and the flux matrix `q = √(det g) g⁻¹`. On matrices with determinant bounded
below, `q` and `q⁻¹` are smooth functions of `g`. A smooth function on a neighbourhood of a
compact set extends to a smooth function on all matrices, so both are smooth paths of bounded
fields of every order.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Matrix Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X)
open CoordinateDensity (matrix density form)
open MetricWeights (Comparable)
open Mixed (derivs)
open Sobolev (axis MultiIndex)
open Window (BoundedPath mixed)
open Connection.Buffer (Cb JointSmooth)

local notation "I" => 𝓘(ℝ, X)

section Matrices

variable {g : BilinearField I X} {Λ : ℝ}

theorem matrix_symm (hg : IsRiemannian I g) (x : X) : (matrix g x).IsSymm :=
  Matrix.IsSymm.ext fun _ _ => hg.symm x _ _

theorem comparable_matrix (h : Comparable g Λ) (x z : X) :
    Λ⁻¹ * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ matrix g x *ᵥ z.ofLp ∧
      z.ofLp ⬝ᵥ matrix g x *ᵥ z.ofLp ≤ Λ * ‖z‖ ^ 2 := by
  have he : z.ofLp ⬝ᵥ matrix g x *ᵥ z.ofLp = g x z z := MetricWeights.quadratic g x z
  rw [he]
  exact h x z

/-- Bounds of the density, the inverse metric and the flux on one leaf. -/
theorem coefficient_bounds (hg : IsRiemannian I g) (hΛ : 1 ≤ Λ) (h : Comparable g Λ) (x : X) :
    (flux g x).IsSymm ∧ (Λ ^ (-(3:ℝ)/2) ≤ density g x ∧ density g x ≤ Λ ^ (3/2:ℝ)) ∧
      (∀ z : X, Λ⁻¹ * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ (matrix g x)⁻¹ *ᵥ z.ofLp ∧
        z.ofLp ⬝ᵥ (matrix g x)⁻¹ *ᵥ z.ofLp ≤ Λ * ‖z‖ ^ 2) ∧
      (∀ z : X, Λ ^ (-(5:ℝ)/2) * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ flux g x *ᵥ z.ofLp ∧
        z.ofLp ⬝ᵥ flux g x *ᵥ z.ofLp ≤ Λ ^ (5/2:ℝ) * ‖z‖ ^ 2) ∧
      ∀ (l : ℝ) (v : Fin 3 → ℝ), v ≠ 0 → (matrix g x)⁻¹ *ᵥ v = l • v → l ∈ Icc Λ⁻¹ Λ := by
  have h₀ : 0 < Λ := zero_lt_one.trans_le hΛ
  have hm := positive_matrix_bounds (matrix_symm hg x) (inv_pos.mpr h₀)
    ((inv_le_one_of_one_le₀ hΛ).trans hΛ) (comparable_matrix h x)
  have hd := (ComparableCoordinates.metric_comparison.{0} hg hΛ h).2.2.2.2.2 x
  have hi (z : X) := hm.2.2 z
  simp only [inv_inv] at hi
  have hρ : 0 < density g x := density_positive hg x
  have hq (z : X) : z.ofLp ⬝ᵥ flux g x *ᵥ z.ofLp =
      density g x * (z.ofLp ⬝ᵥ (matrix g x)⁻¹ *ᵥ z.ofLp) := by
    rw [show flux g x = density g x • (matrix g x)⁻¹ from rfl, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul]
  refine ⟨?_, hd, hi, fun z => ?_, fun l v hv he => ?_⟩
  · refine Matrix.IsSymm.ext fun i j => ?_
    rw [flux_entry, flux_entry, matrix_inverse_symm hg]
  · have hz : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
    have e₁ : Λ ^ (-(5:ℝ)/2) = Λ ^ (-(3:ℝ)/2) * Λ⁻¹ := by
      rw [← Real.rpow_neg_one Λ, ← Real.rpow_add h₀]
      norm_num
    have e₂ : Λ ^ (5/2:ℝ) = Λ ^ (3/2:ℝ) * Λ := by
      nth_rewrite 3 [← Real.rpow_one Λ]
      rw [← Real.rpow_add h₀]
      norm_num
    have hl : 0 ≤ Λ⁻¹ * ‖z‖ ^ 2 := mul_nonneg (inv_pos.mpr h₀).le hz
    rw [hq, e₁, e₂, mul_assoc, mul_assoc]
    exact ⟨mul_le_mul hd.1 (hi z).1 hl hρ.le,
      mul_le_mul hd.2 (hi z).2 (hl.trans (hi z).1) (Real.rpow_nonneg h₀.le _)⟩
  · let z : X := WithLp.toLp 2 v
    have hz : 0 < ‖z‖ ^ 2 := by
      refine pow_pos (norm_pos_iff.mpr fun h => hv ?_) 2
      exact congrArg WithLp.ofLp h
    have hs : z.ofLp ⬝ᵥ (matrix g x)⁻¹ *ᵥ z.ofLp = l * ‖z‖ ^ 2 := by
      change v ⬝ᵥ (matrix g x)⁻¹ *ᵥ v = _
      rw [he, dotProduct_smul, smul_eq_mul, EuclideanSpace.real_norm_sq_eq]
      exact congrArg (l * ·) (Finset.sum_congr rfl fun i _ => (sq _).symm)
    have := hi z
    rw [hs] at this
    exact ⟨le_of_mul_le_mul_right this.1 hz, le_of_mul_le_mul_right this.2 hz⟩

/-- The flux as a function of the metric matrix. -/
def fluxMap (G : Mat₃) : Mat₃ := √G.det • G⁻¹

/-- The inverse flux as a function of the metric matrix. -/
def fluxInverseMap (G : Mat₃) : Mat₃ := (√G.det)⁻¹ • G

theorem flux_map (g : BilinearField I X) (x : X) : flux g x = fluxMap (matrix g x) := rfl

theorem flux_inverse_map (hg : IsRiemannian I g) (x : X) :
    (flux g x)⁻¹ = fluxInverseMap (matrix g x) := by
  have hρ : density g x ≠ 0 := (density_positive hg x).ne'
  have hu : IsUnit (matrix g x).det := isUnit_iff_ne_zero.mpr fun h => hρ (by
    rw [density_def, h, Real.sqrt_zero])
  refine Matrix.inv_eq_left_inv ?_
  change ((density g x)⁻¹ • matrix g x) * (density g x • (matrix g x)⁻¹) = 1
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hρ, one_smul,
    Matrix.mul_nonsing_inv _ hu]

theorem flux_mul_inverse (hg : IsRiemannian I g) (x : X) :
    flux g x * (flux g x)⁻¹ = 1 ∧ (flux g x)⁻¹ * flux g x = 1 := by
  have hρ : density g x ≠ 0 := (density_positive hg x).ne'
  have hu : IsUnit (matrix g x).det := isUnit_iff_ne_zero.mpr fun h => hρ (by
    rw [density_def, h, Real.sqrt_zero])
  have h₁ : (flux g x)⁻¹ * flux g x = 1 := by
    rw [flux_inverse_map hg]
    change ((density g x)⁻¹ • matrix g x) * (density g x • (matrix g x)⁻¹) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hρ, one_smul,
      Matrix.mul_nonsing_inv _ hu]
  exact ⟨mul_eq_one_comm.mp h₁, h₁⟩

theorem det_open : IsOpen {G : Mat₃ | 0 < G.det} := isOpen_lt continuous_const
  (Continuous.matrix_det continuous_id)

private theorem entry_smooth (i j : Fin 3) : ContDiff ℝ ∞ (fun G : Mat₃ => G i j) :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff

private theorem det_smooth : ContDiff ℝ ∞ (fun G : Mat₃ => G.det) := by
  simp only [Matrix.det_apply]
  exact ContDiff.sum fun σ _ => (contDiff_prod fun i _ => entry_smooth (σ i) i).const_smul _

theorem fluxMap_smooth : ContDiffOn ℝ ∞ fluxMap {G : Mat₃ | 0 < G.det} := fun G hG => by
  have hd : ContDiffAt ℝ ∞ (fun G : Mat₃ => G.det) G := det_smooth.contDiffAt
  exact ((hd.sqrt (ne_of_gt hG)).smul (inverse_smooth (ne_of_gt hG))).contDiffWithinAt

theorem fluxInverseMap_smooth : ContDiffOn ℝ ∞ fluxInverseMap {G : Mat₃ | 0 < G.det} :=
  fun G hG => by
  have hd : ContDiffAt ℝ ∞ (fun G : Mat₃ => G.det) G := det_smooth.contDiffAt
  exact (((hd.sqrt (ne_of_gt hG)).inv (Real.sqrt_pos.mpr hG).ne').smul
    contDiffAt_id).contDiffWithinAt

end Matrices

namespace Window

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {a b : ℝ} {k : ℕ∞} {r : ℕ} {f : ℝ → X → V}

/-- A path of bounded fields and its spatial derivatives are bounded uniformly in time. -/
theorem BoundedPath.uniform (hab : a ≤ b) (h : BoundedPath a b k r f) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ α : Weighted.JetIndex r, ∀ t ∈ Icc a b, ∀ x, ‖derivs axis α.val (f t) x‖ ≤ C := by
  obtain ⟨F, hF, he⟩ := h
  have hc : ∃ C : ℝ, ∀ t ∈ Icc a b, ‖F t‖ ≤ C := by
    rcases hab.eq_or_lt with rfl | hab
    · exact ⟨‖F a‖, fun t ht => (congrArg (fun t => ‖F t‖) (le_antisymm ht.2 ht.1)).le⟩
    · rw [Connection.Buffer.Path, if_neg hab.ne] at hF
      exact isCompact_Icc.exists_bound_of_continuousOn hF.continuousOn
  obtain ⟨C, hC⟩ := hc
  refine ⟨C, (norm_nonneg _).trans (hC a (left_mem_Icc.mpr hab)), fun α t ht x => ?_⟩
  rw [← he t ht, ← Cb.represents (F t) α]
  exact ((Cb.read α (F t)).norm_coe_le_norm x).trans
    ((PiLp.norm_apply_le (F t).val α).trans (hC t ht))

/-- Composition with a function that is smooth near a compact set containing all values. -/
theorem BoundedPath.comp_compact [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (h : BoundedPath a b k r f) {K U : Set V} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {P : V → W} (hP : ContDiffOn ℝ ∞ P U) (hf : ∀ t ∈ Icc a b, ∀ x, f t x ∈ K) :
    BoundedPath a b k r fun t x => P (f t x) := by
  obtain ⟨Q, hQ, -, he, -⟩ := Einstein.Reduction.smooth_extension hK hU hKU hP
  have hq : ∀ y ∈ K, Q y = P y := fun y hy => by
    have h' : ∀ᶠ z in 𝓝 y, Q z = P z := mem_nhdsSet_iff_forall.mp he y hy
    exact h'.self_of_nhds
  exact (h.comp hQ).congr fun t ht => funext fun x => (hq _ (hf t ht x)).symm

end Window

namespace WindowData

open Sobolev.Multipliers (W)

variable {a b C_S K C_A t : ℝ} (D : WindowData a b C_S K C_A)

theorem array_det_pos (ht : t ∈ Icc a b) (x : X) : 0 < (D.array t x).det :=
  Real.sqrt_pos.mp (density_positive (D.riemannian ht) x)

/-- All metric matrices of a window lie in one compact set of matrices of positive determinant. -/
theorem array_compact : ∃ S : Set Mat₃, IsCompact S ∧ S ⊆ {G | 0 < G.det} ∧
    ∀ t ∈ Icc a b, ∀ x, D.array t x ∈ S := by
  obtain ⟨Λ, hΛ, h⟩ := D.comparable
  obtain ⟨C, -, hC⟩ := (D.bounded_metric 0).uniform D.le
  have hc : Continuous fun G : Mat₃ => G.det := Continuous.matrix_det continuous_id
  have h₀ : 0 < Λ := zero_lt_one.trans_le hΛ
  refine ⟨Metric.closedBall 0 C ∩ {G | (Λ⁻¹) ^ 3 ≤ G.det},
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const hc),
    fun G hG => (pow_pos (inv_pos.mpr h₀) 3).trans_le hG.2, fun t ht x => ⟨?_, ?_⟩⟩
  · have := hC (Connection.Buffer.zero 0) t ht x
    rw [show derivs axis (Connection.Buffer.zero 0).val (D.array t) = D.array t from rfl] at this
    exact mem_closedBall_zero_iff.mpr this
  · exact (positive_matrix_bounds (matrix_symm (D.riemannian ht) x) (inv_pos.mpr h₀)
      ((inv_le_one_of_one_le₀ hΛ).trans hΛ) (comparable_matrix (h t ht) x)).2.1.1

/-- The flux is a smooth path of bounded fields of every order. -/
theorem flux_path (r : ℕ) : BoundedPath a b ⊤ r fun t => flux (D.metric t) := by
  obtain ⟨S, hS, hp, hm⟩ := D.array_compact
  exact (D.bounded_metric r).comp_compact hS det_open hp fluxMap_smooth hm

/-- The inverse flux is a smooth path of bounded fields of every order. -/
theorem flux_inverse_path (r : ℕ) : BoundedPath a b ⊤ r fun t x => (flux (D.metric t) x)⁻¹ := by
  obtain ⟨S, hS, hp, hm⟩ := D.array_compact
  exact ((D.bounded_metric r).comp_compact hS det_open hp fluxInverseMap_smooth hm).congr
    fun t ht => funext fun x => flux_inverse_map (D.riemannian ht) x

/-- The density is a smooth path of bounded fields of every order. -/
theorem density_path (r : ℕ) : BoundedPath a b ⊤ r fun t => density (D.metric t) := by
  obtain ⟨S, hS, hp, hm⟩ := D.array_compact
  refine (D.bounded_metric r).comp_compact (P := fun G : Mat₃ => √G.det) hS det_open hp ?_ hm
  exact fun G hG => (det_smooth.contDiffAt.sqrt (ne_of_gt hG)).contDiffWithinAt

/-- The Christoffel symbols are smooth paths of bounded fields of every order. -/
theorem symbol_path (r : ℕ) (c i j : Fin 3) :
    BoundedPath a b ⊤ r fun t => symbol (D.metric t) c i j := by
  have h := symbols_bounded (fun t ht => D.riemannian ht) D.gradient_path D.bounded_inverse r i j
  refine (h.linear (LinearMap.toContinuousLinearMap (axes.dualBasis c))).congr fun t _ => ?_
  funext x
  rw [symbol, axes_axis, axes_axis]
  rfl

theorem flux_smoothOn (hab : a < b) :
    ContDiffOn ℝ ∞ (fun z : ℝ × X => flux (D.metric z.1) z.2) (Icc a b ×ˢ univ) :=
  fluxMap_smooth.comp (D.array_smooth hab) fun z hz => D.array_det_pos hz.1 z.2

theorem flux_inverse_smoothOn (hab : a < b) :
    ContDiffOn ℝ ∞ (fun z : ℝ × X => (flux (D.metric z.1) z.2)⁻¹) (Icc a b ×ˢ univ) :=
  (fluxInverseMap_smooth.comp (D.array_smooth hab) fun z hz => D.array_det_pos hz.1 z.2).congr
    fun z hz => flux_inverse_map (D.riemannian hz.1) z.2

/-- A smooth path of bounded fields is a smooth path in `W^{m,∞}`. -/
theorem _root_.Curvature.Coulomb.Window.BoundedPath.multiplier {f : ℝ → X → Mat₃} {m : ℕ}
    (hab : a < b) (h : BoundedPath a b ⊤ m f) : ∃ F : ℝ → W m Mat₃, ContDiffOn ℝ ∞ F (Icc a b) ∧
      ∀ t ∈ Icc a b, ⇑(W.value m (F t)) =ᵐ[volume] f t := by
  obtain ⟨F, hF, he⟩ := h
  rw [Connection.Buffer.Path, if_neg hab.ne] at hF
  refine ⟨W.ofCb m ∘ F, (W.ofCb (E := Mat₃) m).contDiff.comp_contDiffOn hF, fun t ht => ?_⟩
  rw [← he t ht]
  exact W.value_ofCb (F t)

/-- Lemma `st:fd043-1:window-coefficients`. Here `Λ` is any comparison constant of item (1). -/
theorem window_coefficients {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (h : ∀ t ∈ Icc a b, Comparable (D.metric t) Λ) :
    (∀ t ∈ Icc a b, ∀ x,
      (flux (D.metric t) x).IsSymm ∧
      (∀ z : X, Λ ^ (-(5:ℝ)/2) * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ flux (D.metric t) x *ᵥ z.ofLp) ∧
      (Λ ^ (-(3:ℝ)/2) ≤ density (D.metric t) x ∧ density (D.metric t) x ≤ Λ ^ (3/2:ℝ)) ∧
      (∀ (l : ℝ) (v : Fin 3 → ℝ), v ≠ 0 → (matrix (D.metric t) x)⁻¹ *ᵥ v = l • v →
        l ∈ Icc Λ⁻¹ Λ) ∧
      flux (D.metric t) x * (flux (D.metric t) x)⁻¹ = 1) ∧
    (∀ α : MultiIndex 3, ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x,
      ‖derivs axis α (flux (D.metric t)) x‖ ≤ C ∧
      ‖derivs axis α (fun y => (flux (D.metric t) y)⁻¹) x‖ ≤ C) ∧
    (a < b →
      (∀ (q : ℕ) (α : MultiIndex 3), ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x,
        ‖mixed a b (fun z => flux (D.metric z.1) z.2) q α (t,x)‖ ≤ C ∧
        ‖mixed a b (fun z => (flux (D.metric z.1) z.2)⁻¹) q α (t,x)‖ ≤ C) ∧
      ∀ m : ℕ, ∃ F G : ℝ → W m Mat₃, ContDiffOn ℝ ∞ F (Icc a b) ∧ ContDiffOn ℝ ∞ G (Icc a b) ∧
        ∀ t ∈ Icc a b, ⇑(W.value m (F t)) =ᵐ[volume] flux (D.metric t) ∧
          ⇑(W.value m (G t)) =ᵐ[volume] fun x => (flux (D.metric t) x)⁻¹) := by
  refine ⟨fun t ht x => ?_, fun α => ?_, fun hab => ⟨fun q α => ?_, fun m => ?_⟩⟩
  · obtain ⟨h₁, h₂, -, h₃, h₄⟩ := coefficient_bounds (D.riemannian ht) hΛ (h t ht) x
    exact ⟨h₁, fun z => (h₃ z).1, h₂, h₄, (flux_mul_inverse (D.riemannian ht) x).1⟩
  · obtain ⟨C, -, hC⟩ := (D.flux_path (Weighted.degree α)).uniform D.le
    obtain ⟨C', -, hC'⟩ := (D.flux_inverse_path (Weighted.degree α)).uniform D.le
    let β : Weighted.JetIndex (Weighted.degree α) := ⟨α, Weighted.mem_indices.mpr le_rfl⟩
    exact ⟨max C C', fun t ht x => ⟨(hC β t ht x).trans (le_max_left _ _),
      (hC' β t ht x).trans (le_max_right _ _)⟩⟩
  · obtain ⟨C, hC⟩ := (Window.bounded_derivatives_iff hab (D.flux_smoothOn hab)).mp D.flux_path q α
    obtain ⟨C', hC'⟩ := (Window.bounded_derivatives_iff hab (D.flux_inverse_smoothOn hab)).mp
      D.flux_inverse_path q α
    exact ⟨max C C', fun t ht x => ⟨(hC t ht x).trans (le_max_left _ _),
      (hC' t ht x).trans (le_max_right _ _)⟩⟩
  · obtain ⟨F, hF, he⟩ := (D.flux_path m).multiplier hab
    obtain ⟨G, hG, he'⟩ := (D.flux_inverse_path m).multiplier hab
    exact ⟨F, G, hF, hG, fun t ht => ⟨he t ht, he' t ht⟩⟩

end WindowData
end Curvature.Coulomb
