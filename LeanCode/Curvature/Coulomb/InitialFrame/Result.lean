import Curvature.Coulomb.InitialFrame.Cartesian

/-!
# The initial Coulomb frame

Corollary `st:coulomb:initial`. Let `C_E` be the constant of the canonical lemma,
`C_{S,i} = (4/√3) 4^{3/2}` and `η₀ = min {1/2, 1/C_E, γ₀(C_{S,i},1)/C_E}`. For a coordinate datum
with `η ≤ η₀`, `g, g⁻¹ ∈ C_b^m` and `Dg ∈ H^m(dx)` for all `m` put `E = g^{-1/2}`,
`φ = Φ_{C_{S,i},1}(g,E)` and `O = exp φ`. The columns `f₀ = EO` are a smooth orthonormal frame with
positive determinant, `O → I` at infinity, `D f₀ ∈ H^m(dx)` for all `m` and `f₀` is bounded. The
rotational one-form `A` of `f₀` has zero covariant trace and zero weak divergence, and
`‖A‖_{H¹_ext(g)} + ‖A‖_{H¹(dx)} + ‖D f₀‖₂ + ‖D f₀‖₆ ≤ C_f⁰ η` with one absolute constant.
-/

open Filter MeasureTheory Module Set Manifold IsManifold Function
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.InitialFrame

open CoordinateDensity (matrix)
open Harmonic (X)
open Sobolev (axis classicalGradient)
open Canonical (AllBounded AllSobolev columns)

local notation "I" => 𝓘(ℝ, X)

theorem threshold_eq : threshold = min (1/2) (min (1 / canonicalConstant)
    (windowThreshold sobolevConstant 1 / canonicalConstant)) := rfl

/-- The equation `∂_i(q^{ij} A_j) = 0` written out for a real test. -/
theorem SmallDatum.coordinate_test {g : BilinearField I X} {k : Field X ℝ 2}
    (h : SmallDatum g k) (φ : Elliptic.Test ⊤) :
    ∑ i, ∑ j, (∫ y, fderiv ℝ φ y (axis i) • (flux g y i j • rotational h.riemannian.toSmoothMetric
      (initialFrame g) y (tupleAxis fun _ => j)) : Mat₃) = 0 := by
  have h₁ := h.coordinate_equation φ
  rw [testFlux_top] at h₁
  simp only [Pi.zero_apply, smul_zero, integral_zero, neg_eq_zero, components_value] at h₁
  exact h₁

/-- Corollary `st:coulomb:initial`. -/
theorem initial_frame : 0 < threshold ∧ ∃ C_f : ℝ, 1 ≤ C_f ∧
    ∀ (g : BilinearField I X) (k : Field X ℝ 2) (h : SmallDatum g k),
    let hg := h.riemannian.toSmoothMetric
    let E := columns g
    let φ := logarithm g
    let O : X → Mat₃ := fun x => NormedSpace.exp (φ.representative x : Mat₃)
    let f := initialFrame g
    let A := rotational hg f
    -- `E = g^{-1/2}`, `φ = Φ_{C_{S,i},1}(g,E)` and `f₀ = EO`
    ((∀ x, (frameArray fun j => E j x).PosDef ∧
        (frameArray fun j => E j x) ^ 2 = (matrix g x)⁻¹) ∧
      (∃ (C_A : ℝ) (D : WindowData 0 0 sobolevConstant 1 C_A), D.metric 0 = g ∧ D.frame 0 = E ∧
        ∀ ht : (0:ℝ) ∈ Icc (0:ℝ) 0, D.connectionNorm ht ≤ windowThreshold sobolevConstant 1) ∧
      (∀ (a b t C_A : ℝ) (D : WindowData a b sobolevConstant 1 C_A), t ∈ Icc a b →
        D.metric t = g → D.frame t = E → φ = D.leafLogarithm t) ∧
      ∀ x, (frameArray fun j => f j x) = (frameArray fun j => E j x) * O x) ∧
    -- the frame
    (Frame g f ∧ (∀ j, ContDiff ℝ ∞ (f j)) ∧ (∀ x, 0 < (frameArray fun j => f j x).det) ∧
      (∀ x, O x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      Tendsto O (cocompact X) (𝓝 1) ∧
      AllSobolev (classicalGradient fun x => frameArray fun j => f j x) ∧
      AllBounded (fun x => frameArray fun j => f j x) ∧
      ∀ x, ‖frameArray fun j => f j x‖ ≤ C_f) ∧
    -- the connection
    ((∀ x, traceForm h.riemannian (cov hg A) x = 0) ∧
      (∀ w : Tests X Mat₃, divergence h.riemannian A w = 0) ∧
      (∀ χ : Elliptic.Test ⊤, ∑ i, ∑ j, (∫ y, fderiv ℝ χ y (axis i) •
        (flux g y i j • A y (tupleAxis fun _ => j)) : Mat₃) = 0)) ∧
    -- the estimate
    (IsH1 h.riemannian A (cov hg A) ∧
      ENNReal.ofReal (normH1 h.riemannian A (cov hg A)) + normOne (components A) +
          eLpNorm (classicalGradient fun x => frameArray fun j => f j x) 2 volume +
          eLpNorm (classicalGradient fun x => frameArray fun j => f j x) 6 volume ≤
        ENNReal.ofReal C_f * eta g k) ∧
    -- the Euclidean metric
    ((∀ x, matrix g x = 1) → ∀ j x, f j x = axis j) := by
  obtain ⟨C, hC, hb⟩ := exists_bounds
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  refine ⟨threshold_pos, 5 * C, by linarith, fun g k h => ?_⟩
  intro hg E φ O f A
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hb g k h
  refine ⟨⟨h.canonical.1.1, ⟨exhaustionConstant, h.window, rfl, rfl, fun ht => ?_⟩, ?_, ?_⟩,
    ⟨h.frame, h.frame.contDiff, h.determinant_pos, fun x => gaugeRotation_mem φ x,
      h.rotation_infinity, h.array_classes.2, h.array_classes.1, fun x => ?_⟩,
    ⟨h.connection_trace, h.connection_divergence, h.coordinate_test⟩,
    ⟨h.gauge_sizes.1.1, ?_⟩, fun hI => h.frame_cartesian hI⟩
  · exact h.connection_le.trans h.size_window
  · intro a b t C_A D ht hg hE
    exact (SmallDatum.logarithm_leaf D ht hg hE).symm
  · exact frameArray_initial
  · exact (h₁ x).trans (by linarith)
  · have h₅ : normOne (components A) ≤ ENNReal.ofReal C * eta g k + ENNReal.ofReal C * eta g k := by
      rw [normOne, Canonical.order_one]
      exact add_le_add (h₂ 2 ⟨le_rfl, by norm_num⟩).2 h₃
    refine (add_le_add (add_le_add (add_le_add h₄ h₅) (h₂ 2 ⟨le_rfl, by norm_num⟩).1)
      (h₂ 6 ⟨by norm_num, le_rfl⟩).1).trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    ring

end Curvature.Coulomb.InitialFrame
