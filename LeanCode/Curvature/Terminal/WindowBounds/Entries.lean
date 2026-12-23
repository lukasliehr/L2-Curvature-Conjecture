import Curvature.Terminal.Conversion.Step
import Curvature.Terminal.WindowBounds.Family

/-!
# The components in the geometric window size

For `st:fm198-1:coordinate-curvature`. All components of `𝐑`, `𝐃𝐑`, k, `∇k`, `d log n`, `∇d log n`
and `∇(nk)` in the coordinates are polynomial expressions in the coefficients. Their norms in all
spaces `C^r(I;H^m(dx))` are bounded in terms of finitely many coefficient norms, uniformly over all
windows. The sum of the norms which occur in the geometric window size has such a bound.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal ContDiff Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section

namespace Curvature.Terminal.WindowBounds

open Bel (ChartPoint)
open Conversion (Mixed lower lower_mixed)
open Harmonic (X)
open Harmonic.ExteriorChart.Orders (covariant covariant_expansion secondBase second_expansion
  connection connection_expansion)
open LowReference
open LowReference.JetData (matrixEntry)
open Sobolev (axis classicalGradient)

/-- The coefficients satisfy the hypotheses of the polynomial expressions. -/
theorem arrays : windows.Arrays (fun i => i.g) fun i => i.k where
  metric a b := metric_tame.linear (matrixEntry a b)
  inverse a b := inverse_tame.linear (matrixEntry a b)
  gradient p a b := (metric_gradient.linear ((matrixEntry a b).comp
    (PiLp.proj 2 (fun _ : Fin 3 => Coulomb.Mat₃) p))).congr fun i _ hz =>
      partial_linear (metric_tame.mem i).smooth (matrixEntry a b) hz p
  second a b := second_tame.linear (matrixEntry a b)
  data i _ ht := ⟨isOpen_univ,(slice_smooth (metric_tame.mem i).smooth ht).contDiffOn,
    (slice_smooth (second_tame.mem i).smooth ht).contDiffOn,fun x _ => i.positive _ ht x⟩

/-- The tensor `nk`. -/
def lapseSecond (i : ArrayData) (t : ℝ) (x : X) : Coulomb.Mat₃ := i.n t x • i.k t x

theorem lapseSecond_tame : windows.TameH fun i z => lapseSecond i z.1 z.2 :=
  Windows.TameH.apply₂ (ContinuousLinearMap.lsmul ℝ ℝ) lapse_tame second_tame

theorem lapse_arrays : windows.Arrays (fun i => i.g) lapseSecond where
  metric := arrays.metric
  inverse := arrays.inverse
  gradient := arrays.gradient
  second a b := lapseSecond_tame.linear (matrixEntry a b)
  data i t ht := ⟨isOpen_univ,(arrays.data i t ht).metric,
    (slice_smooth (lapseSecond_tame.mem i).smooth ht).contDiffOn,(arrays.data i t ht).positive⟩

/-- The components of the jets of the curvature. -/
def jet (q : ℕ) (w : Fin (4+q) → Slot) (i : ArrayData) (z : ChartPoint) : ℝ :=
  lower q w (i.g z.1) (i.k z.1) z.2

theorem jet_tame (q : ℕ) (w : Fin (4+q) → Slot) : windows.TameH (jet q w) :=
  arrays.expression (lower_mixed q w) le_rfl

/-- The components of the second form. -/
def secondEntry (A : Fin 2 → Fin 3) (i : ArrayData) (z : ChartPoint) : ℝ := i.k z.1 z.2 (A 0) (A 1)

theorem secondEntry_tame (A : Fin 2 → Fin 3) : windows.TameH (secondEntry A) :=
  arrays.second (A 0) (A 1)

/-- The components of the covariant derivative of the second form. -/
def derivativeEntry (A : Fin 3 → Fin 3) (i : ArrayData) (z : ChartPoint) : ℝ :=
  covariant secondBase 1 A (i.g z.1) (i.k z.1) z.2

theorem derivativeEntry_tame (A : Fin 3 → Fin 3) : windows.TameH (derivativeEntry A) :=
  arrays.expression (.base (covariant_expansion second_expansion 1 A)) le_rfl

/-- The components of the covariant derivative of `nk`. -/
def lapseEntry (A : Fin 3 → Fin 3) (i : ArrayData) (z : ChartPoint) : ℝ :=
  covariant secondBase 1 A (i.g z.1) (lapseSecond i z.1) z.2

theorem lapseEntry_tame (A : Fin 3 → Fin 3) : windows.TameH (lapseEntry A) :=
  lapse_arrays.expression (.base (covariant_expansion second_expansion 1 A)) le_rfl

/-- The partial derivatives `n⁻¹∂_jn` of `log n`. -/
def logPartial (j : Fin 3) (i : ArrayData) (z : ChartPoint) : ℝ :=
  (i.n z.1 z.2)⁻¹ * spacePartial j (fun y => i.n y.1 y.2) z

theorem logPartial_tame (j : Fin 3) : windows.TameH (logPartial j) :=
  .mul reciprocal_tame (lapse_gradient.linear (PiLp.proj 2 (fun _ : Fin 3 => ℝ) j))

/-- The components `∂_a(n⁻¹∂_bn) - Γ^m_ab n⁻¹∂_mn` of the Hessian of `log n`. -/
def logHessian (A : Fin 2 → Fin 3) (i : ArrayData) (z : ChartPoint) : ℝ :=
  spacePartial (A 0) (logPartial (A 1) i) z -
    ∑ m, connection m (A 0) (A 1) (i.g z.1) (i.k z.1) z.2 * logPartial m i z

theorem logHessian_tame (A : Fin 2 → Fin 3) : windows.TameH (logHessian A) :=
  ((logPartial_tame (A 1)).space (A 0)).sub (.sum _ fun m _ => .mul
    (arrays.expression (.base (connection_expansion m (A 0) (A 1))) le_rfl).toC (logPartial_tame m))

/-- The partial derivatives of the logarithm are the ones of the definition. -/
theorem partial_log (i : ArrayData) {z : ChartPoint} (hz : z ∈ window i.a i.b) (j : Fin 3) :
    spacePartial j (fun y => Real.log (i.n y.1 y.2)) z = logPartial j i z := by
  have hd : DifferentiableAt ℝ (fun x : X => i.n z.1 x) z.2 :=
    (slice_smooth (lapse_tame.mem i).smooth hz.1).differentiable (by simp) z.2
  have h := (hd.hasFDerivAt.log (i.lapse_pos z.1 hz.1 z.2).ne').fderiv
  exact (DFunLike.congr_fun h (axis j)).trans rfl

/-- The supremum over the window of the norm in `L^p(dx)`. -/
def supNorm (i : ArrayData) (p : ℝ≥0∞) (f : ArrayData → ChartPoint → ℝ) : ℝ≥0∞ :=
  ⨆ t ∈ Icc i.a i.b, eLpNorm (fun x : X => f i (t,x)) p volume

theorem le_supNorm (i : ArrayData) {t : ℝ} (ht : t ∈ Icc i.a i.b) (p : ℝ≥0∞)
    (f : ArrayData → ChartPoint → ℝ) :
    eLpNorm (fun x : X => f i (t,x)) p volume ≤ supNorm i p f :=
  le_iSup₂ (f := fun t (_ : t ∈ Icc i.a i.b) => eLpNorm (fun x : X => f i (t,x)) p volume) t ht

/-- The sum of the norms of the components of the fields in the geometric window size. -/
def sizeBound (i : ArrayData) : ℝ≥0∞ :=
  ∑ w, supNorm i 2 (jet 0 w) + ∑ w, supNorm i 3 (jet 0 w) + ∑ w, supNorm i 6 (jet 0 w) +
    ∑ w, supNorm i 2 (jet 1 w) + ∑ A, supNorm i ⊤ (secondEntry A) +
    ∑ A, supNorm i 2 (secondEntry A) + ∑ A, supNorm i 6 (secondEntry A) +
    ∑ A, supNorm i 2 (derivativeEntry A) + ∑ j, supNorm i ⊤ (logPartial j) +
    ∑ A, supNorm i 3 (logHessian A) + ∑ A, supNorm i 3 (lapseEntry A)

/-- One bound for the components in the window size in terms of finitely many coefficient norms. -/
theorem size_controlled : windows.Controlled sizeBound := by
  haveI h₂ : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  haveI h₃ : Fact ((1:ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  haveI h₆ : Fact ((1:ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩
  haveI h₀ : Fact ((1:ℝ≥0∞) ≤ ⊤) := ⟨le_top⟩
  have key (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 ≤ p) {κ : Type} [Fintype κ]
      {f : κ → ArrayData → ChartPoint → ℝ} (hf : ∀ k, windows.TameH (f k)) :
      windows.Controlled fun i => ∑ k, supNorm i p (f k) :=
    .sum _ fun k _ => (hf k).lebesgue p hp
  exact (((((((((key 2 le_rfl (jet_tame 0)).add (key 3 (by norm_num) (jet_tame 0))).add
    (key 6 (by norm_num) (jet_tame 0))).add (key 2 le_rfl (jet_tame 1))).add
    (key ⊤ le_top secondEntry_tame)).add (key 2 le_rfl secondEntry_tame)).add
    (key 6 (by norm_num) secondEntry_tame)).add (key 2 le_rfl derivativeEntry_tame)).add
    (key ⊤ le_top logPartial_tame)).add (key 3 (by norm_num) logHessian_tame) |>.add
    (key 3 (by norm_num) lapseEntry_tame)

end Curvature.Terminal.WindowBounds
