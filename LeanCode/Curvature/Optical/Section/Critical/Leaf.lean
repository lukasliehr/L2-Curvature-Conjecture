import Curvature.Optical.Section.Critical.Extension
import Curvature.Optical.ShortNull.Comparison

/-!
# The critical scalar trace in a leaf chart

Lemma `st:fd145-1:critical-leaf`. In a leaf chart of constant `D` the values and the gradient of
a scalar function are compared with the Euclidean ones at the costs `D^{3/4}` and `D^{3/2}`. The
critical trace on the coordinate planes and the area bound `D^{1/2}` of the restricted chart give
the total power `D²`. The constant of the critical Euclidean inequality is any constant that
serves the compactly supported real `C¹` functions.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Section.Critical
open Heat.Plane (X)
open CoordinateDensity (differentialLength)
open ShortNull (LeafChart)
open Sobolev (classicalGradient)

variable {H N : Type*} [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} [IsManifold J ∞ N]
    {g : BilinearField J N} {w : N → ℝ} {D S : ℝ} (Φ : LeafChart J g w D)
    [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin 3)))

/-- The extended form. Only the second norm of `h` has to be finite. -/
theorem critical_leaf_le (hS : GradientConstant S) {h : N → ℝ} (hh : ContMDiff J 𝓘(ℝ,ℝ) 1 h)
    (h₂ : eLpNorm h 2 (Φ.riemannian.volumeMeasure b) < ⊤) (v : ℝ) :
    eLpNorm h 2 (Φ.chart v).area ≤ ENNReal.ofReal (√(2*S) * D^2) *
      eLpNorm (differentialLength g h) (3/2) (Φ.riemannian.volumeMeasure b) := by
  have hD : 0 < D := zero_lt_one.trans_le Φ.one_le
  have hS₀ := hS.pos
  rcases eq_top_or_lt_top (eLpNorm (differentialLength g h) (3/2)
    (Φ.riemannian.volumeMeasure b)) with ht | hd
  · rw [ht,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  have hG : ContDiff ℝ 1 (h ∘ Φ.cartesian) :=
    (hh.comp (Φ.cartesian.contMDiff.of_le (by simp))).contDiff
  have h₀ : eLpNorm (h ∘ Φ.cartesian) 2 volume < ⊤ :=
    (CoordinateDensity.eLpNorm_comp_le Φ.riemannian Φ.cartesian b Φ.one_le Φ.comparable h
      2).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h₂)
  have h₁ : eLpNorm (classicalGradient (h ∘ Φ.cartesian)) (3/2) volume ≤
      ENNReal.ofReal (D ^ (3/2:ℝ)) *
        eLpNorm (differentialLength g h) (3/2) (Φ.riemannian.volumeMeasure b) := by
    refine (CoordinateDensity.gradient_eLpNorm_le Φ.riemannian Φ.cartesian b Φ.one_le
      Φ.comparable (hh.mdifferentiable one_ne_zero) (3/2)).trans_eq ?_
    norm_num
  have hp := plane_trace hS hG h₀ (h₁.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hd)) v
  have he : (fun y : X => (h ∘ Φ.cartesian) (prependTime 2 (v,y))) = h ∘ (Φ.chart v).map :=
    funext fun y => congrArg h (Φ.cartesian_apply (v,y))
  rw [he] at hp
  refine (((Φ.chart v).eLpNorm_comparison h 2).1.trans (mul_le_mul_right
    (hp.trans (mul_le_mul_right h₁ _)) _)).trans_eq ?_
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),ENNReal.toReal_ofNat]
  congr 2
  have h : D ^ (2:ℝ)⁻¹ * D ^ (3/2:ℝ) = D^2 := by
    rw [← Real.rpow_add hD]
    norm_num
  rw [← h]
  ring

/-- Lemma `st:fd145-1:critical-leaf`. -/
theorem critical_leaf (hS : GradientConstant S) {h : N → ℝ} (hh : ContMDiff J 𝓘(ℝ,ℝ) 1 h)
    (h₂ : MemLp h 2 (Φ.riemannian.volumeMeasure b))
    (hd : MemLp (differentialLength g h) (3/2) (Φ.riemannian.volumeMeasure b)) (v : ℝ) :
    MemLp h 2 (Φ.chart v).area ∧ eLpNorm h 2 (Φ.chart v).area ≤ ENNReal.ofReal (√(2*S) * D^2) *
      eLpNorm (differentialLength g h) (3/2) (Φ.riemannian.volumeMeasure b) := by
  have hb := critical_leaf_le Φ b hS hh h₂.2 v
  exact ⟨⟨hh.continuous.measurable.aestronglyMeasurable,
    hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hd.2)⟩,hb⟩

end Curvature.Optical.Section.Critical
