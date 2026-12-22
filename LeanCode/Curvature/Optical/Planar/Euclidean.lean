import Curvature.Optical.Planar.Euclidean.Derivative
import Curvature.Optical.Planar.Euclidean.Witnesses

/-!
# Euclidean integrated products

Lemma `st:planar:euclidean`. One constant works for both bilinear
maps and all positive time intervals. In particular it works for
real and complex Euclidean lists with their standard bases. Fixed
output vectors are measured by their lengths, bounded above by the
sum of the absolute coordinate entries.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Planar.Euclidean

open Sharp (X Cutoff Energy RealEnergy primitive slab)
open Sobolev (Gradient)

variable {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]
    {V W Z E H : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    [NormedAddCommGroup Z] [NormedAddCommGroup E] [NormedAddCommGroup H] (C : Cutoff)

section General
variable {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 V] [InnerProductSpace 𝕜 W]
    [InnerProductSpace 𝕜 Z] [InnerProductSpace 𝕜 E] [InnerProductSpace 𝕜 H]
    (b : OrthonormalBasis ι 𝕜 V) (d : OrthonormalBasis κ 𝕜 W) (e : OrthonormalBasis η 𝕜 Z)
    (β : V →L[𝕜] W →L[𝕜] E) (γ : V →L[𝕜] Z →L[𝕜] H)

def cost := singleCost * (1 + mass b d β + mass b e γ)

theorem cost_pos : 0 < cost b d e β γ := by
  have hb := mass_nonneg b d β
  have hc := mass_nonneg b e γ
  have hs := singleCost_pos
  unfold cost
  positivity

theorem derivative_le : mass b d β * Sharp.IntegratedDerivative.cost ≤ cost b d e β γ := by
  rw [mul_comm,cost]
  exact mul_le_mul (le_max_left _ _) (by linarith [mass_nonneg b e γ])
    (mass_nonneg b d β) singleCost_pos.le

theorem multiplier_le : mass b e γ * multiplierCost ≤ cost b d e β γ := by
  rw [mul_comm,cost]
  exact mul_le_mul (le_max_right _ _) (by linarith [mass_nonneg b d β])
    (mass_nonneg b e γ) singleCost_pos.le

end General

theorem real_estimates
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (b : OrthonormalBasis ι ℝ V) (d : OrthonormalBasis κ ℝ W) (e : OrthonormalBasis η ℝ Z)
    (β : V →L[ℝ] W →L[ℝ] E) (γ : V →L[ℝ] Z →L[ℝ] H) :
    ∃ B : ℝ, 0 < B ∧
    (∀ {T : ℝ} (u : RealEnergy T V) (w : RealEnergy T W),
      let F := fun z => β (u.dt z) (w.v z)
      Output T F ∧ Bands.realFourier C ⊤ T (primitive T F) ≤
        ENNReal.ofReal B * Sharp.Euclidean.energy T u.v * Sharp.Euclidean.energy T w.v) ∧
    ∀ {T : ℝ}, 0 < T → ∀ {v : ℝ × X → V} {g : ℝ × X → Gradient 2 V} {h : ℝ × X → Z},
      RealComponents b T v g → MemLp h 2 (slab T) → Bands.realFourier C 2 T h < ⊤ →
      let F := fun z => γ (v z) (h z)
      Output T F ∧ Bands.realFourier C ⊤ T (primitive T F) ≤
        ENNReal.ofReal B * (eLpNorm g 2 (slab T) + Sharp.Q T v) * Bands.realFourier C 2 T h := by
  refine ⟨cost b d e β γ,cost_pos b d e β γ,?_,?_⟩
  · intro T u w
    obtain ⟨ho,hb⟩ := real_derivative C b d β u w
    exact ⟨ho,hb.trans (mul_le_mul_left (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (derivative_le b d e β γ)) _) _)⟩
  · intro T hT v g h hv hh hf
    obtain ⟨ho,hb⟩ := real_multiplier C b e γ hT hv hh hf
    exact ⟨ho,hb.trans (mul_le_mul_left (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (multiplier_le b d e β γ)) _) _)⟩

attribute [local instance] Energy.complete

theorem complex_estimates
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    [InnerProductSpace ℂ Z] [FiniteDimensional ℂ Z] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (b : OrthonormalBasis ι ℂ V) (d : OrthonormalBasis κ ℂ W) (e : OrthonormalBasis η ℂ Z)
    (β : V →L[ℂ] W →L[ℂ] E) (γ : V →L[ℂ] Z →L[ℂ] H) :
    ∃ B : ℝ, 0 < B ∧
    (∀ {T : ℝ} (u : Energy T V) (w : Energy T W),
      let F := fun z => β (u.dt z) (w.v z)
      Output T F ∧ Bands.fourier C ⊤ T (primitive T F) ≤
        ENNReal.ofReal B * Bands.complexEnergy T u.v * Bands.complexEnergy T w.v) ∧
    ∀ {T : ℝ}, 0 < T → ∀ {v : ℝ × X → V} {g : ℝ × X → Gradient 2 V} {h : ℝ × X → Z},
      Components b T v g → MemLp h 2 (slab T) → Bands.fourier C 2 T h < ⊤ →
      let F := fun z => γ (v z) (h z)
      Output T F ∧ Bands.fourier C ⊤ T (primitive T F) ≤
        ENNReal.ofReal B * (eLpNorm g 2 (slab T) + Sharp.Q T v) * Bands.fourier C 2 T h := by
  refine ⟨cost b d e β γ,cost_pos b d e β γ,?_,?_⟩
  · intro T u w
    obtain ⟨ho,hb⟩ := complex_derivative C b d β u w
    exact ⟨ho,hb.trans (mul_le_mul_left (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (derivative_le b d e β γ)) _) _)⟩
  · intro T hT v g h hv hh hf
    obtain ⟨ho,hb⟩ := complex_multiplier C b e γ hT hv hh hf
    exact ⟨ho,hb.trans (mul_le_mul_left (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (multiplier_le b d e β γ)) _) _)⟩

end Curvature.Optical.Planar.Euclidean
