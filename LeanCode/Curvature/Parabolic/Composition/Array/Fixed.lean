import Curvature.Parabolic.Composition.Array.Projection
import Curvature.Parabolic.Composition.StaticBounds

/-!
# Substitution estimates for an array at one parameter

Use the scalar substitution in each coordinate, with the full
array seminorm. Both bounds have the same dimension-only constant.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Parabolic.Composition
open Sobolev (Hs)
open Sobolev.Product (H4 four_gt)
local notation "rep" => Hs.realRepresentative
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

def arrayConstant (ι : Type*) [Fintype ι] := dimensionFactor ι * Compact.C

theorem arrayConstant_one (ι : Type*) [Fintype ι] : 1 ≤ arrayConstant ι :=
  one_le_mul_of_one_le_of_one_le (dimensionFactor_one ι) Compact.one_le_C

variable {ι : Type*} [Fintype ι]

structure VectorStatic (G : X × Z → EuclideanSpace ℝ ι) (y₀ y₁ : X) (r : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ G
  exterior : Exterior G y₀ y₁ r
  radius : 0 < r
  outside : r < ‖y₁-y₀‖

namespace VectorStatic

variable {G : X × Z → EuclideanSpace ℝ ι} {y₀ y₁ : X} {r ρ R : ℝ} (h : VectorStatic G y₀ y₁ r)
    {q p : H4 Z}

theorem scalar (h : VectorStatic G y₀ y₁ r) (i : ι) :
    Static (EuclideanSpace.proj i ∘ G) y₀ y₁ r :=
  ⟨(EuclideanSpace.proj i).contDiff.comp h.smooth,
    fun y hy z => congrArg (EuclideanSpace.proj i) (h.exterior y hy z),h.radius,h.outside⟩

def value (h : VectorStatic G y₀ y₁ r) (q : H4 Z) : H4 (EuclideanSpace ℝ ι) :=
  assemble 4 2 ι fun i => (h.scalar i).value q

theorem value_apply (q : H4 Z) (x : X) :
    rep (h.value q) x = G (x,rep q x) - G (y₁,0) := by
  apply PiLp.ext
  intro i
  exact (assemble_value four_gt ι (fun j => (h.scalar j).value q) x i).trans ((h.scalar i).value_apply q x)

include h in
theorem cost_mono (i : ι) (ρ R : ℝ) :
    Static.cost (Γ (EuclideanSpace.proj i ∘ G) 5 ρ).toReal r R ≤
    Static.cost (Γ G 5 ρ).toReal r R := by
  have hc := one_pos.trans_le Compact.one_le_C
  have hr := h.radius
  unfold Static.cost
  gcongr Compact.C * ?_ * (1+r) * (1+R)^4
  exact ENNReal.toReal_mono (gamma_lt_top h.smooth h.exterior h.outside 5 ρ).ne
    (gamma_proj h.smooth i 5 ρ)

include h in
theorem cost_nonneg (ρ R : ℝ) : 0 ≤ Static.cost (Γ G 5 ρ).toReal r R := by
  have hc := one_pos.trans_le Compact.one_le_C
  have hr := h.radius
  unfold Static.cost
  positivity

theorem estimate (hρ : 0 < ρ) (hR : 0 < R)
    (hqρ : ∀ x, ‖rep q x‖ ≤ ρ) (hqR : ‖q‖ ≤ R) :
    ‖h.value q‖ ≤ arrayConstant ι * (Γ G 5 ρ).toReal * (1+r) * (1+R)^4 := by
  refine (assemble_le (fun j => (h.scalar j).value q) (h.cost_nonneg ρ R) (fun i =>
    ((h.scalar i).estimate hρ hR hqρ hqR).trans (h.cost_mono i ρ R))).trans_eq ?_
  simp only [Static.cost,arrayConstant,mul_assoc]

theorem difference (hρ : 0 < ρ) (hR : 0 < R)
    (hqρ : ∀ x, ‖rep q x‖ ≤ ρ) (hqR : ‖q‖ ≤ R)
    (hpρ : ∀ x, ‖rep p x‖ ≤ ρ) (hpR : ‖p‖ ≤ R) :
    ‖h.value q - h.value p‖ ≤ arrayConstant ι * (Γ G 5 ρ).toReal * (1+r) * (1+R)^4 *
      ‖q-p‖ := by
  rw [value,value,← map_sub]
  refine (assemble_le (fun j => (h.scalar j).value q - (h.scalar j).value p) (mul_nonneg (h.cost_nonneg ρ R) (norm_nonneg (q-p))) (fun i =>
    ((h.scalar i).difference hρ hR hqρ hqR hpρ hpR).trans
      (mul_le_mul_of_nonneg_right (h.cost_mono i ρ R) (norm_nonneg _)))).trans_eq ?_
  simp only [Static.cost,arrayConstant,mul_assoc]

end VectorStatic
end Curvature.Parabolic.Composition
