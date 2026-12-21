import Curvature.Initial.ForcedStrip.Norms.Rotation

/-!
# Rotating actual Sobolev representatives

For (S4) of `st:initial-angular:setting`, the constant matrix of
the basis change passes through the compact test action.
Consequently the two component sums are comparable even when
one or more inputs have infinite size.
-/

open Filter MeasureTheory Matrix Set
open scoped ENNReal ContDiff Topology Distributions SchwartzMap
noncomputable section

namespace Curvature.Initial.ForcedStrip.Norms
open Angular (Sphere)
open Parabolic.Graph (Plane Ambient Field)
open RicciCoordinates (Mat)
open Sobolev (Hs)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply L1Loc Test evaluate)
variable {ρ : ℝ} {r t : ℕ}

theorem Represents.sum {ι : Type*} [Fintype ι] {u : ι → Horizontal ρ} {f : ι → Plane → ℂ}
    (hu : ∀ i, Represents (f i) (u i)) (c : ι → ℂ) :
    Represents (fun y => ∑ i, c i * f i y) (∑ i, c i • u i) := by
  have hi (i) : LocallyIntegrable (f i) volume := (hu i).choose
  have hf : LocallyIntegrable (fun y => ∑ i, c i * f i y) volume :=
    locallyIntegrable_finsetSum (f := fun i y => c i * f i y) _ fun i _ =>
      (hi i).smul (c i)
  refine ⟨hf,Subtype.ext (funext fun φ => ?_)⟩
  rw [L1Loc.injection_ofFunction]
  change evaluate ρ φ (∑ i, c i • u i) = _
  rw [map_sum]
  have hi' (i) (hi₀ : i ∈ Finset.univ) : Integrable (fun y => φ y * (c i * f i y)) volume :=
    ((hi i).smul (c i)).integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
  simp_rw [smul_eq_mul,Finset.mul_sum]
  rw [integral_finsetSum _ hi']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,Sobolev.VectorDistribution.evaluate_apply,(hu i).action,
    ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ => mul_left_comm ..)

theorem change_size {Q : Mat 3} (hQ : Qᵀ*Q = 1) (F : Phase) (w : Sphere) (s ρ : ℝ)
    (A : Ambient → AmbientTensor r t) :
    componentsH F w s ρ (components (fun x => change Q Q (A x))) ≤
      ENNReal.ofReal (count r t) * componentsH F w s ρ (components A) := by
  by_cases hn : componentsH F w s ρ (components A) = ⊤
  · have hp : 0 < count r t := by unfold count; positivity
    rw [hn,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp).ne']
    exact le_top
  have hf := ENNReal.sum_lt_top.mp (show
      (∑ i, leafH F w s ρ (components A i)) < ⊤ from lt_top_iff_ne_top.mpr hn)
  choose u hu using fun i => finite_iff.mp ((hf i (Finset.mem_univ _)).ne)
  have he (i) : leafH F w s ρ (components (fun x => change Q Q (A x)) i) =
      ‖rotate Q u i‖ₑ := by
    apply Represents.size_eq
    have hh := Represents.sum hu (fun j => (matrix r t Q Q i j : ℂ))
    simpa only [components,Phase.pullScalar,change_apply,Complex.ofReal_sum,
      Complex.ofReal_mul,rotate] using hh
  have he' (i) : leafH F w s ρ (components A i) = ‖u i‖ₑ := (hu i).size_eq
  simp only [componentsH,he,he',← ofReal_norm,
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _),
    ← ENNReal.ofReal_mul (show 0 ≤ count r t by unfold count; positivity)]
  exact ENNReal.ofReal_le_ofReal (rotate_bound hQ u)

theorem change_both {Q : Mat 3} (hQ : Qᵀ*Q = 1) (F : Phase) (w : Sphere) (s ρ : ℝ)
    (A : Ambient → AmbientTensor r t) :
    let B := fun x => change Q Q (A x)
    componentsH F w s ρ (components B) ≤
      ENNReal.ofReal (count r t) * componentsH F w s ρ (components A) ∧
    componentsH F w s ρ (components A) ≤
      ENNReal.ofReal (count r t) * componentsH F w s ρ (components B) := by
  intro B
  have hi : (Qᵀ)ᵀ * Qᵀ = 1 := by rw [transpose_transpose]; exact mul_eq_one_comm.mp hQ
  refine ⟨change_size hQ F w s ρ A,?_⟩
  simpa only [B,change_change,hQ,change_one] using change_size hi F w s ρ B

end Curvature.Initial.ForcedStrip.Norms
