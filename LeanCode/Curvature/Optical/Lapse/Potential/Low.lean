import Curvature.Optical.Lapse.Potential.Paths
import Curvature.ProductSlab.Sources.MixedRules

/-!
# The low potential on a fixed normal window

Theorem `st:a20-reference-potential:low`. The two tests bound `B`, `TB`, `dB` and the mixed
derivatives on every leaf, the spatial lemma bounds `d²B`, `∇²B`, `dB` in `L⁶` and the spatial wave
operator, and the coefficient lemma bounds `TA`. Each mixed norm costs at most the uniform bound on
the slice sum. The constants depend only on the fixed parameters.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open Coulomb.Window (SobolevPath)
open Fields (mixed_top_of_leaf)
open Framed (len)
open Harmonic (X laplacian)
open LowReference (spaceGradient)

namespace PotentialData

variable {P : PotentialParameters} {S m : ℝ} (D : PotentialData P S m)

/-- The sum of the ten norms of `B, TB, dB` in `L⁶` and of `dB, d²B, ∇²B, dTB, TdB, TA` and
`Δ_g B + ∑ a_j e_j B` in `L²`, for a norm `N p` of finite arrays of fields. -/
def potentialSum (N : ℝ≥0∞ → ∀ {ι : Type} [Fintype ι], (ι → ChartPoint → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  N 6 D.potentials + N 6 (D.dt D.potentials) + N 6 (D.d D.potentials) +
    (N 2 (D.d D.potentials) + N 2 (D.d (D.d D.potentials)) + N 2 (D.hessians D.potentials) +
      N 2 (D.d (D.dt D.potentials)) + N 2 (D.dt (D.d D.potentials))) +
    (N 2 (D.dt D.pairs) + N 2 fun a => D.spatialWave (D.potentials a))

/-- Each of the ten mixed norms is at most the uniform bound on the slice sum. -/
theorem potentialSum_mixed {c : ℝ≥0∞}
    (h : ∀ t ∈ Icc 0 S, D.potentialSum (fun p => D.leafNorm t p) ≤ c) :
    D.potentialSum (fun p => D.mixed ⊤ p) ≤ 10 * c := by
  have h₁ := fun t ht => split_le (h t ht)
  have h₂ := fun t ht => split_le (h₁ t ht).1
  have h₃ := fun t ht => split_le (h₂ t ht).1
  have h₄ := fun t ht => split_le (h₂ t ht).2
  have h₅ := fun t ht => split_le (h₄ t ht).1
  have h₆ := fun t ht => split_le (h₅ t ht).1
  refine (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_)
    (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_)) (add_le_add ?_ ?_)).trans_eq
      (show c + c + c + (c + c + c + c + c) + (c + c) = 10 * c by ring)
  · exact mixed_top_of_leaf fun t ht => (split_le (h₃ t ht).1).1
  · exact mixed_top_of_leaf fun t ht => (split_le (h₃ t ht).1).2
  · exact mixed_top_of_leaf fun t ht => (h₃ t ht).2
  · exact mixed_top_of_leaf fun t ht => (split_le (h₆ t ht).1).1
  · exact mixed_top_of_leaf fun t ht => (split_le (h₆ t ht).1).2
  · exact mixed_top_of_leaf fun t ht => (h₆ t ht).2
  · exact mixed_top_of_leaf fun t ht => (h₅ t ht).2
  · exact mixed_top_of_leaf fun t ht => (h₄ t ht).2
  · exact mixed_top_of_leaf fun t ht => (split_le (h₁ t ht).2).1
  · exact mixed_top_of_leaf fun t ht => (split_le (h₁ t ht).2).2

end PotentialData

/-- The conclusions of the low potential theorem for one datum with the constant `C`. -/
structure LowPotential {P : PotentialParameters} {S m : ℝ} (D : PotentialData P S m) (C : ℝ) :
    Prop where
  /-- The equation `-Δ_g B = curl A` for every ordered pair of indices. -/
  poisson : ∀ (t : ℝ) (ht : t ∈ Icc 0 S) (x : X) (i : Fin 3) (α β : Fin 4),
    -laplacian (D.leaf_riemannian ht) (fun y => D.B i (t,y) α β) x = D.loweredCurl i (t,x) α β
  mixed : D.potentialSum (fun p => D.mixed ⊤ p) ≤ ENNReal.ofReal (C*m)
  leaf : ∀ t ∈ Icc 0 S, D.potentialSum (fun p => D.leafNorm t p) ≤ ENNReal.ofReal (C*m)
  spatial : ∀ t ∈ Icc 0 S, D.leafNorm t 2 (D.d (D.d D.potentials)) +
    D.leafNorm t 2 (D.hessians D.potentials) + D.leafNorm t 6 (D.d D.potentials) ≤
      ENNReal.ofReal C * D.leafNorm t 2 (D.d D.pairs)
  /-- `D_x B ∈ C(I;H¹(dx))` entrywise. -/
  gradient : ∀ (i : Fin 3) (α β : Fin 4),
    SobolevPath 0 S 0 1 fun t x => spaceGradient (fun z => D.B i z α β) (t,x)
  /-- `TB ∈ C(I;E)` entrywise. -/
  time : ∀ (i : Fin 3) (α β : Fin 4), EnergyCurve S (D.dT fun z => D.B i z α β)
  /-- `□B ∈ C(I;E)` entrywise. -/
  wave : ∀ (i : Fin 3) (α β : Fin 4), EnergyCurve S (D.box fun z => D.B i z α β)
  /-- The supremum of `|dA|` is finite. -/
  bounded : ∃ K : ℝ, ∀ z ∈ slab S, len (D.d D.pairs) z ≤ K

/-- **Theorem** `st:a20-reference-potential:low`. The threshold and the constant depend only on the
fixed parameters. The sizes `m = Mε` with `M ≥ 1` and `0 < ε ≤ 1` are all `0 < m ≤ m₀`. -/
theorem low_potential (P : PotentialParameters) : ∃ m₀ C : ℝ, 0 < m₀ ∧ m₀ ≤ 1 ∧ 1 ≤ C ∧
    ∀ {S m : ℝ} (D : PotentialData P S m), m ≤ m₀ → LowPotential D C := by
  obtain ⟨C₀, h₀, hC⟩ := coefficient_bounds P
  obtain ⟨C₁, h₁, hE⟩ := spatial_hessian P
  obtain ⟨C₂, h₂, hT⟩ := temporal_bound P
  have hc₀ : 0 ≤ C₀ := zero_le_one.trans h₀
  have hc₁ : 0 ≤ C₁ := zero_le_one.trans h₁
  have hc₂ : 0 ≤ C₂ := zero_le_one.trans h₂
  have hp : 0 ≤ C₁*C₀ := mul_nonneg hc₁ hc₀
  refine ⟨1, 10*(C₂ + C₁*C₀ + (C₀ + C₁)), one_pos, le_rfl, by linarith, fun {S m} D hm => ?_⟩
  have hm₀ := D.size.le
  have hs (t : ℝ) (ht : t ∈ Icc 0 S) : D.potentialSum (fun p => D.leafNorm t p) ≤
      ENNReal.ofReal ((C₂ + C₁*C₀ + (C₀ + C₁))*m) := by
    obtain ⟨k, -⟩ := split_le (hC D hm t ht 2 ⟨le_rfl, by norm_num⟩)
    obtain ⟨k, -⟩ := split_le k
    obtain ⟨k, -⟩ := split_le k
    obtain ⟨k, k₃⟩ := split_le k
    obtain ⟨-, k₂⟩ := split_le k
    have b₁ : _ ≤ ENNReal.ofReal (C₁*C₀*m) := ((hE D hm).2 t ht).1.trans (by
      rw [mul_assoc, ENNReal.ofReal_mul hc₁]
      exact mul_le_mul_right k₂ _)
    refine (le_of_eq ?_).trans ((add_le_add (add_le_add (hT D hm t ht) b₁)
      (add_le_add k₃ ((hE D hm).2 t ht).2)).trans_eq ?_)
    · rw [PotentialData.potentialSum]
      ring
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact congrArg _ (by ring)
  have hq : 0 ≤ (C₂ + C₁*C₀ + (C₀ + C₁))*m := by positivity
  exact {
    poisson := (hE D hm).1
    mixed := (D.potentialSum_mixed hs).trans_eq (by
      rw [mul_assoc, ENNReal.ofReal_mul (p := 10) (by norm_num), ENNReal.ofReal_ofNat])
    leaf := fun t ht => (hs t ht).trans (ENNReal.ofReal_le_ofReal (by linarith))
    spatial := fun t ht => (le_of_eq (by ring)).trans (((hE D hm).2 t ht).1.trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _))
    gradient := D.gradient_path
    time := D.time_curve
    wave := D.wave_curve
    bounded := D.derivative_bounded }

end Curvature.Optical.Lapse
