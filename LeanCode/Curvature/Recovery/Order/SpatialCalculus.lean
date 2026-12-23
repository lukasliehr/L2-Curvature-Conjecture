import Curvature.Recovery.Order.JetProducts
import Curvature.Recovery.Order.Model

/-!
# Uniform bounds for jets on the leaves

The rules for the norms of ordered derivatives on the leaves of all data with given parameters, in
the form `f ≲ g` of `st:fd175-1:spatial-norms`. The scalar Sobolev inequality bounds a jet in `L⁶`
by the next jet in `L²`, and interpolation gives the norm in `L³`. Fixed linear images and joined
arrays obey the bounds of their components.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃ u₄

namespace Curvature.Recovery.SpatialLeaf

open Connection (Level Setting)
open DivCurl (arrayNorm arrayNorm_nonneg)
open Harmonic (X volumeMeasure)
open Leafwise (Regular size)
open Optical.FixedFace (Dominated)

variable {Λ : SpatialConstants} {m : ℕ} {κ κ' : Type*} [Fintype κ] [Fintype κ']

/-! ### Norms on one leaf -/

section Leaf

variable (x : SpatialLeaf Λ m) (p : ℝ≥0∞) (j : ℕ) {U : x.M → κ → ℝ} {V : x.M → κ' → ℝ}

/-- The norm of the jet of order `j` of an array on the leaf. -/
def jets (U : x.M → κ → ℝ) : ℝ≥0∞ := x.norm p (jet x.C j U)

variable {j}

theorem norm_le {c : ℝ} (h : ∀ q, arrayNorm (U q) ≤ c * arrayNorm (V q)) :
    x.norm p U ≤ ENNReal.ofReal c * x.norm p V :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall fun y => by
    rw [Real.norm_of_nonneg (arrayNorm_nonneg _),Real.norm_of_nonneg (arrayNorm_nonneg _)]
    exact h _) p

theorem norm_mono (h : ∀ q, arrayNorm (U q) ≤ arrayNorm (V q)) : x.norm p U ≤ x.norm p V :=
  (x.norm_le p (U := U) (V := V) (c := 1) fun q => (h q).trans_eq (one_mul _).symm).trans_eq
    (by rw [ENNReal.ofReal_one,one_mul])

theorem norm_congr (h : ∀ q, arrayNorm (U q) = arrayNorm (V q)) : x.norm p U = x.norm p V :=
  le_antisymm (x.norm_mono p fun q => (h q).le) (x.norm_mono p fun q => (h q).ge)

variable (j) (U)

theorem jets_zero : x.jets p 0 U = x.norm p U := x.norm_congr p (jet_zero x.C)
theorem jets_one : x.jets p 1 U = x.norm p (grad x.C U) := x.norm_congr p (jet_one x.C)

theorem jets_jet (i : ℕ) : x.jets p i (jet x.C j U) = x.jets p (i + j) U :=
  (x.norm_congr p fun q => jet_add x.C i j q).symm

theorem jets_grad : x.jets p j (grad x.C U) = x.jets p (j + 1) U :=
  x.norm_congr p (jet_grad (C := x.C) U j)

theorem grad_jets : x.norm p (grad x.C (jet x.C j U)) = x.jets p (j + 1) U := by
  rw [add_comm]
  exact x.norm_congr p (grad_jet x.C j)

end Leaf

/-! ### Uniform bounds -/

section Uniform

variable {p : ℝ≥0∞} {j : ℕ} {G : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m → ℝ≥0∞}
  {U : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ → ℝ}
  {V : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ' → ℝ}
  (hU : ∀ x, SmoothArray x.I (U x)) (hV : ∀ x, SmoothArray x.I (V x))

/-- The length of an array at the points of all leaves. -/
def length (U : ∀ x : SpatialLeaf Λ m, x.M → κ → ℝ) (z : Σ x : SpatialLeaf Λ m, x.leaf) : ℝ≥0∞ :=
  ‖arrayNorm (U z.1 (z.1.map z.2))‖ₑ

include hU in
theorem length_regular : Regular (length U) := fun x =>
  (level_measurable x.level.smooth.continuous (hU x)).enorm

theorem size_length (p : ℝ≥0∞) (U : ∀ x : SpatialLeaf Λ m, x.M → κ → ℝ) (x : SpatialLeaf Λ m) :
    size (fun x : SpatialLeaf Λ m => x.measure) p (length U) x = x.norm p (U x) :=
  eLpNorm_enorm fun y => arrayNorm (U x (x.map y))

include hU in
/-- The Sobolev inequality for the jets, from `L²` to `L⁶`. -/
theorem six_le (h₀ : ∀ x : SpatialLeaf Λ m, x.jets 2 j (U x) < ⊤)
    (h₁ : ∀ x : SpatialLeaf Λ m, x.jets 2 (j + 1) (U x) < ⊤) :
    (fun x : SpatialLeaf Λ m => x.jets 6 j (U x)) ≲ fun x => x.jets 2 (j + 1) (U x) := by
  refine .le_of (fun x => ?_) ((Dominated.scale Λ.scalar (.refl _)).natCast_mul
    (Fintype.card ((Fin j → Fin 3) × κ)))
  have h := level_sobolev x.C x.level ((hU x).jet j) x.inputs.sobolev (.inl ⟨rfl,rfl⟩)
    ⟨2,by norm_num,by norm_num,h₀ x⟩ ((x.grad_jets 2 j (U x)).trans_lt (h₁ x))
  exact h.trans_eq (congrArg (fun n => (Fintype.card ((Fin j → Fin 3) × κ) : ℝ≥0∞) *
    (ENNReal.ofReal Λ.scalar * n)) (x.grad_jets 2 j (U x)))

include hU in
theorem three_le (x : SpatialLeaf Λ m) : x.jets 3 j (U x) ≤
    x.jets 2 j (U x) ^ (1/2:ℝ) * x.jets 6 j (U x) ^ (1/2:ℝ) := by
  have h := Leafwise.size_three_le (μ := fun x : SpatialLeaf Λ m => x.measure)
    (length_regular (U := fun x => jet x.C j (U x)) fun x => (hU x).jet j) x
  rwa [size_length,size_length,size_length] at h

include hU in
theorem three_row (h₂ : (fun x : SpatialLeaf Λ m => x.jets 2 j (U x)) ≲ G)
    (h₆ : (fun x : SpatialLeaf Λ m => x.jets 6 j (U x)) ≲ G) :
    (fun x : SpatialLeaf Λ m => x.jets 3 j (U x)) ≲ G :=
  .le_of (three_le hU) (((h₂.rpow (by norm_num)).mul (h₆.rpow (by norm_num))).le_right
    fun i => by rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num)

include hU in
/-- Fixed linear images. -/
theorem linear_row (Φ : (κ → ℝ) →ₗ[ℝ] κ' → ℝ) (p : ℝ≥0∞) (j : ℕ) :
    (fun x : SpatialLeaf Λ m => x.jets p j fun q => Φ (U x q)) ≲ fun x => x.jets p j (U x) :=
  .of_real (linearBound Φ) fun x => x.norm_le p fun q => words_linear_le x.C _ Φ (hU x) q

include hU hV in
theorem joined_row (hp : 1 ≤ p) (h₁ : (fun x : SpatialLeaf Λ m => x.jets p j (U x)) ≲ G)
    (h₂ : (fun x : SpatialLeaf Λ m => x.jets p j (V x)) ≲ G) :
    (fun x : SpatialLeaf Λ m => x.jets p j (joined (U x) (V x))) ≲ G := by
  refine .le_of (fun x => ?_) (h₁.add h₂)
  have hc := x.level.smooth.continuous
  refine (eLpNorm_mono_real fun y => ?_).trans (eLpNorm_add_le
    (level_measurable hc ((hU x).jet j)).aestronglyMeasurable
    (level_measurable hc ((hV x).jet j)).aestronglyMeasurable hp)
  rw [Real.norm_of_nonneg (arrayNorm_nonneg _)]
  exact (words_joined x.C _ (U x) (V x) (x.map y)).1

theorem joined_left (p : ℝ≥0∞) (j : ℕ) (x : SpatialLeaf Λ m) (U : x.M → κ → ℝ) (V : x.M → κ' → ℝ) :
    x.jets p j U ≤ x.jets p j (joined U V) :=
  x.norm_mono p fun q => (words_joined x.C _ U V q).2.1

theorem joined_right (p : ℝ≥0∞) (j : ℕ) (x : SpatialLeaf Λ m) (U : x.M → κ → ℝ) (V : x.M → κ' → ℝ) :
    x.jets p j V ≤ x.jets p j (joined U V) :=
  x.norm_mono p fun q => (words_joined x.C _ U V q).2.2

end Uniform

end Curvature.Recovery.SpatialLeaf
