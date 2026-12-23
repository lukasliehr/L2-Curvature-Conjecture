import Curvature.Restart.NormalBounds
import Curvature.Terminal.Entry.FixedAtlas
import Curvature.Terminal.InitialEnd

/-!
# The uniform cover and the uniform end of a family

For `st:fd208-1:restart-family`. The chart estimates in the initial normal labels hold with one
chart system and one set of constants for all members of a family and all times before the
endpoints. They give the two hypotheses of the assembly of a fixed atlas: the uniform cover of any
set of labels, and the uniform tests on the exterior beyond `4R+2`. The estimates use the arrays in
the Euclidean space of the nine entries, the assembly uses the matrices with the Frobenius norm.
The two are related by a linear isometry, which commutes with all derivatives.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal.RestartFamily

open ClassicalLapse (EndData InitialCharts arrayConstant chartArray)
open Final (UniformCover)
open Harmonic (X metricMatrix)
open Restart.NormalBounds (L U W Λ smaller spatialCost tail)
open Restart.NormalBounds.Dilation (entriesIso)
open Sobolev (classicalGradient)
open Terminal.Entry (UniformEnd matrix_mono)
open Weighted (MemWeighted exterior unweightedNorm weightedNorm)
open Weighted.TensorChange (Comparable)

local notation "S₃" => 𝓘(ℝ,X)

universe u

/-! ### Ordered derivatives under an isometry of the array type -/

section Isometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F)

theorem directional_isometry (l : List X) (f : X → E) :
    Sobolev.directional l (e ∘ f) = e ∘ Sobolev.directional l f := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    funext x
    change fderiv ℝ (Sobolev.directional l (e ∘ f)) x v = _
    rw [ih,e.comp_fderiv]
    rfl

theorem ordered_isometry (j : ℕ) (f : X → E) (x : X) :
    ‖Restart.D j (e ∘ f) x‖ = ‖Restart.D j f x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Restart.D_sq,Restart.D_sq]
  refine Finset.sum_congr rfl fun σ _ => congrArg (· ^ 2) ?_
  change ‖Sobolev.directional (Weighted.directions σ) (e ∘ f) x‖ = _
  rw [directional_isometry]
  exact e.norm_map _

end Isometry

variable {D : MaximalData.{u}} {H : EndData D} (C : InitialCharts H) {b κ : ℝ} {A : ℕ → ℝ}
    {α : Type*} {g k : α → BilinearField S₃ D.M}

theorem comparable_of {B : BilinearField S₃ D.M} {χ : OpenPartialHomeomorph D.M X} {l : ℝ}
    (h : Green.Comparison B χ χ.source l) {x : X} (hx : x ∈ χ.target) :
    Comparable (metricMatrix χ B x) l⁻¹ l := fun v => by
  rw [Harmonic.metric_quadratic]
  exact h.bound x (χ.image_source_eq_target.ge hx) v

theorem deviation_matrix (χ : OpenPartialHomeomorph D.M X) (B : BilinearField S₃ D.M) :
    WaveAtlas.deviation χ B = entriesIso.symm ∘ fun x => metricMatrix χ B x - Restart.I := by
  funext x
  exact PiLp.ext fun ij => rfl

theorem array_matrix (χ : OpenPartialHomeomorph D.M X) (B : BilinearField S₃ D.M) :
    WaveAtlas.array χ B = entriesIso.symm ∘ metricMatrix χ B := by
  funext x
  exact PiLp.ext fun ij => rfl

/-- The smaller charts of the initial system form a uniform cover of any set of labels. -/
theorem uniform_cover (Q : Set D.M) (h : ∀ a i,
      Green.Comparison (g a) (smaller C.A i) (smaller C.A i).source (L C b κ) ∧
      ∀ m, ∀ x ∈ (smaller C.A i).target,
        ‖Restart.D m (chartArray (smaller C.A i) (g a)) x‖ ≤
          spatialCost (L C b κ) (U C b κ A) m ∧
        ‖Restart.D m (chartArray (smaller C.A i) (k a)) x‖ ≤
          3^((m:ℝ)/2) * arrayConstant * U C b κ A (m+2)) :
    UniformCover Q g k (smaller C.A) where
  atlas := Restart.NormalBounds.smaller_atlas C.A
  cover := fun x _ => mem_iUnion.mpr (Restart.NormalBounds.finite_cover C.A x)
  elliptic := ⟨max 1 (L C b κ),le_max_left _ _,fun i a x hx =>
    matrix_mono (zero_lt_one.trans_le (h a i).1.one) (le_max_right _ _)
      (comparable_of (h a i).1 hx)⟩
  bounds := fun j => ⟨max 0 (max (spatialCost (L C b κ) (U C b κ A) j)
      (3^((j:ℝ)/2) * arrayConstant * U C b κ A (j+2))),le_max_left _ _,fun i a x hx => by
    have he (B : BilinearField S₃ D.M) : metricMatrix (smaller C.A i) B =
        entriesIso ∘ chartArray (smaller C.A i) B := rfl
    rw [he,he,ordered_isometry,ordered_isometry]
    obtain ⟨h₁,h₂⟩ := (h a i).2 j x hx
    exact ⟨h₁.trans ((le_max_left _ _).trans (le_max_right _ _)),
      h₂.trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

/-- The end chart of the datum beyond radius `4R+2` satisfies the uniform tests. -/
theorem uniform_end
    (h₁ : ∀ a, Green.Comparison (g a) H.Φ H.Φ.source (Λ H b κ))
    (h₂ : ∀ a q, unweightedNorm (exterior (tail H)) q (classicalGradient (chartArray H.Φ (g a))) +
      unweightedNorm (exterior (tail H)) q (chartArray H.Φ (k a)) ≤ ENNReal.ofReal (U C b κ A q))
    (h₃ : ∀ a, MemWeighted (exterior (tail H)) 2 (-1/2)
        (fun x => metricMatrix H.Φ (g a) x - Restart.I) ∧
      MemWeighted (exterior (tail H)) 1 (-3/2) (metricMatrix H.Φ (k a)) ∧
      weightedNorm (exterior (tail H)) 2 (-1/2) (fun x => metricMatrix H.Φ (g a) x - Restart.I) +
        weightedNorm (exterior (tail H)) 1 (-3/2) (metricMatrix H.Φ (k a)) ≤
          ENNReal.ofReal (W C b κ A)) :
    UniformEnd H.Φ (tail H) g k where
  elliptic := ⟨max 1 (Λ H b κ),le_max_left _ _,fun a x hx =>
    matrix_mono (zero_lt_one.trans_le (h₁ a).one) (le_max_right _ _) (comparable_of (h₁ a)
      (H.target.ge ((Restart.NormalBounds.tail_large H).trans hx)))⟩
  weighted := ⟨max 0 (W C b κ A),le_max_left _ _,fun a => by
    obtain ⟨hg,hk,h⟩ := h₃ a
    rw [deviation_matrix,array_matrix]
    exact (add_le_add (InitialEnd.weighted_restrict entriesIso.symm hg.1 le_rfl)
      (InitialEnd.weighted_restrict entriesIso.symm hk.1 le_rfl)).trans
        (h.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))⟩
  orders := fun q => ⟨max 0 (U C b κ A q),le_max_left _ _,fun a =>
    (h₂ a q).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))⟩

end Curvature.Terminal.RestartFamily
