import Curvature.Recovery.CapProducts.Definition
import Curvature.Recovery.CapWords.Components
import Curvature.Recovery.CapWords.CurvatureWords
import Curvature.Recovery.CapWords.LeafJets

/-!
# Curvature in the cap product families

Lemma `st:fd177-1:curvature`. On a cap every entry of `d^j 𝐑` is a combination of the frame
components of `∇^j Ric` and `∇^{j+1} k` and of products in `𝒬_j`, with a coefficient budget that
depends only on `j`. By orthonormality of the frame the components are bounded in `L²` by the
intrinsic norms, hence by `D_j`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery.CapWords

open CapProducts
open Connection (Setting)
open Conversion (component)
open Harmonic (X)

section Cap

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {S Λ : ℝ} (P : FramedProduct C 0 S Λ)

/-- The frame components of `∇^n Ric(g(s))` on a cap. The derivative slots come first. -/
def capRicci (s : P.J) (n : ℕ) : Set (X → ℝ) :=
  range (component C (P.slab.level s) ((C.spatial (P.slab.level s)).ricciJetTensor n))

/-- The frame components of `∇^n k(s)` on a cap. The derivative slots come first. -/
def capSecond (s : P.J) (n : ℕ) : Set (X → ℝ) :=
  range (component C (P.slab.level s)
    ((C.spatial (P.slab.level s)).covJets (P.slab.leafForm_regular s) n))

/-- The components of `[∇^j Ric]` and `[∇^{j+1} k]`. -/
def leading (s : P.J) (j : ℕ) : Set (X → ℝ) := capRicci P s j ∪ capSecond P s (j + 1)

variable {P}

theorem ricci_jet_smooth (s : P.J) (n : ℕ) (V : Fin (2 + n) → Fin 3) : SmoothScalar 𝓘(ℝ,X)
    (component C (P.slab.level s) ((C.spatial (P.slab.level s)).ricciJetTensor n) V) :=
  component_smooth C (P.slab.level s) ((C.spatial (P.slab.level s)).regular_ricciJetTensor
    (P.slab.level s).atlas Initial.basis n) V

theorem second_jet_smooth (s : P.J) (n : ℕ) (V : Fin (2 + n) → Fin 3) : SmoothScalar 𝓘(ℝ,X)
    (component C (P.slab.level s)
      ((C.spatial (P.slab.level s)).covJets (P.slab.leafForm_regular s) n) V) :=
  component_smooth C (P.slab.level s) ((C.spatial (P.slab.level s)).covJets_regular
    (P.slab.leafForm_regular s) n) V

/-- The leading components are smooth and bounded in `L²` by `D_j`, since the frame is
orthonormal. -/
theorem leading_norm (η : ℝ) (s : P.J) (j : ℕ) : ∀ F ∈ leading P s j,
    ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ F ∧
      eLpNorm F 2 (P.slab.leaves.measure s) ≤ P.slab.geometricSize η j s := by
  have h := (C.spatial (P.slab.level s)).intrinsic_le (P.slab.leafForm_regular s) (le_refl j)
  rintro F (⟨V,rfl⟩ | ⟨V,rfl⟩)
  · exact ⟨Coarea.scalar_contMDiff (ricci_jet_smooth s j V),
      (component_norm_le C (P.slab.level s) _ V).trans (h.1.trans le_add_self)⟩
  · exact ⟨Coarea.scalar_contMDiff (second_jet_smooth s (j + 1) V),
      (component_norm_le C (P.slab.level s) _ V).trans (h.2.trans le_add_self)⟩

/-- On a cap the products of entries of `A` and `𝐑` belong to the classes `𝒬_j`. -/
theorem leafTargets_subset (B : Cartan.Potential I M) (s : P.J) (j : ℕ) :
    leafTargets C (P.slab.level s) Initial.basis j ⊆ leading P s j ∪ capQuadratic P B s j := by
  refine union_subset_union (union_subset_union ?_ le_rfl) ?_
  · exact (congrArg (fun T => range (component C (P.slab.level s) T))
      (Conversion.jets_ricci C (P.slab.level s) j)).le
  · exact long_arrays (fun p => entries_left) fun p => entries_left

end Cap

/-- **Lemma** `st:fd177-1:curvature`. For every `j ≥ 1` there is a budget `N`, fixed before the
data, such that on every cap `d^j 𝐑` has a representation with budget `N` by the frame components
of `∇^j Ric` and `∇^{j+1} k` and products in `𝒬_j`. -/
theorem curvature_representation (j : ℕ) (_hj : 1 ≤ j) : ∃ N : ℝ, 0 ≤ N ∧
    ∀ {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
      [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ} {C : Setting I g t} {S Λ : ℝ}
      {P : FramedProduct C 0 S Λ} {B : Cartan.Potential I M} {η L CS CH : ℝ},
      CapSetting P B η L CS CH → ∀ s : P.J,
      Represented (leading P s j ∪ capQuadratic P B s j) N
        fun x => jet C j (curvatureField C) (P.leaf s x) := by
  obtain ⟨k,hk⟩ := curvature_word j
  refine ⟨Fintype.card ((Fin j → Fin 3) × (Fin 4 × Fin 4) × Fin 4 × Fin 4) * max k 0,
    by positivity,?_⟩
  intro E H M _ _ _ _ _ _ I _ g t C S Λ P B η L CS CH _ s
  refine .of_entries fun b => ?_
  obtain ⟨w,⟨μ,ν⟩,α,α'⟩ := b
  have he : (fun x => jet C j (curvatureField C) (P.leaf s x) (w,(μ,ν),α,α')) =
      Connection.Words.composite 𝓘(ℝ,X) (C.leafE 𝓘(ℝ,X) (P.leaf s)) (List.ofFn w)
        fun x => C.F μ ν (P.leaf s x) α α' :=
    funext fun x => (congrFun (frameJet_restrict C (P.slab.level s) (curvature_smooth C) j x)
      (w,(μ,ν),α,α')).symm
  rw [he]
  exact (hk C (P.slab.level s) Initial.basis P.slab.vacuum w μ ν α α').mono
    (leafTargets_subset B s j) (le_max_left _ _)

end Curvature.Recovery.CapWords
