import Curvature.Recovery.CapProducts.PotentialSources

/-!
# Source representations on a cap

Lemmas `st:fd177-1:connection-sources` and `st:fd177-1:potential-sources`. The representations on
the slab are restricted to a cap, where the leaf Laplacian is the intrinsic one. The budget is the
absolute number of the text.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Pointwise Topology
noncomputable section

namespace Curvature.Recovery.CapProducts

open Connection (Setting)
open Harmonic (X laplacian)

/-- Composition with a map commutes with products of families. -/
theorem image_comp_mul {Z Z' : Type*} (e : Z' → Z) (S S' : Set (Z → ℝ)) :
    (fun u => u ∘ e) '' (S * S') = ((fun u => u ∘ e) '' S) * ((fun u => u ∘ e) '' S') := by
  ext f
  simp only [mem_image,Set.mem_mul]
  constructor
  · rintro ⟨_,⟨u,hu,v,hv,rfl⟩,rfl⟩
    exact ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,rfl⟩
  · rintro ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨_,⟨u,hu,v,hv,rfl⟩,rfl⟩

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {S Λ : ℝ} (P : FramedProduct C 0 S Λ) {B : Cartan.Potential I M}
  {κ : Type*} {U : M → κ → ℝ} {η L CS CH : ℝ}

/-- The entries of `d^p U` on a cap for an array `U` of the slab. -/
abbrev capEntries (s : P.J) (p : ℕ) (U : M → κ → ℝ) : Set (X → ℝ) :=
  entries 𝓘(ℝ,X) (capFrame P s) p fun x => U (P.leaf s x)

/-- The intrinsic Laplacian of the entries of an array of the slab on a cap. -/
def capLap (s : P.J) (U : M → κ → ℝ) (x : X) (b : κ) : ℝ :=
  laplacian (C.spatial (P.slab.level s)) (fun y => U (P.leaf s y) b) x

variable {P}

theorem capLap_eq (hU : SmoothArray I U) (s : P.J) :
    capLap P s U = fun x => lapField C U (P.leaf s x) :=
  funext fun x => funext fun b => congrFun (laplacian_entry C (P.slab.level s) hU b) x

theorem image_entries (hU : SmoothArray I U) (s : P.J) (p : ℕ) :
    (fun u => u ∘ P.leaf s) '' entries I (slabFrame C) p U = capEntries P s p U :=
  (entries_restrict C (P.slab.level s) hU).symm

variable (B) in
theorem image_connection (s : P.J) (p : ℕ) : (fun u => u ∘ P.leaf s) ''
    entries I (slabFrame C) p (connectionArray C B) = capU P B s p :=
  image_entries (connectionArray_smooth C B) s p

/-- The absolute budget `3·16·150 + 3·16·17 + 16·810·17`. -/
def sourceBudget : ℝ := 3 * 16 * 150 + 3 * 16 * 17 + 16 * 810 * 17

/-- **Lemma** `st:fd177-1:connection-sources`. With an absolute budget `N`, on every cap the
entries of `ΔA` are represented by entries of `d𝐑` and products `A (dA)`, those of `TA` by the
entries of `dA₀` and `𝐑` and products of two entries of `(A,A₀)`, and those of `ΔA₀` by the
products of an entry of `U_0` with an entry of `dA`, `dA₀` or `TA` and the products of three
entries of `U_0`. -/
theorem connection_sources : ∃ N : ℝ, 0 ≤ N ∧
    ∀ {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
      [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ} {C : Setting I g t} {S Λ : ℝ}
      {P : FramedProduct C 0 S Λ} {B : Cartan.Potential I M} {η L CS CH : ℝ},
      CapSetting P B η L CS CH → ∀ s : P.J,
      Represented (capEntries P s 1 (curvatureField C) ∪
        capEntries P s 0 (spaceArray C) * capEntries P s 1 (spaceArray C)) N
          (capLap P s (spaceArray C)) ∧
      Represented (capEntries P s 1 (timeArray C) ∪ capEntries P s 0 (curvatureField C) ∪
        (capEntries P s 0 (spaceArray C) ∪ capEntries P s 0 (timeArray C)) *
          (capEntries P s 0 (spaceArray C) ∪ capEntries P s 0 (timeArray C))) N
          (fun x => spaceRate C (P.leaf s x)) ∧
      Represented (capU P B s 0 * (capEntries P s 1 (spaceArray C) ∪
          capEntries P s 1 (timeArray C) ∪ capEntries P s 0 (spaceRate C)) ∪
        capU P B s 0 * capU P B s 0 * capU P B s 0) N (capLap P s (timeArray C)) := by
  refine ⟨sourceBudget,by norm_num [sourceBudget],
    fun {E H M} _ _ _ _ _ _ {I} _ {g t C S Λ P B η L CS CH} _ s => ⟨?_,?_,?_⟩⟩
  · have h := (lap_space_represented C P.slab.vacuum P.slab.coulomb).restrict (P.leaf s)
    rw [spaceSource,image_union,image_comp_mul,image_entries (curvature_smooth C),
      image_entries (spaceArray_smooth C),image_entries (spaceArray_smooth C)] at h
    rw [capLap_eq (spaceArray_smooth C)]
    exact h.mono Subset.rfl (by norm_num [sourceBudget])
  · have h := (rate_represented C).restrict (P.leaf s)
    rw [rateSource,image_union,image_union,image_comp_mul,lowEntries,image_union,
      image_entries (curvature_smooth C),image_entries (spaceArray_smooth C),
      image_entries (timeArray_smooth C),image_entries (timeArray_smooth C)] at h
    exact h.mono Subset.rfl (by norm_num [sourceBudget])
  · have h := (lap_time_represented C B P.slab.vacuum P.slab.coulomb).restrict (P.leaf s)
    rw [temporalSource,image_union,image_comp_mul,image_comp_mul,image_comp_mul,image_union,
      image_union,image_connection,image_entries (spaceArray_smooth C),
      image_entries (timeArray_smooth C),image_entries (spaceRate_smooth C)] at h
    rw [capLap_eq (timeArray_smooth C)]
    exact h.mono Subset.rfl (by norm_num [sourceBudget])

/-- **Lemma** `st:fd177-1:potential-sources`. On every cap `-ΔB = curl A`, and with an absolute
budget `N` the entries of `-ΔV - curl (TA)` are represented by the products `U_0 (TA)`,
`U_0 (dA,df,dV)` and `U_0 U_0 U_0`. -/
theorem potential_sources : ∃ N : ℝ, 0 ≤ N ∧
    ∀ {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
      [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ} {C : Setting I g t} {S Λ : ℝ}
      {P : FramedProduct C 0 S Λ} {B : Cartan.Potential I M} {η L CS CH : ℝ},
      CapSetting P B η L CS CH → ∀ s : P.J,
      (∀ x a, -capLap P s (upper B.B) x a = curl C (spaceArray C) (P.leaf s x) a) ∧
      Represented (capU P B s 0 * capEntries P s 0 (spaceRate C) ∪
        capU P B s 0 * (capEntries P s 1 (spaceArray C) ∪ capEntries P s 1 (gradArray C B) ∪
          capEntries P s 1 (rateArray C B)) ∪
        capU P B s 0 * capU P B s 0 * capU P B s 0) N
          (fun x a => -capLap P s (rateArray C B) x a - curl C (spaceRate C) (P.leaf s x) a) := by
  refine ⟨18 * 119,by norm_num,
    fun {E H M} _ _ _ _ _ _ {I} _ {g t C S Λ P B η L CS CH} hB s => ⟨fun x a => ?_,?_⟩⟩
  · rw [capLap_eq (potential_smooth B)]
    exact neg_eq_iff_eq_neg.mpr (congrFun (lowered_poisson hB.poisson a.1 a.2) (P.leaf s x))
  · have h := (potential_represented C B P.slab.vacuum hB.poisson).restrict (P.leaf s)
    rw [potentialSource,image_union,image_union,image_comp_mul,image_comp_mul,image_comp_mul,
      image_comp_mul,image_union,image_union,image_connection,image_entries (spaceArray_smooth C),
      image_entries (spaceRate_smooth C),image_entries (gradArray_smooth C B),
      image_entries (rateArray_smooth C B)] at h
    rw [capLap_eq (rateArray_smooth C B)]
    exact h

end Curvature.Recovery.CapProducts
