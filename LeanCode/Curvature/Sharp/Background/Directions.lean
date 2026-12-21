import Curvature.Sharp.Background.Parameter

/-!
# Evaluation in arbitrary directions

In Remark 23.3 (B16), expand each of the slots in the coordinate
basis. There are finitely many ordered words, each controlled by
the corresponding multi-index on the same open set.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Sharp

open Sobolev (Domain MultiIndex axis directional coordinateDirections)
open Mixed (derivs unitIndex)
variable {Y B : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {d k m : ℕ} {U : Set (Domain d)} {f : Domain d → Y → B}

omit [FiniteDimensional ℝ B] in
private theorem expansion (T : Domain d [×k]→L[ℝ] B) (v : Fin k → Domain d) :
    T v = ∑ σ : Fin k → Fin d, (∏ i, v i (σ i)) • T (axis ∘ σ) := by
  calc
    _ = T.toMultilinearMap (fun i => ∑ j, v i j • axis j) := by
      simp_rw [Sobolev.sum_coord_axis]
      rfl
    _ = _ := by
      rw [T.toMultilinearMap.map_sum (fun (i : Fin k) (j : Fin d) => v i j • axis j)]
      exact Finset.sum_congr rfl fun σ _ =>
        T.toMultilinearMap.map_smul_univ (fun i => v i (σ i)) (axis ∘ σ)

private def multi (σ : Fin k → Fin d) := Sobolev.multiplicity (List.ofFn σ)

private theorem multi_degree (σ : Fin k → Fin d) :
    (∑ i, multi σ i) = k := by
  have he := (Sobolev.coordinateDirections_perm (List.ofFn σ)).length_eq
  simpa only [multi,List.length_map,List.length_ofFn,Sobolev.coordinateDirections_length] using he.symm

omit [FiniteDimensional ℝ B] in
private theorem partial_apply (ho : IsOpen U) {u : Domain d → B} (hu : ContDiffOn ℝ m u U)
    (hk : k ≤ m) (σ : Fin k → Fin d) {x : Domain d} (hx : x ∈ U) :
    iteratedFDeriv ℝ k u x (axis ∘ σ) = derivs axis (multi σ) u x := by
  refine (Sobolev.directional_eq_iteratedFDeriv ho hu hk (axis ∘ σ) hx).symm.trans ?_
  rw [← List.map_ofFn,Mixed.derivs_axis]
  exact Sobolev.directional_perm ho hu (by simpa using hk) (Sobolev.coordinateDirections_perm _) hx

theorem parameter_directions (ν : Measure Y) [IsFiniteMeasure ν] (ho : IsOpen U)
    (hf : ∀ y, ContDiffOn ℝ m (fun x => f x y) U)
    (hj : ∀ α : MultiIndex d, (∑ i, α i) ≤ m →
      ContinuousOn (Function.uncurry (jet f α)) (U ×ˢ univ))
    (hk : k ≤ m) (v : Fin k → Domain d) {x : Domain d} (hx : x ∈ U) :
    iteratedFDeriv ℝ k (fun z => ∫ y, f z y ∂ν) x v =
      ∫ y, iteratedFDeriv ℝ k (fun z => f z y) x v ∂ν := by
  letI := FiniteDimensional.complete ℝ B
  obtain ⟨hs,he⟩ := parameter ν ho hf hj
  let c (σ : Fin k → Fin d) := ∏ i, v i (σ i)
  have hc (σ : Fin k → Fin d) : Continuous (jet f (multi σ) x) :=
    (hj (multi σ) ((multi_degree _).trans_le hk)).comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => ⟨hx,trivial⟩)
  have hi (σ : Fin k → Fin d) : Integrable (fun y => c σ • jet f (multi σ) x y) ν :=
    ((hc σ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).smul _
  have hv (y : Y) : iteratedFDeriv ℝ k (fun z => f z y) x v =
      ∑ σ, c σ • jet f (multi σ) x y := by
    rw [expansion]
    exact Finset.sum_congr rfl fun σ _ =>
      congrArg (c σ • ·) (partial_apply ho (hf y) hk σ hx)
  rw [expansion]
  simp_rw [hv]
  rw [integral_finsetSum _ (fun σ _ => hi σ)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [partial_apply ho hs hk σ hx,he _ ((multi_degree _).trans_le hk) hx,integral_smul]

theorem parameter_smooth (ν : Measure Y) [IsFiniteMeasure ν] (ho : IsOpen U)
    (hf : ∀ y, ContDiffOn ℝ ∞ (fun x => f x y) U)
    (hj : ∀ α : MultiIndex d, ContinuousOn (Function.uncurry (jet f α)) (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun x => ∫ y, f x y ∂ν) U ∧
    ∀ k : ℕ, ∀ v : Fin k → Domain d, ∀ x ∈ U,
      iteratedFDeriv ℝ k (fun z => ∫ y, f z y ∂ν) x v =
        ∫ y, iteratedFDeriv ℝ k (fun z => f z y) x v ∂ν := by
  have hh (k : ℕ) (y) : ContDiffOn ℝ k (fun x => f x y) U :=
    (hf y).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
  exact ⟨contDiffOn_infty.mpr fun k => (parameter ν ho (hh k) (fun α _ => hj α)).1,
    fun k v _ hx => parameter_directions ν ho (hh k) (fun α _ => hj α) le_rfl v hx⟩

end Curvature.Sharp
