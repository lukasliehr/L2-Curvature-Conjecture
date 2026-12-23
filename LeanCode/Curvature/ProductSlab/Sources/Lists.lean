import Curvature.Connection.Classes.Uniform

/-!
# Fixed signed source lists

Definition `st:x3-158:signed-sources`. One choice of the lists of `st:connection:TA0` is made before
any foliation. An index is an ordered rotational pair or a spatial direction, and has one scalar
list and three flux lists. `sourceConstant` is the maximum of one and of all the coefficient sums.
-/

open Module Set
open scoped ContDiff Manifold Topology LaurentPolynomial
noncomputable section

namespace Curvature.Connection

universe u v w

open Family

/-- The index set of the signed equations: the ordered pairs of `T q` and the directions of
`d (T n)`. -/
abbrev SourceIndex := (Fin 3 × Fin 3) ⊕ Fin 3

namespace Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

/-- The functions `w_ι`: the entry `T q^j_i` for `ι = (i,j)` and `e_m (T n)` for `ι = m`. -/
def temporalEntry : SourceIndex → M → ℝ
  | .inl a => C.T fun p => C.q p a.2 a.1
  | .inr m => fun p => C.d (C.T (Curvature.lapse I g t)) p m

theorem temporalEntry_pair (i j : Fin 3) :
    C.temporalEntry (.inl (i,j)) = C.T fun p => C.q p j i := rfl

theorem temporalEntry_direction (m : Fin 3) :
    C.temporalEntry (.inr m) = fun p => C.d (C.T (Curvature.lapse I g t)) p m := rfl

end Setting

/-- A simultaneous choice of the lists of `st:connection:TA0` for all indices. -/
structure SourceWitness (L : SourceIndex → SourceList F₁)
    (L₂ : SourceIndex → Fin 3 → SourceList F₂) : Prop where
  equation : ∀ {E : Type v} {H : Type w} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
    (C : Setting I g t), C.metric.Vacuum → C.Coulomb → ∀ a,
      C.DivergenceForm (C.temporalEntry a) (L a) (L₂ a)

/-- The coefficient sums of a family of lists are at most `c`. -/
structure SourceDominated (L : SourceIndex → SourceList F₁)
    (L₂ : SourceIndex → Fin 3 → SourceList F₂) (c : ℝ) : Prop where
  one_le : 1 ≤ c
  low : ∀ a, weight (L a) ≤ c
  flux : ∀ a l, weight (L₂ a l) ≤ c

theorem exists_witness : ∃ (c : ℝ) (L : SourceIndex → SourceList F₁)
    (L₂ : SourceIndex → Fin 3 → SourceList F₂),
    SourceDominated L L₂ c ∧ SourceWitness.{u,v,w} L L₂ := by
  obtain ⟨c,G,G₂,N,N₂,hc,⟨h₁,h₂,h₃,h₄⟩,h⟩ := temporal_equations.{u,v,w}
  refine ⟨c,Sum.elim (fun a => G a.2 a.1) N,Sum.elim (fun a => G₂ a.2 a.1) N₂,⟨hc,?_,?_⟩,⟨?_⟩⟩
  · rintro (a | m)
    exacts [h₁ _ _,h₃ _]
  · rintro (a | m) l
    exacts [h₂ _ _ _,h₄ _ _]
  · intro E H M _ _ _ _ _ _ I _ g t C hv hC
    have hC' := h C hv hC
    rintro (a | m)
    exacts [hC'.1 _ _,hC'.2.1 _]

/-- The fixed scalar lists. -/
def sourceList : SourceIndex → SourceList F₁ :=
  exists_witness.{u,v,w}.choose_spec.choose

/-- The fixed flux lists. -/
def fluxList : SourceIndex → Fin 3 → SourceList F₂ :=
  exists_witness.{u,v,w}.choose_spec.choose_spec.choose

theorem source_witness : SourceWitness.{u,v,w} sourceList.{u,v,w} fluxList.{u,v,w} :=
  exists_witness.{u,v,w}.choose_spec.choose_spec.choose_spec.2

/-- The constant `C_src`, the maximum of one and of the coefficient sums of the fixed lists. -/
def sourceConstant : ℝ :=
  max 1 (max (Finset.univ.sup' Finset.univ_nonempty fun a => weight (sourceList.{u,v,w} a))
    (Finset.univ.sup' Finset.univ_nonempty fun a : SourceIndex × Fin 3 =>
      weight (fluxList.{u,v,w} a.1 a.2)))

/-- The constant dominates every coefficient sum. -/
theorem source_dominated :
    SourceDominated sourceList.{u,v,w} fluxList.{u,v,w} sourceConstant.{u,v,w} where
  one_le := le_max_left _ _
  low a := (Finset.le_sup' (fun a => weight (sourceList.{u,v,w} a)) (Finset.mem_univ a)).trans
    ((le_max_left _ _).trans (le_max_right _ _))
  flux a l := (Finset.le_sup' (fun a : SourceIndex × Fin 3 => weight (fluxList.{u,v,w} a.1 a.2))
    (Finset.mem_univ (a,l))).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- The constant is the least one with this property. In particular it is at most the constant
which `st:connection:TA0` supplies with the lists. -/
theorem sourceConstant_le {c : ℝ} (h : SourceDominated sourceList.{u,v,w} fluxList.{u,v,w} c) :
    sourceConstant.{u,v,w} ≤ c :=
  max_le h.one_le (max_le (Finset.sup'_le _ _ fun a _ => h.low a)
    (Finset.sup'_le _ _ fun a _ => h.flux a.1 a.2))

/-- The constant of `st:connection:TA0` for the fixed lists. -/
theorem exists_dominating : ∃ c : ℝ, 1 ≤ c ∧ sourceConstant.{u,v,w} ≤ c ∧
    SourceDominated sourceList.{u,v,w} fluxList.{u,v,w} c :=
  have h := exists_witness.{u,v,w}.choose_spec.choose_spec.choose_spec.1
  ⟨exists_witness.{u,v,w}.choose,h.one_le,sourceConstant_le h,h⟩

namespace Setting

variable {E : Type v} {H : Type w} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

/-- The scalar source `f_{ι,1}`. -/
def temporalSource (a : SourceIndex) : M → ℝ := C.eval (sourceList.{u,v,w} a)

/-- The fluxes `f_{ι,2,l}`. -/
def temporalFlux (a : SourceIndex) (l : Fin 3) : M → ℝ := C.eval (fluxList.{u,v,w} a l)

/-- The evaluation of a list is the sum over its positions, with repetitions. -/
theorem eval_positions {S : Family} (L : SourceList S) (p : M) :
    C.eval L p = ∑ h : Fin L.length, evalAt (L.get h).2 (Curvature.lapse I g t p) *
      C.value S (L.get h).1 p := by
  rw [eval,← List.sum_ofFn]
  congr 1
  refine List.ext_get (by simp) fun n h₁ h₂ => ?_
  simp

theorem eval_empty (S : Family) (p : M) : C.eval ([] : SourceList S) p = 0 := rfl

/-- **Definition** `st:x3-158:signed-sources`. The evaluated sources are smooth, belong to the spans
of the two families and satisfy the signed equations. -/
theorem temporal_sources (hv : C.metric.Vacuum) (hc : C.Coulomb) (a : SourceIndex) :
    SmoothScalar I (C.temporalSource a) ∧ (∀ l, SmoothScalar I (C.temporalFlux a l)) ∧
    C.temporalSource a ∈ C.cls C.laurent F₁ ∧ (∀ l, C.temporalFlux a l ∈ C.cls C.laurent F₂) ∧
    ∀ p, C.lap (C.temporalEntry a) p =
      ∑ l, C.d (C.temporalFlux a l) p l + C.temporalSource a p := by
  have h := source_witness.{u,v,w}.equation C hv hc a
  exact ⟨h.smooth,h.smooth_flux,h.mem,h.mem_flux,h.equation⟩

/-- Uniform bounds of the sources by a bound of the members of the two families. -/
theorem temporal_source_bounds {p : M} (hp : Curvature.lapse I g t p ∈ Icc (1/2 : ℝ) (3/2))
    {b₁ b₂ : ℝ} (h₁ : ∀ h, |C.value F₁ h p| ≤ b₁) (h₂ : ∀ h, |C.value F₂ h p| ≤ b₂) (hb₁ : 0 ≤ b₁)
    (hb₂ : 0 ≤ b₂) (a : SourceIndex) : |C.temporalSource a p| ≤ sourceConstant.{u,v,w} * b₁ ∧
      ∀ l, |C.temporalFlux a l p| ≤ sourceConstant.{u,v,w} * b₂ :=
  ⟨(C.abs_eval_le _ hp h₁).trans (mul_le_mul_of_nonneg_right (source_dominated.low a) hb₁),
    fun l => (C.abs_eval_le _ hp h₂).trans
      (mul_le_mul_of_nonneg_right (source_dominated.flux a l) hb₂)⟩

end Setting
end Curvature.Connection
