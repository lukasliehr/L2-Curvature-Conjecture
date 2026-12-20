import Curvature.Hypersurface.Basic

/-!
# Signed traces of the hypersurface curvature identities

The algebraic trace calculations in `st:fm010-4:signed-gauss` and
`sc:geometry:gauss-codazzi`. A basis of the ambient space is obtained by
adjoining the actual normal to the chosen tangent frame. The Ricci trace
uses the first and third slots. The normal term carries exactly one sign.
-/

noncomputable section

open Module Set
namespace Curvature.Hypersurface.Slice
open Chart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Slice E F) {x : E}
    {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem shape_coordinate (hx : x ∈ s.U) (e : Basis ι ℝ E)
    (he : ∀ i j, s.h x (e i) (e j) = if i = j then 1 else 0) (u : E) (i : ι) :
    e.repr (s.shape x u) i = s.b x u (e i) := by
  have ho : Observer.OrthoFrame (s.h x).toBilinForm e := he
  rw [← ho.coord, ContinuousLinearMap.toBilinForm_apply, s.shape_lower hx]

theorem b_shape_sum (hx : x ∈ s.U) (e : Basis ι ℝ E)
    (he : ∀ i j, s.h x (e i) (e j) = if i = j then 1 else 0) (u v : E) :
    s.b x u (s.shape x v) = ∑ i, s.b x v (e i) * s.b x u (e i) := by
  rw [← e.sum_repr (s.shape x v), map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [s.shape_coordinate hx e he, map_smul, smul_eq_mul]

private def frame (x : E) (e : Basis ι ℝ E) (j : Option ι) : F :=
  j.elim (s.N x) (fun i ↦ s.L (e i))

private def signs (j : Option ι) : ℝ := j.elim s.ε (fun _ ↦ 1)

omit [Fintype ι] [DecidableEq ι] in
private theorem signs_sq (i : Option ι) : s.signs i * s.signs i = 1 := by
  cases i with
  | none => exact s.sign
  | some => exact one_mul _

omit [Fintype ι] in
private theorem frame_gram (hx : x ∈ s.U) (e : Basis ι ℝ E)
    (he : ∀ i j, s.h x (e i) (e j) = if i = j then 1 else 0) :
    ∀ i j, s.g (s.L x) (s.frame x e i) (s.frame x e j) =
      if i = j then s.signs i else 0 := by
  rintro (_|i) (_|j)
  · exact s.unit x hx
  · exact s.normal x hx _
  · rw [s.ambient.symm _ (s.maps hx)]
    exact s.normal x hx _
  · simp [frame, signs, ← s.induced x hx, he]

/-- Every orthonormal tangent basis extends to the signed normal frame. -/
theorem adapted_basis (hx : x ∈ s.U) (e : Basis ι ℝ E)
    (he : ∀ i j, s.h x (e i) (e j) = if i = j then 1 else 0) :
    ∃ B : Basis (Option ι) ℝ F, B none = s.N x ∧
      (∀ i, B (some i) = s.L (e i)) ∧
      ∀ i j, s.g (s.L x) (B i) (B j) =
        if i = j then i.elim s.ε (fun _ ↦ 1) else 0 := by
  have hg := s.frame_gram hx e he
  have hi : LinearIndependent ℝ (s.frame x e) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have hu := congrArg (s.g (s.L x) (s.frame x e i)) hc
    simp only [map_sum, map_smul, smul_eq_mul, hg, mul_ite, mul_zero,
      Fintype.sum_ite_eq, map_zero] at hu
    have hv := congrArg (fun t ↦ t * s.signs i) hu
    simpa only [mul_assoc, s.signs_sq, mul_one, zero_mul] using hv
  have hcard : Fintype.card (Option ι) = finrank ℝ F := by
    rw [Fintype.card_option, s.codim, finrank_eq_card_basis e]
  let B := basisOfLinearIndependentOfCardEqFinrank hi hcard
  have hB : ⇑B = s.frame x e := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  refine ⟨B, ?_, ?_, ?_⟩
  · rw [hB]; rfl
  · intro i; rw [hB]; rfl
  · rw [hB]
    exact hg

variable [FiniteDimensional ℝ E]

theorem mean_eq_sum (hx : x ∈ s.U) (e : Basis ι ℝ E)
    (he : ∀ i j, s.h x (e i) (e j) = if i = j then 1 else 0) :
    s.mean x = ∑ i, s.b x (e i) (e i) := by
  rw [mean, traceL_eq_sum _ e]
  exact Finset.sum_congr rfl fun i _ ↦ s.shape_coordinate hx e he _ _

theorem normSq_eq_sum (hx : x ∈ s.U) (e : Basis ι ℝ E)
    (he : ∀ i j, s.h x (e i) (e j) = if i = j then 1 else 0)
    (hb : ∀ u v, s.b x u v = s.b x v u) :
    s.normSq x = ∑ i, ∑ j, (s.b x (e i) (e j)) ^ 2 := by
  rw [normSq, traceL_eq_sum _ e]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, s.shape_coordinate hx e he,
    hb, s.b_shape_sum hx e he]
  simp only [sq]

theorem tangent_ricci_sum (hx : x ∈ s.U) (e : Basis ι ℝ E)
    (he : ∀ i j, s.h x (e i) (e j) = if i = j then 1 else 0) (v w : E) :
    ricci s.h x v w = ∑ i, curvatureValue s.h x (e i) v (e i) w := by
  simpa only [one_mul] using s.metric.ricci_signed hx (b := e) (ε := fun _ ↦ 1)
    (fun _ ↦ one_mul _) he v w

theorem tangent_scalar_sum (hx : x ∈ s.U) (e : Basis ι ℝ E)
    (he : ∀ i j, s.h x (e i) (e j) = if i = j then 1 else 0) :
    scalarCurvature s.h x = ∑ i, ricci s.h x (e i) (e i) := by
  simpa only [one_mul] using s.metric.scalar_signed hx (b := e) (ε := fun _ ↦ 1)
    (fun _ ↦ one_mul _) he

variable [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
theorem ambient_ricci_sum (hx : x ∈ s.U) (e : Basis ι ℝ E)
    (he : ∀ i j, s.h x (e i) (e j) = if i = j then 1 else 0) (v w : F) :
    ricci s.g (s.L x) v w = s.ε * curvatureValue s.g (s.L x) (s.N x) v (s.N x) w +
      ∑ i, curvatureValue s.g (s.L x) (s.L (e i)) v (s.L (e i)) w := by
  obtain ⟨B, hN, hL, hB⟩ := s.adapted_basis hx e he
  rw [s.ambient.ricci_signed (s.maps hx) (b := B) (ε := s.signs) s.signs_sq hB,
    Fintype.sum_option]
  simp [signs, hN, hL]

omit [FiniteDimensional ℝ E] in
theorem ambient_scalar_sum (hx : x ∈ s.U) (e : Basis ι ℝ E)
    (he : ∀ i j, s.h x (e i) (e j) = if i = j then 1 else 0) :
    scalarCurvature s.g (s.L x) = s.ε * ricci s.g (s.L x) (s.N x) (s.N x) +
      ∑ i, ricci s.g (s.L x) (s.L (e i)) (s.L (e i)) := by
  obtain ⟨B, hN, hL, hB⟩ := s.adapted_basis hx e he
  rw [s.ambient.scalar_signed (s.maps hx) (b := B) (ε := s.signs) s.signs_sq hB,
    Fintype.sum_option]
  simp [signs, hN, hL]

omit [FiniteDimensional ℝ E] in
theorem electric_symm (hx : x ∈ s.U) (u v : E) : s.electric x u v = s.electric x v u := by
  letI := FiniteDimensional.complete ℝ F
  exact s.ambient.pair_symmetry (s.maps hx) _ _ _ _

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem curvature_repeat (u v w : F) :
    curvatureValue s.g (s.L x) u u v w = 0 := by
  linarith only [curvatureValue_swap_first s.g (s.L x) u u v w]

omit [FiniteDimensional ℝ E] in
theorem electric_trace (hx : x ∈ s.U) (e : Basis ι ℝ E)
    (he : ∀ i j, s.h x (e i) (e j) = if i = j then 1 else 0) :
    ∑ i, s.electric x (e i) (e i) = ricci s.g (s.L x) (s.N x) (s.N x) := by
  letI := FiniteDimensional.complete ℝ F
  rw [s.ambient_ricci_sum hx e he, s.curvature_repeat, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [electric, curvatureValue_swap_first, s.ambient.curvatureValue_swap_last (s.maps hx),
    neg_neg]

/-- The first signed trace of the Gauss identity. -/
theorem ricci_formula (hx : x ∈ s.U) (hb : ∀ u v, s.b x u v = s.b x v u)
    (hGauss : ∀ u v z w, curvatureValue s.g (s.L x) (s.L u) (s.L v) (s.L z) (s.L w) =
      curvatureValue s.h x u v z w -
        s.ε * (s.b x u z * s.b x v w - s.b x u w * s.b x v z)) (v w : E) :
    ricci s.h x v w = ricci s.g (s.L x) (s.L v) (s.L w) - s.ε * s.electric x v w +
      s.ε * (s.mean x * s.b x v w - s.b x v (s.shape x w)) := by
  obtain ⟨e, he⟩ := exists_ortho_frame (B := (s.h x).toBilinForm)
    (s.metric.symm x hx) (s.positive x hx) rfl
  rw [s.ambient_ricci_sum hx e he, s.tangent_ricci_sum hx e he v w,
    s.mean_eq_sum hx e he, s.b_shape_sum hx e he, electric]
  simp only [hGauss, hb w, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- The second trace, retaining the normal Ricci term even off vacuum. -/
theorem scalar_formula (hx : x ∈ s.U) (hb : ∀ u v, s.b x u v = s.b x v u)
    (hGauss : ∀ u v z w, curvatureValue s.g (s.L x) (s.L u) (s.L v) (s.L z) (s.L w) =
      curvatureValue s.h x u v z w -
        s.ε * (s.b x u z * s.b x v w - s.b x u w * s.b x v z)) :
    scalarCurvature s.h x - s.ε * ((s.mean x) ^ 2 - s.normSq x) =
      scalarCurvature s.g (s.L x) - 2 * s.ε * ricci s.g (s.L x) (s.N x) (s.N x) := by
  obtain ⟨e, he⟩ := exists_ortho_frame (B := (s.h x).toBilinForm)
    (s.metric.symm x hx) (s.positive x hx) rfl
  rw [s.tangent_scalar_sum hx e he, s.ambient_scalar_sum hx e he,
    s.normSq_eq_sum hx e he hb]
  simp only [s.ricci_formula hx hb hGauss, s.b_shape_sum hx e he,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    s.electric_trace hx e he, ← s.mean_eq_sum hx e he, sq]
  ring

omit [FiniteDimensional ℝ E] in
/-- The mixed trace from Codazzi, prior to commuting the derivative of
the trace or imposing any maximality condition. -/
theorem ricci_normal (hx : x ∈ s.U) (e : Basis ι ℝ E)
    (he : ∀ i j, s.h x (e i) (e j) = if i = j then 1 else 0)
    (hCodazzi : ∀ u v z, curvatureValue s.g (s.L x) (s.L u) (s.L v) (s.L z) (s.N x) =
      s.ε * (s.db x u v z - s.db x v u z)) (v : E) :
    ricci s.g (s.L x) (s.N x) (s.L v) =
      s.ε * ((∑ i, s.db x (e i) v (e i)) - ∑ i, s.db x v (e i) (e i)) := by
  letI := FiniteDimensional.complete ℝ F
  rw [s.ambient_ricci_sum hx e he, s.curvature_repeat, mul_zero, zero_add,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [s.ambient.pair_symmetry (s.maps hx)]
  exact hCodazzi _ _ _

end Curvature.Hypersurface.Slice
