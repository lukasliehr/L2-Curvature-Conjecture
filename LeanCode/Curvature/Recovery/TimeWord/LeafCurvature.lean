import Curvature.Recovery.TimeWord.LeafGauss

/-!
# The curvature arrays in terms of intrinsic components

Lemma `st:a25-cap-data:conversion`, the curvature entries and the converse formulas. By Gauss and
the three-dimensional Ricci formula the spatial block of `F_{il}` is linear in the components of
`Ric(g)` and `k ⊗ k`, and by Codazzi its boost entries are linear in those of `∇k`. In vacuum the
matrices `F_{0i}` are linear in the spatial ones. All these maps are fixed.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Recovery.Conversion

open Connection (Level Mat Setting SpatialArray electricMap sign_succ sign_zero)

/-! ### The fixed linear model -/

/-- Labels of the frame components of `Ric(g)`, `∇k` and `k ⊗ k`. -/
abbrev Label := (Fin 2 → Fin 3) ⊕ (Fin 3 → Fin 3) ⊕ (Fin 3 × Fin 3) × Fin 3 × Fin 3

/-- The matrices `F_{il}` as a linear function of the components of `Ric(g)`, `∇k` and `k ⊗ k`. -/
def spatialArray : (Label → ℝ) →ₗ[ℝ] SpatialArray where
  toFun x i l :=
    let d (b : Fin 3) := x (.inr (.inl ![l,i,b])) - x (.inr (.inl ![i,l,b]))
    Matrix.of (Fin.cons (Fin.cons 0 d) fun a => Fin.cons (d a) fun b =>
      spatialModel (Matrix.of fun u v => x (.inl ![u,v])) i l a b +
        x (.inr (.inr ((i,a),l,b))) - x (.inr (.inr ((l,a),i,b))))
  map_add' x y := by
    ext i l α β
    refine Fin.cases ?_ (fun a => ?_) α <;> refine Fin.cases ?_ (fun b => ?_) β
    · exact (add_zero _).symm
    · exact add_sub_add_comm _ _ _ _
    · exact add_sub_add_comm _ _ _ _
    · change spatialModel (Matrix.of (fun u v => x (.inl ![u,v])) +
        Matrix.of fun u v => y (.inl ![u,v])) i l a b + (_ + _) - (_ + _) =
          (spatialModel _ i l a b + _ - _) + (spatialModel _ i l a b + _ - _)
      simp only [spatialModel,Matrix.trace_add,Matrix.add_apply]
      ring
  map_smul' c x := by
    ext i l α β
    refine Fin.cases ?_ (fun a => ?_) α <;> refine Fin.cases ?_ (fun b => ?_) β
    · exact (mul_zero _).symm
    · exact (mul_sub _ _ _).symm
    · exact (mul_sub _ _ _).symm
    · change spatialModel (c • Matrix.of fun u v => x (.inl ![u,v])) i l a b + c * _ - c * _ =
        c * (spatialModel _ i l a b + _ - _)
      simp only [spatialModel,Matrix.trace_smul,Matrix.smul_apply,smul_eq_mul]
      ring

/-- One matrix of a spatial array. -/
def block (i l : Fin 3) : SpatialArray →ₗ[ℝ] Mat where
  toFun V := V i l
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The matrix `F_{μν}` as a linear function of the spatial matrices in vacuum. -/
def fullArray (μ ν : Fin 4) : SpatialArray →ₗ[ℝ] Mat :=
  Fin.cases (Fin.cases 0 electricMap ν) (fun i => Fin.cases (-electricMap i) (block i) ν) μ

section Leaf

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ} (C : Setting I g t)

theorem full_array (hv : C.metric.Vacuum) (μ ν : Fin 4) (q : M) :
    C.F μ ν q = fullArray μ ν (C.spatialF q) := by
  refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun l => ?_) ν
  · exact C.Fform_diag q _
  · exact C.electric_recovery l hv q
  · exact (C.Fform_alt q _ _).trans (congrArg Neg.neg (C.electric_recovery i hv q))
  · rfl

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
  (L : Level I J t s j)

/-- The frame components of `Ric(g)`, `∇k` and `k ⊗ k` on the leaf. -/
def arrays (p : N) : Label → ℝ :=
  Sum.elim (fun v => component C L (ricciTensor C L) v p) <|
    Sum.elim (fun v => component C L (derivativeTensor C L) v p) fun a =>
      component C L (secondTensor C J j) ![a.1.1,a.1.2] p *
        component C L (secondTensor C J j) ![a.2.1,a.2.2] p

theorem spatial_array (p : N) : C.spatialF (j p) = spatialArray (arrays C L p) := by
  ext i l α β
  refine Fin.cases ?_ (fun a => ?_) α <;> refine Fin.cases ?_ (fun b => ?_) β
  · exact C.temporal_diagonal_F (j p) i.succ l.succ
  · exact (codazzi C L i l b p).trans (neg_sub _ _)
  · have h : C.F i.succ l.succ (j p) a.succ 0 = C.F i.succ l.succ (j p) 0 a.succ := by
      rw [Setting.F,C.Fform_entry,C.Fform_entry,sign_zero,sign_succ,
        C.metric.four_swap_last _ _ (C.e a.succ (j p))]
      ring
    exact h.trans ((codazzi C L i l a p).trans (neg_sub _ _))
  · refine (gauss C L i l a b p).trans ?_
    have h : leafCurvature C L p i l a b =
        spatialModel (Matrix.of fun u v => component C L (ricciTensor C L) ![u,v] p) i l a b := by
      rw [(three_dimensional (leafCurvature_symm C L p)).2]
      congr 2
      ext u v
      exact leafCurvature_ricci C L p u v
    have hk (u v u' v' : Fin 3) : arrays C L p (.inr (.inr ((u,v),u',v'))) =
        C.k u v (j p) * C.k u' v' (j p) := by
      rw [arrays,Sum.elim_inr,Sum.elim_inr,second_component C L,second_component C L]
      rfl
    change _ = spatialModel _ i l a b + arrays C L p (.inr (.inr ((i,a),l,b))) -
      arrays C L p (.inr (.inr ((l,a),i,b)))
    rw [h,hk,hk]
    rfl

end Leaf

/-- **Lemma `st:a25-cap-data:conversion`, the curvature entries.** There are fixed real numbers
`c`, independent of the slab, the frame and the leaf, such that in vacuum every entry
`(F_{μν})^α_β` on a leaf is the combination with coefficients `c` of the frame components of
`Ric(g)`, `∇k` and `k ⊗ k`. -/
theorem curvature_components : ∃ c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Label → ℝ,
    ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
      [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ} (C : Setting I g t)
      {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
      {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
      (L : Level I J t s j), C.metric.Vacuum → ∀ (μ ν α β : Fin 4) (p : N),
        C.F μ ν (j p) α β = ∑ a, c μ ν α β a * arrays C L p a := by
  let f (μ ν α β : Fin 4) : (Label → ℝ) →ₗ[ℝ] ℝ :=
    (Matrix.entryLinearMap ℝ ℝ α β).comp ((fullArray μ ν).comp spatialArray)
  refine ⟨fun μ ν α β a => f μ ν α β fun b => if a = b then 1 else 0,?_⟩
  intro E H M _ _ _ _ _ _ I _ g t C K N _ _ _ J _ s j L hv μ ν α β p
  have h : C.F μ ν (j p) α β = f μ ν α β (arrays C L p) := by
    rw [full_array C hv μ ν (j p),spatial_array C L p]
    rfl
  rw [h,LinearMap.pi_apply_eq_sum_univ (f μ ν α β)]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- **Lemma `st:a25-cap-data:conversion`, the converse formulas** `k_{il} = -(A_i)^0_l` and
`Ric(g)_{il} = -(F_{0i})^0_l + (k²)_{il}` on a leaf in vacuum. -/
theorem leaf_converse {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
    (C : Setting I g t) {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
    (L : Level I J t s j) (hv : C.metric.Vacuum) (i l : Fin 3) (p : N) :
    component C L (secondTensor C J j) ![i,l] p = -C.A i.succ (j p) 0 l.succ ∧
      component C L (ricciTensor C L) ![i,l] p =
        -C.F 0 i.succ (j p) 0 l.succ + C.kSq i l (j p) := by
  refine ⟨?_,ricci_vacuum C L hv i l p⟩
  rw [second_component C L,(C.spatial_boost i l (j p)).1,neg_neg]
  rfl

end Curvature.Recovery.Conversion
