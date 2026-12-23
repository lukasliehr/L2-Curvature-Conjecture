import Curvature.Recovery.ReducedClasses
import Curvature.Recovery.Setting.Bounds

/-!
# The equation for `v` with undifferentiated sources

`st:fd176-1:reduced`. The entries of `v = (d(Tn),Tq)` satisfy `Δv = G + ∑ e_i G_i`, where `G` and
`G_i` are Laurent combinations of the products in two fixed tables. The Laurent polynomial of each
product depends only on the entry of `v` and on the product. The polynomials are chosen in the
product of all vacuum Coulomb frame algebras and carried to every slab by projection. The matrix
`T A₀` is `M(n) v + P` with an explicit linear map `M(ρ)` and a quadratic remainder `P`.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology LaurentPolynomial
noncomputable section

namespace Curvature.Recovery

universe u v w

open Connection (FrameAlgebra Hom Mat Model Setting ev evalAt matrix smoothAlgebra universal
  universal_coulomb universal_vacuum)
open DivCurl (arrayNorm arrayNorm_sq)

/-! ### Morphisms -/

section Transport

variable {B B' : Type*} [CommRing B] [Algebra ℝ B] [CommRing B'] [Algebra ℝ B']
  {E : FrameAlgebra B} {E' : FrameAlgebra B'} (φ : Hom E E') {rows : List (List Factor)}

theorem hom_vector (z : TemporalIndex) : φ.map (vector E z) = vector E' z := by
  rcases z with i | a
  · exact (φ.d _ _).trans (congrArg (E'.d i) ((φ.T _).trans (congrArg E'.T φ.n)))
  · exact (φ.T _).trans (congrArg E'.T (φ.A 0 _ _))

theorem hom_factor (x : Factor) (a : x.Index) : φ.map (factor E x a) = factor E' x a := by
  cases x with
  | dvel => exact (φ.d _ _).trans (congrArg (E'.d a.1) (hom_vector φ a.2))
  | vel => exact hom_vector φ a
  | temporal => exact φ.value (.d .time) a
  | first => exact φ.value Factor.firstFamily a
  | conn => exact φ.value Connection.Family.conn a
  | tag => exact φ.value (.union .space .accel) a
  | boost => exact φ.value .lapse a

theorem hom_choice (W : List Factor) (a : Choice W) :
    φ.map (choiceValue E W a) = choiceValue E' W a :=
  (map_prod φ.map _ _).trans (Finset.prod_congr rfl fun _ _ => hom_factor φ _ _)

variable (E) in
/-- The combination of all products of a table with given Laurent coefficients. -/
def tableEval (c : Entry rows → ℝ[T;T⁻¹]) : B := ∑ y, E.coef (c y) * choiceValue E _ y.2

theorem hom_table (c : Entry rows → ℝ[T;T⁻¹]) : φ.map (tableEval E c) = tableEval E' c := by
  rw [tableEval,map_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [map_mul,φ.coef,hom_choice]

end Transport

/-- Common coefficients for all vacuum Coulomb frame algebras. -/
theorem exists_reduced : ∃ (c : TemporalIndex → Entry sourceRows → ℝ[T;T⁻¹])
    (c' : TemporalIndex → Fin 3 → Entry fluxRows → ℝ[T;T⁻¹]),
    ∀ {B : Type u} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B), E.Vacuum → E.Coulomb →
      ∀ z, E.lap (vector E z) = tableEval E (c z) + ∑ i, E.d i (tableEval E (c' z i)) := by
  have hv := universal_vacuum.{u}
  have hc := universal_coulomb.{u}
  have h (z : TemporalIndex) : ∃ (c : Entry sourceRows → ℝ[T;T⁻¹])
      (c' : Fin 3 → Entry fluxRows → ℝ[T;T⁻¹]), universal.{u}.lap (vector universal.{u} z) =
        tableEval universal.{u} c + ∑ i, universal.{u}.d i (tableEval universal.{u} (c' i)) := by
    rcases z with i | ⟨j,i⟩
    · obtain ⟨c,h₁⟩ := exists_coefficients (source_le (universal.{u}.H_S_mem i))
      choose c' h₂ using fun l => exists_coefficients
        (flux_le (FrameAlgebra.fluxN_mem (E := universal.{u}) i l))
      refine ⟨c,c',(hv.lap_d_T_n i).trans ((add_comm _ _).trans ?_)⟩
      exact congrArg₂ (· + ·) h₁.symm (Finset.sum_congr rfl fun l _ =>
        congrArg (universal.{u}.d l) (h₂ l).symm)
    · obtain ⟨c,h₁⟩ := exists_coefficients (source_le (FrameAlgebra.sourceQ_mem hv hc j i))
      choose c' h₂ using fun l => exists_coefficients
        (flux_le (FrameAlgebra.fluxQ_mem hv hc j i l))
      refine ⟨c,c',(hv.lap_T_q hc j i).trans ((add_comm _ _).trans ?_)⟩
      exact congrArg₂ (· + ·) h₁.symm (Finset.sum_congr rfl fun l _ =>
        congrArg (universal.{u}.d l) (h₂ l).symm)
  choose c c' h using h
  refine ⟨c,c',fun {B} _ _ E hE hE' z => ?_⟩
  let φ : Hom universal.{u} E := (Model.mk B E hE hE').proj
  have h := congrArg φ.map (h z)
  simp only [map_add,map_sum,Hom.lap,Hom.d,hom_table,hom_vector] at h
  exact h

/-! ### The arrays and the equation on a slab -/

section Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) {rows : List (List Factor)}

/-- The array of a factor on the slab. -/
def array (x : Factor) (p : M) (a : x.Index) : ℝ := (factor C.algebra x a).1 p

theorem array_smooth (x : Factor) : SmoothArray I (array C x) :=
  fun a => (factor C.algebra x a).2

/-- The combination of the products of a table with Laurent polynomials in the lapse. -/
def reduced (c : Entry rows → ℝ[T;T⁻¹]) (p : M) : ℝ :=
  ∑ y, evalAt (c y) (lapse I g t p) * ∏ i, array C ((rows.get y.1).get i) p (y.2 i)

/-- The span over the Laurent polynomials in the lapse of the products of a table. -/
def reducedClass (rows : List (List Factor)) : Submodule C.laurent (M → ℝ) :=
  Submodule.span C.laurent (range fun (y : Entry rows) p =>
    ∏ i, array C ((rows.get y.1).get i) p (y.2 i))

theorem vector_value (z : TemporalIndex) :
    (vector C.algebra z).1 = fun p => temporalVector C p z := by
  rcases z with i | a <;> rfl

theorem ev_table (c : Entry rows → ℝ[T;T⁻¹]) (p : M) :
    ev I p (tableEval C.algebra c) = reduced C c p := by
  rw [tableEval,map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul,C.ev_coef,choiceValue,map_prod]
  rfl

theorem table_value (c : Entry rows → ℝ[T;T⁻¹]) : (tableEval C.algebra c).1 = reduced C c :=
  funext (ev_table C c)

theorem reduced_smooth (c : Entry rows → ℝ[T;T⁻¹]) : SmoothScalar I (reduced C c) :=
  table_value C c ▸ (tableEval C.algebra c).2

theorem reduced_mem (c : Entry rows → ℝ[T;T⁻¹]) : reduced C c ∈ reducedClass C rows := by
  have hb (y : Entry rows) : (fun p => evalAt (c y) (lapse I g t p)) ∈ C.laurent :=
    ⟨C.algebra.coef (c y),C.algebra.coef_mem _,funext (C.ev_coef (c y))⟩
  have he : reduced C c = ∑ y, (⟨_,hb y⟩ : C.laurent) •
      fun p => ∏ i, array C ((rows.get y.1).get i) p (y.2 i) := by
    funext p
    rw [Finset.sum_apply]
    rfl
  rw [he]
  exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨y,rfl⟩)

/-- The equation `Δ f = G + ∑ e_i G_i`, where `G` and `G_i` are given by Laurent coefficients of
the products `dA₀ Z`, `H² Z`, `H⁴`, `U dv`, `U H v`, `Z v_b`, `H² v_b` and `H Z`, `H³`, `U v`. -/
structure ReducedForm (f : M → ℝ) (c : Entry sourceRows → ℝ[T;T⁻¹])
    (c' : Fin 3 → Entry fluxRows → ℝ[T;T⁻¹]) : Prop where
  smooth : SmoothScalar I (reduced C c)
  smooth_flux : ∀ i, SmoothScalar I (reduced C (c' i))
  mem : reduced C c ∈ reducedClass C sourceRows
  mem_flux : ∀ i, reduced C (c' i) ∈ reducedClass C fluxRows
  equation : ∀ p, C.lap f p = reduced C c p + ∑ i, C.d (reduced C (c' i)) p i

variable {C} in
theorem reducedForm_of {z : TemporalIndex} {c : Entry sourceRows → ℝ[T;T⁻¹]}
    {c' : Fin 3 → Entry fluxRows → ℝ[T;T⁻¹]} (h : C.algebra.lap (vector C.algebra z) =
      tableEval C.algebra c + ∑ i, C.algebra.d i (tableEval C.algebra (c' i))) :
    ReducedForm C (fun p => temporalVector C p z) c c' where
  smooth := reduced_smooth C c
  smooth_flux i := reduced_smooth C (c' i)
  mem := reduced_mem C c
  mem_flux i := reduced_mem C (c' i)
  equation p := by
    have h := congrArg (ev I p) h
    rw [C.ev_lap,vector_value,map_add,map_sum,ev_table] at h
    refine h.trans (congrArg (fun x => reduced C c p + x) (Finset.sum_congr rfl fun i _ => ?_))
    rw [C.ev_d,table_value]

/-! ### The matrix `T A₀` -/

/-- The linear map `M(ρ)` with `Y^j_i = y^j_i`, `Y^0_i = Y^i_0 = ρ⁻¹ x_i` and `Y^0_0 = 0`. -/
def boostMap (ρ : ℝ) : (TemporalIndex → ℝ) →ₗ[ℝ] Mat where
  toFun v := Matrix.of fun α β => Fin.cases (Fin.cases 0 (fun i => ρ⁻¹ * v (.inl i)) β)
    (fun j => Fin.cases (ρ⁻¹ * v (.inl j)) (fun i => v (.inr (j,i))) β) α
  map_add' v v' := by
    ext α β
    cases α using Fin.cases <;> cases β using Fin.cases <;> simp [mul_add]
  map_smul' c v := by
    ext α β
    cases α using Fin.cases <;> cases β using Fin.cases <;> simp [mul_left_comm]

theorem boostMap_entries (ρ : ℝ) (v : TemporalIndex → ℝ) (i j : Fin 3) :
    boostMap ρ v j.succ i.succ = v (.inr (j,i)) ∧ boostMap ρ v 0 i.succ = ρ⁻¹ * v (.inl i) ∧
      boostMap ρ v i.succ 0 = ρ⁻¹ * v (.inl i) ∧ boostMap ρ v 0 0 = 0 := ⟨rfl,rfl,rfl,rfl⟩

/-- The remainder `P` with `P^0_i = P^i_0 = ∑_m (k_im + q^m_i) a_m`. -/
def boostRemainder (p : M) : Mat :=
  Matrix.of fun α β => Fin.cases (Fin.cases 0 (fun i => ∑ m, (C.k i m p + C.q p m i) * C.a m p) β)
    (fun j => Fin.cases (∑ m, (C.k j m p + C.q p m j) * C.a m p) (fun _ => 0) β) α

/-- `T A₀ = M(n) v + P`. -/
theorem temporal_matrix (p : M) : matrix C.T (C.A 0) p =
    boostMap (lapse I g t p) (temporalVector C p) + boostRemainder C p := by
  have hb (i : Fin 3) : C.T (C.a i) p = (lapse I g t p)⁻¹ * temporalVector C p (.inl i) +
      ∑ m, (C.k i m p + C.q p m i) * C.a m p := boost_relation C i p
  ext α β
  cases α using Fin.cases with
  | zero =>
    cases β using Fin.cases with
    | zero =>
      change ev I p (C.algebra.T (C.algebra.A 0 0 0)) = 0 + 0
      rw [C.algebra.diag,map_zero,map_zero,add_zero]
    | succ i =>
      refine Eq.trans ?_ (hb i)
      exact congrArg (fun f => C.T f p) (funext fun q => (C.temporal_boost i q).1)
  | succ j =>
    cases β using Fin.cases with
    | zero =>
      refine Eq.trans ?_ (hb j)
      exact congrArg (fun f => C.T f p) (funext fun q => (C.temporal_boost j q).2.1)
    | succ i => exact (add_zero _).symm

end Setting

/-- **Lemma** `st:fd176-1:reduced`. The Laurent coefficients of all products are fixed before the
slab and depend only on the entry of `v` and on the product. -/
theorem reduced_equation : ∃ (c : TemporalIndex → Entry sourceRows → ℝ[T;T⁻¹])
    (c' : TemporalIndex → Fin 3 → Entry fluxRows → ℝ[T;T⁻¹]),
    ∀ {E : Type v} {H : Type w} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
      {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
      {C : Setting I g t} {J : Time.Interval} {P : J → Type*} [∀ s, TopologicalSpace (P s)]
      [∀ s, ChartedSpace Harmonic.X (P s)] [∀ s, IsManifold 𝓘(ℝ,Harmonic.X) ∞ (P s)]
      {j : ∀ s, P s → M}, FramedSlab C J P j →
      (∀ z, ReducedForm C (fun p => temporalVector C p z) (c z) (c' z)) ∧
      ∀ p, matrix C.T (C.A 0) p =
        boostMap (lapse I g t p) (temporalVector C p) + boostRemainder C p := by
  obtain ⟨c,c',h⟩ := exists_reduced.{u}
  refine ⟨c,c',?_⟩
  intro E H M _ _ _ _ _ _ I _ g t C J P _ _ _ j hF
  exact ⟨fun z => reducedForm_of (h C.algebra (C.algebra_vacuum hF.vacuum)
    (C.algebra_coulomb hF.coulomb) z),temporal_matrix C⟩

end Curvature.Recovery
