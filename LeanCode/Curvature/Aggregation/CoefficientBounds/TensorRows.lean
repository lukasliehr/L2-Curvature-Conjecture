import Curvature.Aggregation.CoefficientBounds.PlacedArrays
import Curvature.Aggregation.CoefficientBounds.ScalarRows

/-!
# Terms with a derivative of a coefficient

Lemma `st:fd144-1:tensor-rows`. The five rows contain `Nτ` and `(d_Pτ)(V)` at the first angle and
`(∇_Pχ)(U,U,U)`, `(∇_PΞ)(U,U)`, `(d_PK)(U)` at the second one. In components they are finite sums of
normal monomials with one entry of the differentiated coefficient, of the inverse degrees
`2, 3, 3, 2, 1`. The array of this coefficient times the scalar has caps of the size `CηW√Λ`, the
scalar at the other angle caps of the size `W`. At the inverse degree `d` the pairing costs
`Λ^(-2) θ₀^(-d) √Λ = Λ^((d-3)/2) r^(-d)`.
-/

open Set MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere)
open CapTransfer (monomial monomial_components)
open GeometricRows
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open TransportCap (SliceFrame)

/-! ### Multilinear forms on one vector -/

/-- An expansion without entries holds for every type of entries. -/
theorem expands_retype {X ℓ ℓ' : Type*} {N : NormalPairs X} {val : ℓ → X → ℝ} (val' : ℓ' → X → ℝ)
    {d : ℤ} {f : X → ℝ} (h : Expands N val [] d f) : Expands N val' [] d f := by
  obtain ⟨L,h₁,h₂⟩ := h
  refine ⟨L.map fun t => ⟨t.coeff,t.scalars,t.vectors,t.a,t.b,[]⟩,fun t ht => ?_,fun x => ?_⟩
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    exact ⟨.nil,(h₁ u hu).2⟩
  · rw [h₂ x,List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    have h₃ : t.entries = [] := List.forall₂_nil_right_iff.mp (h₁ t ht).1
    change t.eval N val x = Term.eval N val' ⟨t.coeff,t.scalars,t.vectors,t.a,t.b,[]⟩ x
    rw [Term.eval,Term.eval,h₃,List.map_nil,List.map_nil]

theorem expands_prod {X ℓ : Type*} {N : NormalPairs X} {val : ℓ → X → ℝ} {d : ℤ} {r : ℕ}
    {F : Fin r → X → ℝ} (h : ∀ n, Expands N val [] d (F n)) :
    Expands N val [] (r * d) fun x => ∏ n, F n x := by
  induction r with
  | zero => exact ((Expands.const 1).le (by simp)).congr fun x => Fin.prod_univ_zero _
  | succ r ih =>
    exact (((h 0).mul (ih fun n => h n.succ)).le (le_of_eq (by push_cast; ring))).congr
      fun x => Fin.prod_univ_succ _

/-- The value of a multilinear form on one vector, in the components of the form. -/
theorem expands_form {r : ℕ} {d : ℤ} {X : PairPoint → Space} (T : PairPoint → Space [×r]→L[ℝ] ℝ)
    (hX : VecEx [] d X) :
    Expands normals (fun (I : Fin r → Fin 3) x => T x fun n => x.frame (I n)) [univ] (r * d)
      fun x => T x fun _ => X x := by
  classical
  refine ((Expands.sum Finset.univ fun (I : Fin r → Fin 3) _ => (expands_prod fun n =>
    expands_retype _ (hX (I n))).mul (Expands.entry I (mem_univ I))).le (add_zero _).le).congr
      fun x => ?_
  have h : (fun _ : Fin r => X x) = fun _ => ∑ i, x.coord (X x) i • x.frame i :=
    funext fun _ => x.coord_sum _
  refine (congrArg (T x) h).trans (((T x).map_sum fun _ i => x.coord (X x) i • x.frame i).trans ?_)
  exact Finset.sum_congr rfl fun I _ => (T x).map_smul_univ _ _

/-! ### The expansions of the rows -/

/-- The components of a differentiated coefficient at one of the two angles. -/
def slopeValue (Z : SlopeArray) (m : Fin 2) (I : Fin Z.rank → Fin 3) (x : PairPoint) : ℝ :=
  x.G.slopeTensor Z x.q (x.angle m) fun n => x.frame (I n)

/-- A factor without coefficients times the value of a differentiated coefficient on one of the
vectors `U, V`. -/
theorem slope_expansion (Z : SlopeArray) (m : Fin 2) {p : PairPoint → ℝ} {X : PairPoint → Space}
    {d d' : ℤ} (hp : Ex [] d' p) (hX : VecEx [] (-1) X) (hd : d' - Z.rank ≤ d) {f : PairPoint → ℝ}
    (hf : ∀ x, f x = p x * x.G.slopeTensor Z x.q (x.angle m) fun _ => X x) :
    Expands normals (slopeValue Z m) [univ] d f :=
  (((expands_retype (slopeValue Z m) hp).mul
    (expands_form (fun x => x.G.slopeTensor Z x.q (x.angle m)) hX)).le (by linarith)).congr hf

/-- The differentiated coefficients of the five rows. -/
def slopeArrays : Fin 5 → SlopeArray := ![.Ntau,.dPtau,.nablaChi,.nablaXi,.dPk]

/-- The angles of the differentiated coefficients. -/
def slopeCap : Fin 5 → Fin 2 := ![0,0,1,1,1]

/-- The inverse degrees of the five rows. -/
def slopeDegree : Fin 5 → ℤ := ![2,3,3,2,1]

theorem slopeRow_expansion (i : Fin 5) :
    Expands normals (slopeValue (slopeArrays i) (slopeCap i)) [univ] (slopeDegree i)
      fun x => slopeRow x.G.phase x.q x.θ x.θ' i := by
  have hv (x : PairPoint) := x.G.slope_values x.mem x.θ x.θ'
  fin_cases i
  · exact slope_expansion .Ntau 0 ex_q_inv vec_V (by norm_num [SlopeArray.rank,slopeDegree])
      fun x => (div_eq_mul_inv _ _).trans (mul_comm _ _)
  · refine slope_expansion .dPtau 0 (ex_s.mul (ex_h_inv.mul ex_q_inv)).neg vec_V
      (by norm_num [SlopeArray.rank,slopeDegree]) fun x => ?_
    refine Eq.trans ?_ (congrArg (-(x.sv * (x.hv⁻¹ * x.qv⁻¹)) * ·) (hv x).1)
    change -(x.sv * _ / (x.hv * x.qv)) = _
    rw [div_eq_mul_inv,mul_inv]
    ring
  · refine slope_expansion .nablaChi 1 (ex_h_inv.mul (ex_q_inv.mul ex_q_inv)).neg vec_U
      (by norm_num [SlopeArray.rank,slopeDegree]) fun x => ?_
    rw [show x.angle 1 = x.θ' from rfl,PairPoint.Uv,← (hv x).2.1]
    change -(_ / (x.hv * x.qv ^ 2)) = -(x.hv⁻¹ * (x.qv⁻¹ * x.qv⁻¹)) * _
    rw [div_eq_mul_inv,mul_inv,pow_two,mul_inv]
    ring
  · refine slope_expansion .nablaXi 1 ((ex_h_inv.mul ex_q_inv).smul 2) vec_U
      (by norm_num [SlopeArray.rank,slopeDegree]) fun x => ?_
    rw [show x.angle 1 = x.θ' from rfl,PairPoint.Uv,← (hv x).2.2]
    change 2 * _ / (x.hv * x.qv) = 2 * (x.hv⁻¹ * x.qv⁻¹) * _
    rw [div_eq_mul_inv,mul_inv]
    ring
  · exact slope_expansion .dPk 1 ex_h_inv vec_U (by norm_num [SlopeArray.rank,slopeDegree])
      fun x => (div_eq_mul_inv _ _).trans (mul_comm _ _)

/-! ### The pairing of a row -/

section Pairing

variable {S Kg : ℝ} {G : ChartedSlab S Kg} {κ : GeometryConstants}

/-- The pairing of `ff'` times one term with an entry of a differentiated coefficient. -/
theorem GeometryPair.slope_term (P : GeometryPair κ G) (e : SliceFrame G.slab) (Z : SlopeArray)
    (m : Fin 2) {a : ℝ} (ha : 0 ≤ a)
    (h : G.own (P.B m) 2 (G.slopeSize Z) ≤ ENNReal.ofReal (a * P.symbol.η))
    (t : Term (Fin Z.rank → Fin 3)) {I : Fin Z.rank → Fin 3} (ht : t.entries = [I])
    {B : Event → Sphere → Sphere → ℝ}
    (hB : ∀ (q : Event) (hq : q.1 ∈ Icc 0 S) (θ : Sphere) (hθ : θ ∈ P.B 0) (θ' : Sphere)
      (hθ' : θ' ∈ P.B 1), B q θ θ' = P.symbol.f q θ * P.symbol.f q θ' *
        t.eval normals (slopeValue Z m) (P.point e hq hθ hθ')) :
    Integrable (fun p : Event × (Space × Space) =>
      pairWeight (P.η 0) (P.η 1) P.spectral.v p.2 * rowSymbol B p.1 p.2) (G.dV.prod volume) ∧
    ‖P.pairing G.dV (rowSymbol B)‖ ≤ termConstant κ t * (P.spectral.Λ ^ (-2:ℤ) *
      P.gap ^ (-t.degree) * (P.E * (κ.lift a * (P.symbol.η * √P.spectral.Λ)))) := by
  have hc : 0 ≤ κ.lift a * (P.symbol.η * √P.spectral.Λ) :=
    mul_nonneg (κ.lift_nonneg ha) (mul_nonneg P.symbol.η_mem.1.le (Real.sqrt_nonneg _))
  have hB' (q : Event) (hq : q.1 ∈ Icc 0 S) (θ : Sphere) (hθ : θ ∈ P.B 0) (θ' : Sphere)
      (hθ' : θ' ∈ P.B 1) : (B q θ θ' : ℂ) = t.coeff *
        (monomial e t.monomial q θ θ' (fun n => (t.vectors.get n).2) : ℂ) *
          ((P.symbol.f q θ : ℂ) * (P.symbol.f q θ' : ℂ) *
            (slopeValue Z m I (P.point e hq hθ hθ') : ℂ)) := by
    have a₁ : monomial e t.monomial q θ θ' (fun n => (t.vectors.get n).2) =
        t.monomial.value (fun u v => ∑ i, u i * v i) (fun u => u)
          (normals.n (P.point e hq hθ hθ')) (normals.n' (P.point e hq hθ hθ'))
            fun n => (t.vectors.get n).2 := monomial_components e t.monomial hq θ θ' _
    rw [a₁,hB q hq θ hθ θ' hθ',t.eval_monomial normals (slopeValue Z m) (P.point e hq hθ hθ'),ht,
      List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    push_cast
    ring
  fin_cases m
  · have key := P.placed_pairing e t (P.slope_placed e 0 Z h) (P.scalar_placed e 1) hc zero_le_one
      (i := I) (j := fun n => n.elim0) (B := B) fun q hq θ hθ θ' hθ' => by
        rw [P.slopePlaced_apply,P.scalarPlaced_apply,hB' q hq θ hθ θ' hθ']
        change _ = _ * (((P.symbol.f q θ * slopeValue Z 0 I (P.point e hq hθ hθ') : ℝ) : ℂ) * _)
        push_cast
        ring
    rwa [mul_one] at key
  · have key := P.placed_pairing e t (P.scalar_placed e 0) (P.slope_placed e 1 Z h) zero_le_one hc
      (i := fun n => n.elim0) (j := I) (B := B) fun q hq θ hθ θ' hθ' => by
        rw [P.slopePlaced_apply,P.scalarPlaced_apply,hB' q hq θ hθ θ' hθ']
        change _ = _ * (_ * ((P.symbol.f q θ' * slopeValue Z 1 I (P.point e hq hθ hθ') : ℝ) : ℂ))
        push_cast
        ring
    rwa [one_mul] at key

end Pairing

/-- The pairing of `ff'` times a function with a finite expansion in one differentiated
coefficient. The constant is fixed before the slab and the cap pair. -/
theorem slope_pairing (κ : GeometryConstants) (Z : SlopeArray) (m : Fin 2) {d : ℤ}
    {f : PairPoint → ℝ} (hf : Expands normals (slopeValue Z m) [univ] d f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S Kg : ℝ} {G : ChartedSlab S Kg} (P : GeometryPair κ G)
      (e : SliceFrame G.slab) {a : ℝ}, 0 ≤ a →
      G.own (P.B m) 2 (G.slopeSize Z) ≤ ENNReal.ofReal (a * P.symbol.η) →
      ∀ {B : Event → Sphere → Sphere → ℝ}, (∀ (q : Event) (hq : q.1 ∈ Icc 0 S) (θ : Sphere)
        (hθ : θ ∈ P.B 0) (θ' : Sphere) (hθ' : θ' ∈ P.B 1), B q θ θ' =
          P.symbol.f q θ * P.symbol.f q θ' * f (P.point e hq hθ hθ')) →
      Integrable (fun p : Event × (Space × Space) =>
        pairWeight (P.η 0) (P.η 1) P.spectral.v p.2 * rowSymbol B p.1 p.2) (G.dV.prod volume) ∧
      ‖P.pairing G.dV (rowSymbol B)‖ ≤ C * (P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-d) *
        (P.E * (κ.lift a * (P.symbol.η * √P.spectral.Λ)))) := by
  classical
  obtain ⟨L,h₁,h₂⟩ := hf
  refine ⟨GeometryPair.sumConstant κ d L,GeometryPair.sumConstant_nonneg κ d L,
    fun {S Kg G} P e {a} ha h {B} hB => ?_⟩
  have hc : 0 ≤ κ.lift a * (P.symbol.η * √P.spectral.Λ) :=
    mul_nonneg (κ.lift_nonneg ha) (mul_nonneg P.symbol.η_mem.1.le (Real.sqrt_nonneg _))
  let F (t : Term (Fin Z.rank → Fin 3)) (q : Event) (θ θ' : Sphere) : ℝ :=
    if hq : q.1 ∈ Icc 0 S ∧ θ ∈ P.B 0 ∧ θ' ∈ P.B 1 then P.symbol.f q θ * P.symbol.f q θ' *
      t.eval normals (slopeValue Z m) (P.point e hq.1 hq.2.1 hq.2.2) else 0
  have hF (t : Term (Fin Z.rank → Fin 3)) (q : Event) (hq : q.1 ∈ Icc 0 S) (θ : Sphere)
      (hθ : θ ∈ P.B 0) (θ' : Sphere) (hθ' : θ' ∈ P.B 1) : F t q θ θ' =
        P.symbol.f q θ * P.symbol.f q θ' *
          t.eval normals (slopeValue Z m) (P.point e hq hθ hθ') :=
    dif_pos (⟨hq,hθ,hθ'⟩ : q.1 ∈ Icc 0 S ∧ θ ∈ P.B 0 ∧ θ' ∈ P.B 1)
  have h₃ := P.sum_pairing (d := d) (mul_nonneg P.E_nonneg hc) L F (fun t ht => (h₁ t ht).2)
    fun t ht => by
      obtain ⟨I,u,-,a₁,a₂⟩ := List.forall₂_cons_right_iff.mp (h₁ t ht).1
      rw [List.forall₂_nil_right_iff.mp a₁] at a₂
      exact P.slope_term e Z m ha h t a₂ (hF t)
  have hs (q : Event) (hq : q.1 ∈ Icc 0 S) (z : Space × Space)
      (hz : z ∈ P.annularCap 0 ×ˢ P.annularCap 1) :
      rowSymbol (fun q θ θ' => (L.map fun t => F t q θ θ').sum) q z = rowSymbol B q z := by
    have a₁ := congrArg List.sum (List.map_congr_left (l := L) fun t _ =>
      hF t q hq _ hz.1.2 _ hz.2.2)
    rw [rowSymbol,rowSymbol,hB q hq _ hz.1.2 _ hz.2.2,h₂,a₁,List.sum_map_mul_left]
  have h₄ := GeometryPair.symbol_congr hs h₃.1
  exact ⟨h₄.1,(congrArg norm h₄.2).trans_le h₃.2⟩

/-! ### The bounds of the rows -/

section Costs

variable {S Kg : ℝ} {G : ChartedSlab S Kg} {κ : PairConstants}

/-- The bounds of the five rows, without the factor `CE`. -/
def ScalarPair.slopeCost (P : ScalarPair κ G) : Fin 5 → ℝ :=
  ![P.spectral.Λ ^ (-1/2 : ℝ) * P.r ^ (-2:ℤ),P.r ^ (-3:ℤ),P.r ^ (-3:ℤ),
    P.spectral.Λ ^ (-1/2 : ℝ) * P.r ^ (-2:ℤ),P.spectral.Λ ^ (-1 : ℝ) * P.r ^ (-1:ℤ)]

theorem ScalarPair.slope_cost (P : ScalarPair κ G) (i : Fin 5) :
    P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-slopeDegree i) * √P.spectral.Λ = P.slopeCost i := by
  have h₂ : P.spectral.Λ ^ (1/2 - 2 + ((2:ℤ) : ℝ) / 2 : ℝ) = P.spectral.Λ ^ (-1/2 : ℝ) := by
    norm_num
  have h₃ : P.spectral.Λ ^ (1/2 - 2 + ((3:ℤ) : ℝ) / 2 : ℝ) = 1 := by
    rw [show (1/2 - 2 + ((3:ℤ) : ℝ) / 2 : ℝ) = 0 by norm_num,Real.rpow_zero]
  have h₁ : P.spectral.Λ ^ (1/2 - 2 + ((1:ℤ) : ℝ) / 2 : ℝ) = P.spectral.Λ ^ (-1 : ℝ) := by
    norm_num
  rw [Real.sqrt_eq_rpow,P.degree_cost]
  fin_cases i
  · exact congrArg (· * P.r ^ (-2:ℤ)) h₂
  · exact (congrArg (· * P.r ^ (-3:ℤ)) h₃).trans (one_mul _)
  · exact (congrArg (· * P.r ^ (-3:ℤ)) h₃).trans (one_mul _)
  · exact congrArg (· * P.r ^ (-2:ℤ)) h₂
  · exact congrArg (· * P.r ^ (-1:ℤ)) h₁

end Costs

/-- **Lemma `st:fd144-1:tensor-rows`.** The pairings of the five rows with a derivative of a
coefficient, multiplied by `ff'/(λλ')`, under the additional bound `Cl η` of the own `L²` norm of
`∇_P(d_P log b)` on each cap. The constant is fixed before the slab and the cap pair. -/
theorem tensor_rows (κ : GeometryConstants) (Cl : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {S Kg : ℝ} {G : ChartedSlab S Kg} (P : GeometryPair κ G),
      (∀ m, G.own (P.B m) 2 (fun q θ => PrefixData.slopeScreen G.phase θ q) ≤
        ENNReal.ofReal (Cl * P.symbol.η)) →
      ∀ i : Fin 5, ‖P.pairing G.dV (slopeSymbol G.phase P.symbol.f P.symbol.f i)‖ ≤
        C * P.E * P.slopeCost i := by
  choose C hC h using fun i : Fin 5 =>
    slope_pairing κ (slopeArrays i) (slopeCap i) (slopeRow_expansion i)
  let a : ℝ := |(κ.K₁ + |Cl|)|
  have ha : 0 ≤ κ.lift a := κ.lift_nonneg (abs_nonneg _)
  refine ⟨(∑ i, C i) * κ.lift a,mul_nonneg (Finset.sum_nonneg fun i _ => hC i) ha,
    fun {S Kg G} P hP i => ?_⟩
  have hη := P.symbol.η_mem
  have hE := P.E_nonneg
  have h₁ : C i ≤ ∑ i, C i := Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ i)
  have h₂ := (h i P P.frame (abs_nonneg (κ.K₁ + |Cl|))
    ((P.slope_own (slopeCap i) (hP _) (slopeArrays i)).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self _) hη.1.le)))
    (B := fun q θ θ' => P.symbol.f q θ * P.symbol.f q θ' * slopeRow G.phase q θ θ' i)
      fun q hq θ hθ θ' hθ' => rfl).2
  have h₃ := P.toScalarPair.slope_cost i
  have h₄ : 0 ≤ P.slopeCost i := by
    rw [← h₃]
    exact mul_nonneg (mul_nonneg (zpow_nonneg (ScalarPair.Λ_pos _).le _)
      (zpow_nonneg P.gap_pos.le _)) (Real.sqrt_nonneg _)
  refine h₂.trans ?_
  calc _ = C i * κ.lift a * P.E * (P.symbol.η * (P.spectral.Λ ^ (-2:ℤ) *
        P.gap ^ (-slopeDegree i) * √P.spectral.Λ)) := by ring
    _ = C i * κ.lift a * P.E * (P.symbol.η * P.slopeCost i) := by rw [h₃]
    _ ≤ (∑ i, C i) * κ.lift a * P.E * (1 * P.slopeCost i) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ ha) hE)
          (mul_le_mul_of_nonneg_right (hη.2.trans (by norm_num)) h₄) (mul_nonneg hη.1.le h₄)
            (mul_nonneg (mul_nonneg ((hC i).trans h₁) ha) hE)
    _ = _ := by rw [one_mul]

end Curvature.Aggregation.CapInputs
