import Curvature.Aggregation.AngularSlots.Products
import Curvature.Aggregation.CapTransfer.Transfer
import Curvature.Aggregation.GeometricRows.Compact
import Curvature.Aggregation.GeometricRows.Expansion

/-!
# The pairing of one term of an expansion

For Lemmas `st:fd144-1:scalar-rows`, `st:fd144-1:tensor-rows` and `st:fd144-1:geometry-rows`. A term
of inverse degree `d` is a normal monomial with fixed frame indices times one component of an array
at the first angle, one component of an array at the second angle and one component of an outside
array. Its symbol, divided by `λλ'`, is separated with a contraction of one summand. Hence, by Lemma
`st:fd144-1:separate`, the pairing is absolutely convergent and at most `C Λ⁻² θ₀^(-d) E L`, if the
products of the caps are at most `D_m D_n E L`. A finite sum of terms with inverse degrees at most
`d` satisfies the same bound, since `θ₀ ≤ 2`.
-/

open Filter Set MeasureTheory
open scoped ENNReal NNReal
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere)
open Angular.Assembled (degreeWeight)
open CapTransfer (Contraction monomial separatedSymbol transferConstant)
open GeometricRows (Term rowSymbol)
open Initial.Differentiate (unit)
open Optical
open Optical.NormalData (Event)
open TransportCap (SliceFrame)

/-! ### One term -/

/-- The contraction with a single product of components. -/
def componentProduct {o : ℕ} {a b c : Type*} (r : ℂ) (J : Fin o → Fin 3) (i : a) (j : b) (k : c) :
    Contraction o a b c where
  terms := Unit
  coeff _ := r
  slot _ := J
  first _ := i
  second _ := j
  third _ := k

theorem componentProduct_value {o : ℕ} {a b c : Type*} (r : ℂ) (J : Fin o → Fin 3) (i : a) (j : b)
    (k : c) (T : (Fin o → Fin 3) → ℝ) (x : EuclideanSpace ℂ a) (y : EuclideanSpace ℂ b)
    (z : EuclideanSpace ℂ c) :
    (componentProduct r J i j k).value T x y z = r * (T J : ℂ) * (x i * y j * z k) := by
  change ∑ _ : Unit, _ = _
  rw [Fintype.sum_unique]
  rfl

/-- The constant of a term for the transfer to two caps. It is determined by the constants of the
datum and the term. -/
def termConstant (κ : GeometryConstants) {ℓ : Type*} (t : Term ℓ) : ℝ :=
  |t.coeff| * κ.C ^ 2 * (t.monomial.bound κ.K * degreeWeight ^ 2)

theorem transfer_component (κ : GeometryConstants) {ℓ : Type*} (t : Term ℓ) {a b c : Type*}
    (J : Fin t.vectors.length → Fin 3) (i : a) (j : b) (k : c) :
    transferConstant κ t.monomial (componentProduct (t.coeff : ℂ) J i j k) = termConstant κ t := by
  have h : (componentProduct (t.coeff : ℂ) J i j k).size = |t.coeff| := by
    change ∑ _ : Unit, ‖(t.coeff : ℂ)‖ = _
    rw [Fintype.sum_unique,Complex.norm_real,Real.norm_eq_abs]
  rw [transferConstant,h,termConstant]

theorem termConstant_nonneg (κ : GeometryConstants) {ℓ : Type*} (t : Term ℓ) :
    0 ≤ termConstant κ t := by
  rw [← transfer_component κ t (fun _ => 0) () () ()]
  exact CapTransfer.transferConstant_nonneg _ _ _

variable {S Kg : ℝ} {G : ChartedSlab S Kg} {κ : GeometryConstants} (P : GeometryPair κ G)

namespace GeometryPair

theorem E_nonneg : 0 ≤ P.E :=
  mul_nonneg (sq_nonneg _) (mul_nonneg (P.γ_nonneg 0) (P.γ_nonneg 1))

/-- A frequency pair with a nonzero weight lies in the closed annular caps. -/
theorem weight_caps {z : Space × Space} (hz : pairWeight (P.η 0) (P.η 1) P.spectral.v z ≠ 0) :
    z ∈ P.annularCap 0 ×ˢ P.annularCap 1 := by
  by_contra h
  exact hz (P.weight_off h)

variable {P} in
/-- Two symbols which agree on the slab for the angles of the two caps have the same integrability
and the same pairing. -/
theorem symbol_congr {B B' : Event → Space × Space → ℂ}
    (h : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ z ∈ P.annularCap 0 ×ˢ P.annularCap 1, B q z = B' q z)
    (hB : Integrable (fun p : Event × (Space × Space) =>
      pairWeight (P.η 0) (P.η 1) P.spectral.v p.2 * B p.1 p.2) (G.dV.prod volume)) :
    Integrable (fun p : Event × (Space × Space) =>
      pairWeight (P.η 0) (P.η 1) P.spectral.v p.2 * B' p.1 p.2) (G.dV.prod volume) ∧
      P.pairing G.dV B' = P.pairing G.dV B := by
  haveI := G.physical_measures.1
  constructor
  · refine hB.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae G.dV_mem] with p hp
    by_cases hz : pairWeight (P.η 0) (P.η 1) P.spectral.v p.2 = 0
    · rw [hz,zero_mul,zero_mul]
    · rw [h p.1 hp p.2 (P.weight_caps hz)]
  · exact pairing_congr (G.dV_mem.mono fun q hq z hz => (h q hq z (P.weight_caps hz)).symm)

variable (e : SliceFrame G.slab) {ℓ : Type*} (t : Term ℓ) {r₀ r₁ r₂ : ℕ}
    {Y : Event → Sphere → Slots r₀} {Y' : Event → Sphere → Slots r₁} {O : Event → Slots r₂}

/-- The pairing of one term: a normal monomial with fixed indices times one component of each of
the three arrays. The array at the second angle is real. -/
theorem term_pairing {B : Event → Sphere → Sphere → ℝ} {i : Fin r₀ → Fin 3} {j : Fin r₁ → Fin 3}
    {k : Fin r₂ → Fin 3}
    (hB : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ ∈ P.B 0, ∀ θ' ∈ P.B 1, (B q θ θ' : ℂ) =
      t.coeff * (monomial e t.monomial q θ θ' (fun n => (t.vectors.get n).2) : ℂ) *
        (Y q θ i * Y' q θ' j * O q k))
    (hY : JointBorel S Y) (hY' : JointBorel S Y') (hO : Measurable ((Icc 0 S ×ˢ univ).restrict O))
    (hr : ∀ q θ n, (Y' q θ n).im = 0) {M : ℝ≥0}
    (hM : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ ∈ P.B 0, ∀ θ' ∈ P.B 1,
      ‖Y q θ‖ₑ * ‖Y' q θ'‖ₑ * ‖O q‖ₑ ≤ P.ball.indicator (fun _ => (M : ℝ≥0∞)) q.2)
    {L : ℝ} (hL : 0 ≤ L)
    (hcap : ∀ m n : ℕ, ∫⁻ q, ‖P.A 0 e 1 m Y q‖ₑ * ‖P.A 1 e 1 n Y' q‖ₑ * ‖O q‖ₑ ∂G.dV ≤
      ENNReal.ofReal (P.D m * P.D n * P.E * L)) :
    Integrable (fun p : Event × (Space × Space) =>
      pairWeight (P.η 0) (P.η 1) P.spectral.v p.2 * rowSymbol B p.1 p.2) (G.dV.prod volume) ∧
    ‖P.pairing G.dV (rowSymbol B)‖ ≤
      termConstant κ t * (P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-t.degree) * (P.E * L)) := by
  have hi : (1:ℤ) ∈ Icc (0:ℤ) 2 := ⟨by norm_num,by norm_num⟩
  let J (n : Fin t.vectors.length) : Fin 3 := (t.vectors.get n).2
  have h := CapTransfer.separate_slab P e t.monomial (componentProduct (t.coeff : ℂ) J i j k)
    hi hi (hY.on_cap P.toScalarPair 0) (hY'.on_cap P.toScalarPair 1) hO
    (P.compact_product (M := fun q z => ‖Y q (unit z.1)‖ₑ * ‖Y' q (unit z.2)‖ₑ * ‖O q‖ₑ)
      fun q hq z hz => hM q hq _ hz.1.2 _ hz.2.2).1.ne hL fun m n => by
        rw [CapTransfer.conj_real hr]
        exact hcap m n
  have hs (q : Event) (hq : q.1 ∈ Icc 0 S) (z : Space × Space)
      (hz : z ∈ P.annularCap 0 ×ˢ P.annularCap 1) :
      separatedSymbol e t.monomial (componentProduct (t.coeff : ℂ) J i j k) 1 1 Y Y' O q z =
        rowSymbol B q z := by
    have h₁ : (componentProduct (t.coeff : ℂ) J i j k).value
        (monomial e t.monomial q (unit z.1) (unit z.2)) (Y q (unit z.1)) (Y' q (unit z.2)) (O q) =
          (B q (unit z.1) (unit z.2) : ℂ) :=
      (componentProduct_value _ _ _ _ _ _ _ _ _).trans (hB q hq _ hz.1.2 _ hz.2.2).symm
    rw [separatedSymbol,h₁,rowSymbol,← Complex.ofReal_mul,zpow_neg_one,zpow_neg_one,← mul_inv,
      div_eq_inv_mul]
  have h₂ := symbol_congr hs h.1
  refine ⟨h₂.1,(congrArg norm h₂.2).trans_le (h.2.trans_eq ?_)⟩
  rw [transfer_component,← CapTransfer.power_neg,t.monomial_power]
  norm_num

/-! ### Finite sums of terms -/

/-- The constant of a finite sum of terms, estimated with the inverse degree `d`. -/
def sumConstant (κ : GeometryConstants) {ℓ : Type*} (d : ℤ) (L : List (Term ℓ)) : ℝ :=
  (L.map fun t => termConstant κ t * 2 ^ (d - t.degree).toNat).sum

theorem sumConstant_nonneg (κ : GeometryConstants) {ℓ : Type*} (d : ℤ) (L : List (Term ℓ)) :
    0 ≤ sumConstant κ d L := by
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨t,-,rfl⟩ := List.mem_map.mp hx
  exact mul_nonneg (termConstant_nonneg κ t) (pow_nonneg zero_le_two _)

/-- A smaller inverse degree is estimated by a larger one, since `θ₀ ≤ 2`. -/
theorem gap_degree {d d' : ℤ} (h : d' ≤ d) :
    P.gap ^ (-d') ≤ 2 ^ (d - d').toNat * P.gap ^ (-d) := by
  have hg := P.gap_pos
  have h₁ : P.gap ^ (-d') = P.gap ^ (d - d').toNat * P.gap ^ (-d) := by
    rw [← zpow_natCast,← zpow_add₀ hg.ne',Int.toNat_of_nonneg (sub_nonneg.mpr h)]
    congr 1
    ring
  rw [h₁]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg.le P.gap_le _) (zpow_nonneg hg.le _)

/-- A finite sum of symbols with the bounds of its terms. -/
theorem sum_pairing {d : ℤ} {R : ℝ} (hR : 0 ≤ R) (L : List (Term ℓ))
    (F : Term ℓ → Event → Sphere → Sphere → ℝ) (hd : ∀ t ∈ L, t.degree ≤ d)
    (h : ∀ t ∈ L, Integrable (fun p : Event × (Space × Space) =>
        pairWeight (P.η 0) (P.η 1) P.spectral.v p.2 * rowSymbol (F t) p.1 p.2)
          (G.dV.prod volume) ∧
      ‖P.pairing G.dV (rowSymbol (F t))‖ ≤
        termConstant κ t * (P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-t.degree) * R)) :
    Integrable (fun p : Event × (Space × Space) => pairWeight (P.η 0) (P.η 1) P.spectral.v p.2 *
      rowSymbol (fun q θ θ' => (L.map fun t => F t q θ θ').sum) p.1 p.2) (G.dV.prod volume) ∧
    ‖P.pairing G.dV (rowSymbol fun q θ θ' => (L.map fun t => F t q θ θ').sum)‖ ≤
      sumConstant κ d L * (P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-d) * R) := by
  haveI := G.physical_measures.1
  induction L with
  | nil =>
    have h₀ (q : Event) (z : Space × Space) :
        rowSymbol (fun q θ θ' => (([] : List (Term ℓ)).map fun t => F t q θ θ').sum) q z = 0 := by
      rw [rowSymbol,List.map_nil,List.sum_nil,zero_div,Complex.ofReal_zero]
    constructor
    · refine (integrable_zero _ _ _).congr (.of_forall fun p => ?_)
      change (0:ℂ) = _ * _
      rw [h₀,mul_zero]
    · have h₁ : P.pairing G.dV (rowSymbol fun q θ θ' =>
          (([] : List (Term ℓ)).map fun t => F t q θ θ').sum) = 0 := by
        have h₂ := pairing_smul (P := G.phase) (η := P.η 0) (η' := P.η 1) (v := P.spectral.v)
          (μ := G.dV) (B := fun _ _ => 0) 0
        refine Eq.trans (congrArg (P.pairing G.dV) (funext fun q => funext fun z => ?_))
          (h₂.trans (zero_mul _))
        rw [h₀,mul_zero]
      rw [h₁,norm_zero,sumConstant,List.map_nil,List.sum_nil,zero_mul]
  | cons t L ih =>
    have h₁ := h t List.mem_cons_self
    have h₂ := ih (fun u hu => hd u (List.mem_cons_of_mem _ hu))
      fun u hu => h u (List.mem_cons_of_mem _ hu)
    have h₃ (q : Event) (z : Space × Space) :
        rowSymbol (fun q θ θ' => ((t :: L).map fun t => F t q θ θ').sum) q z =
          rowSymbol (F t) q z +
            rowSymbol (fun q θ θ' => (L.map fun t => F t q θ θ').sum) q z := by
      simp only [rowSymbol,List.map_cons,List.sum_cons]
      rw [← Complex.ofReal_add,add_div]
    have h₄ : P.pairing G.dV (rowSymbol fun q θ θ' =>
        ((t :: L).map fun t => F t q θ θ').sum) = P.pairing G.dV (rowSymbol (F t)) +
          P.pairing G.dV (rowSymbol fun q θ θ' => (L.map fun t => F t q θ θ').sum) :=
      (congrArg (P.pairing G.dV) (funext fun q => funext fun z => h₃ q z)).trans
        (pairing_add G.dV_mem h₁.1 h₂.1)
    constructor
    · refine (h₁.1.add h₂.1).congr (.of_forall fun p => ?_)
      exact (mul_add _ _ _).symm.trans (congrArg _ (h₃ p.1 p.2).symm)
    · rw [h₄,sumConstant,List.map_cons,List.sum_cons,add_mul]
      refine (norm_add_le _ _).trans (add_le_add (h₁.2.trans ?_) h₂.2)
      rw [mul_assoc (termConstant κ t)]
      refine mul_le_mul_of_nonneg_left ?_ (termConstant_nonneg κ t)
      have h₅ := P.gap_degree (hd t List.mem_cons_self)
      have h₆ : 0 ≤ P.spectral.Λ ^ (-2:ℤ) := zpow_nonneg (ScalarPair.Λ_pos _).le _
      calc _ ≤ P.spectral.Λ ^ (-2:ℤ) * (2 ^ (d - t.degree).toNat * P.gap ^ (-d)) * R := by gcongr
        _ = _ := by ring

end GeometryPair

end Curvature.Aggregation.CapInputs
