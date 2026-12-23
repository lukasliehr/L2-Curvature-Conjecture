import Curvature.Aggregation.CoefficientBounds.EntrySlots
import Curvature.Aggregation.CompactNormal.Quotients

/-!
# Rows for the spacetime volume and for the volumes of the slices

For Lemmas `st:fd140-2:compact-estimates` and `st:fd137-2:basic-rows`. The transfer Lemma
`st:fd144-1:separate` holds for the volume `dV` and for the volume `dμ_t` of every slice `Σ_t` with
`t ∈ [0,S]`. For such a measure `μ` a symbol over `λλ'` which is a contraction of a normal monomial
with one array at each angle and one outside array is absolutely integrable, and its pairing is at
most `C Λ⁻² θ₀^(-d) E L` if the products of the caps are at most `D_m D_n E L` in `L¹(μ)`. The same
holds for finite sums of terms and for all rows with a finite expansion in the entries of the
coefficients. The constants are fixed before the slab, the measure and the cap pair.
-/

open Filter Set MeasureTheory
open scoped ComplexConjugate ENNReal NNReal
noncomputable section

namespace Curvature.Aggregation.CompactEstimates

open Angular (Space Sphere)
open CapInputs
open CapTransfer (Contraction monomial monomial_components separatedSymbol transferConstant)
open CompactNormal (PairMeasure)
open GeometricRows (Entry Expands PairPoint Term normals rowSymbol)
open Initial.Differentiate (unit)
open Optical.NormalData (Event)
open TransportCap (SliceFrame)

variable {S Kg : ℝ} {G : ChartedSlab S Kg} {κ : GeometryConstants}

/-! ### Bounded pairings -/

/-- The weighted symbol `B/(λλ')` is absolutely integrable for the product of `μ` with the Lebesgue
measures of the two frequencies, and its pairing is at most `R`. -/
def RowPairing (P : GeometryPair κ G) (μ : Measure Event) (B : Event → Sphere → Sphere → ℝ)
    (R : ℝ) : Prop :=
  Integrable (fun p : Event × (Space × Space) =>
    pairWeight (P.η 0) (P.η 1) P.spectral.v p.2 * rowSymbol B p.1 p.2) (μ.prod volume) ∧
  ‖P.pairing μ (rowSymbol B)‖ ≤ R

section Closure

variable {P : GeometryPair κ G} {μ : Measure Event} (hμ : PairMeasure P μ)
    {B B' : Event → Sphere → Sphere → ℝ} {R R' : ℝ}

theorem RowPairing.mono (h : RowPairing P μ B R) (hR : R ≤ R') : RowPairing P μ B R' :=
  ⟨h.1,h.2.trans hR⟩

include hμ

/-- Two symbols which agree on the slab for the angles of the two caps have the same integrability
and the same pairing. -/
theorem measure_congr {A A' : Event → Space × Space → ℂ}
    (h : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ z ∈ P.annularCap 0 ×ˢ P.annularCap 1, A q z = A' q z)
    (hA : Integrable (fun p : Event × (Space × Space) =>
      pairWeight (P.η 0) (P.η 1) P.spectral.v p.2 * A p.1 p.2) (μ.prod volume)) :
    Integrable (fun p : Event × (Space × Space) =>
      pairWeight (P.η 0) (P.η 1) P.spectral.v p.2 * A' p.1 p.2) (μ.prod volume) ∧
      P.pairing μ A' = P.pairing μ A := by
  haveI := hμ.finite
  constructor
  · refine hA.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ.mem] with p hp
    by_cases hz : pairWeight (P.η 0) (P.η 1) P.spectral.v p.2 = 0
    · rw [hz,zero_mul,zero_mul]
    · rw [h p.1 hp p.2 (P.weight_caps hz)]
  · exact pairing_congr (hμ.mem.mono fun q hq z hz => (h q hq z (P.weight_caps hz)).symm)

theorem RowPairing.congr (h : RowPairing P μ B R) (hB : ∀ q : Event, q.1 ∈ Icc 0 S →
    ∀ θ ∈ P.B 0, ∀ θ' ∈ P.B 1, B' q θ θ' = B q θ θ') : RowPairing P μ B' R := by
  have h₁ := measure_congr hμ (A := rowSymbol B) (A' := rowSymbol B') (fun q hq z hz => by
    rw [rowSymbol,rowSymbol,hB q hq _ hz.1.2 _ hz.2.2]) h.1
  exact ⟨h₁.1,(congrArg norm h₁.2).trans_le h.2⟩

theorem RowPairing.add (h : RowPairing P μ B R) (h' : RowPairing P μ B' R') :
    RowPairing P μ (fun q θ θ' => B q θ θ' + B' q θ θ') (R + R') := by
  haveI := hμ.finite
  have h₁ (q : Event) (z : Space × Space) : rowSymbol (fun q θ θ' => B q θ θ' + B' q θ θ') q z =
      rowSymbol B q z + rowSymbol B' q z := by
    simp only [rowSymbol]
    rw [← Complex.ofReal_add,add_div]
  constructor
  · refine (h.1.add h'.1).congr (.of_forall fun p => ?_)
    exact (mul_add _ _ _).symm.trans (congrArg _ (h₁ p.1 p.2).symm)
  · have h₂ : P.pairing μ (rowSymbol fun q θ θ' => B q θ θ' + B' q θ θ') =
        P.pairing μ (rowSymbol B) + P.pairing μ (rowSymbol B') :=
      (congrArg (P.pairing μ) (funext fun q => funext fun z => h₁ q z)).trans
        (pairing_add hμ.mem h.1 h'.1)
    rw [h₂]
    exact (norm_add_le _ _).trans (add_le_add h.2 h'.2)

omit hμ in
theorem RowPairing.zero (P : GeometryPair κ G) (μ : Measure Event) :
    RowPairing P μ (fun _ _ _ => 0) 0 := by
  have h₀ (q : Event) (z : Space × Space) : rowSymbol (fun _ _ _ => 0) q z = 0 := by
    rw [rowSymbol,zero_div,Complex.ofReal_zero]
  constructor
  · refine (integrable_zero _ _ _).congr (.of_forall fun p => ?_)
    change (0:ℂ) = _ * _
    rw [h₀,mul_zero]
  · have h₁ := pairing_smul (P := G.phase) (η := P.η 0) (η' := P.η 1) (v := P.spectral.v)
      (μ := μ) (B := fun _ _ => 0) 0
    have h₂ : P.pairing μ (rowSymbol fun _ _ _ => 0) = 0 := by
      refine Eq.trans (congrArg (P.pairing μ) (funext fun q => funext fun z => ?_))
        (h₁.trans (zero_mul _))
      rw [h₀,mul_zero]
    rw [h₂,norm_zero]

end Closure

/-! ### Contractions with a normal monomial -/

section Measure

variable (P : GeometryPair κ G) {μ : Measure Event} (hμ : PairMeasure P μ) (e : SliceFrame G.slab)
    {r₀ r₁ r₂ : ℕ} {Y : Event → Sphere → Slots r₀} {Y' : Event → Sphere → Slots r₁}
    {O : Event → Slots r₂}
include hμ

/-- The pairing of the contraction of a normal monomial with three arrays. The array at the second
angle is real. -/
theorem measure_contraction {o : ℕ} (T : Angular.Assembled.NormalMonomial o)
    (C : Contraction o (Fin r₀ → Fin 3) (Fin r₁ → Fin 3) (Fin r₂ → Fin 3))
    {B : Event → Sphere → Sphere → ℝ}
    (hB : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ ∈ P.B 0, ∀ θ' ∈ P.B 1, (B q θ θ' : ℂ) =
      C.value (monomial e T q θ θ') (Y q θ) (Y' q θ') (O q))
    (hY : JointBorel S Y) (hY' : JointBorel S Y') (hO : Measurable ((Icc 0 S ×ˢ univ).restrict O))
    (hr : ∀ q θ n, (Y' q θ n).im = 0) {M : ℝ≥0}
    (hM : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ ∈ P.B 0, ∀ θ' ∈ P.B 1,
      ‖Y q θ‖ₑ * ‖Y' q θ'‖ₑ * ‖O q‖ₑ ≤ P.ball.indicator (fun _ => (M : ℝ≥0∞)) q.2)
    {L : ℝ} (hL : 0 ≤ L)
    (hcap : ∀ m n : ℕ, ∫⁻ q, ‖P.A 0 e 1 m Y q‖ₑ * ‖P.A 1 e 1 n Y' q‖ₑ * ‖O q‖ₑ ∂μ ≤
      ENNReal.ofReal (P.D m * P.D n * P.E * L)) :
    RowPairing P μ B
      (transferConstant κ T C * (P.spectral.Λ ^ (-2:ℤ) * P.gap ^ T.power * (P.E * L))) := by
  haveI := hμ.finite
  have hi : (1:ℤ) ∈ Icc (0:ℤ) 2 := ⟨by norm_num,by norm_num⟩
  have h := CapTransfer.separate_measure P e T C hμ.mem hi hi (hY.on_cap P.toScalarPair 0)
    (hY'.on_cap P.toScalarPair 1) hO
    (hμ.product M (fun q z => ‖Y q (unit z.1)‖ₑ * ‖Y' q (unit z.2)‖ₑ * ‖O q‖ₑ)
      fun q hq z hz => hM q hq _ hz.1.2 _ hz.2.2).ne hL fun m n => by
        rw [CapTransfer.conj_real hr]
        exact hcap m n
  have hs (q : Event) (hq : q.1 ∈ Icc 0 S) (z : Space × Space)
      (hz : z ∈ P.annularCap 0 ×ˢ P.annularCap 1) :
      separatedSymbol e T C 1 1 Y Y' O q z = rowSymbol B q z := by
    rw [separatedSymbol,← hB q hq _ hz.1.2 _ hz.2.2,rowSymbol,← Complex.ofReal_mul,zpow_neg_one,
      zpow_neg_one,← mul_inv,div_eq_inv_mul]
  have h₂ := measure_congr hμ hs h.1
  refine ⟨h₂.1,(congrArg norm h₂.2).trans_le (h.2.trans_eq ?_)⟩
  norm_num

/-- The pairing of one term: a normal monomial with fixed indices times one component of each of
the three arrays. This is `GeometryPair.term_pairing` for the measure `μ`. -/
theorem measure_term {ℓ : Type*} (t : Term ℓ) {B : Event → Sphere → Sphere → ℝ}
    {i : Fin r₀ → Fin 3} {j : Fin r₁ → Fin 3} {k : Fin r₂ → Fin 3}
    (hB : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ ∈ P.B 0, ∀ θ' ∈ P.B 1, (B q θ θ' : ℂ) =
      t.coeff * (monomial e t.monomial q θ θ' (fun n => (t.vectors.get n).2) : ℂ) *
        (Y q θ i * Y' q θ' j * O q k))
    (hY : JointBorel S Y) (hY' : JointBorel S Y') (hO : Measurable ((Icc 0 S ×ˢ univ).restrict O))
    (hr : ∀ q θ n, (Y' q θ n).im = 0) {M : ℝ≥0}
    (hM : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ ∈ P.B 0, ∀ θ' ∈ P.B 1,
      ‖Y q θ‖ₑ * ‖Y' q θ'‖ₑ * ‖O q‖ₑ ≤ P.ball.indicator (fun _ => (M : ℝ≥0∞)) q.2)
    {L : ℝ} (hL : 0 ≤ L)
    (hcap : ∀ m n : ℕ, ∫⁻ q, ‖P.A 0 e 1 m Y q‖ₑ * ‖P.A 1 e 1 n Y' q‖ₑ * ‖O q‖ₑ ∂μ ≤
      ENNReal.ofReal (P.D m * P.D n * P.E * L)) :
    RowPairing P μ B
      (termConstant κ t * (P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-t.degree) * (P.E * L))) := by
  let J (n : Fin t.vectors.length) : Fin 3 := (t.vectors.get n).2
  have h := measure_contraction P hμ e t.monomial (componentProduct (t.coeff : ℂ) J i j k)
    (fun q hq θ hθ θ' hθ' => (hB q hq θ hθ θ' hθ').trans
      (componentProduct_value _ _ _ _ _ _ _ _ _).symm) hY hY' hO hr hM hL hcap
  rwa [transfer_component,t.monomial_power] at h

/-- A finite sum of symbols with the bounds of its terms. This is `GeometryPair.sum_pairing` for the
measure `μ`. -/
theorem measure_sum {ℓ : Type*} {d : ℤ} {R : ℝ} (hR : 0 ≤ R) (L : List (Term ℓ))
    (F : Term ℓ → Event → Sphere → Sphere → ℝ) (hd : ∀ t ∈ L, t.degree ≤ d)
    (h : ∀ t ∈ L, RowPairing P μ (F t)
      (termConstant κ t * (P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-t.degree) * R))) :
    RowPairing P μ (fun q θ θ' => (L.map fun t => F t q θ θ').sum)
      (GeometryPair.sumConstant κ d L * (P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-d) * R)) := by
  induction L with
  | nil =>
    refine (RowPairing.zero P μ).mono ?_
    rw [GeometryPair.sumConstant,List.map_nil,List.sum_nil,zero_mul]
  | cons t L ih =>
    have h₁ := h t List.mem_cons_self
    have h₂ := ih (fun u hu => hd u (List.mem_cons_of_mem _ hu))
      fun u hu => h u (List.mem_cons_of_mem _ hu)
    have h₃ : GeometryPair.sumConstant κ d (t :: L) =
        termConstant κ t * 2 ^ (d - t.degree).toNat + GeometryPair.sumConstant κ d L := by
      rw [GeometryPair.sumConstant,List.map_cons,List.sum_cons]
      rfl
    refine (h₁.add hμ h₂).mono ?_
    rw [h₃,add_mul]
    refine add_le_add ?_ le_rfl
    rw [mul_assoc (termConstant κ t)]
    refine mul_le_mul_of_nonneg_left ?_ (termConstant_nonneg κ t)
    have h₅ := P.gap_degree (hd t List.mem_cons_self)
    have h₆ : 0 ≤ P.spectral.Λ ^ (-2:ℤ) := zpow_nonneg (ScalarPair.Λ_pos _).le _
    calc _ ≤ P.spectral.Λ ^ (-2:ℤ) * (2 ^ (d - t.degree).toNat * P.gap ^ (-d)) * R := by gcongr
      _ = _ := by ring

omit hμ in
/-- The norm of a product of two caps and of outside coefficients in `L¹(μ)`. For `μ = dV` this is
`ScalarPair.productNorm`. -/
def slotNorm (μ : Measure Event) (T : SlotProduct) : ℝ≥0∞ :=
  ∫⁻ q, ‖P.slotCap e 0 (T.slot 0) q‖ₑ * ‖P.slotCap e 1 (T.slot 1) q‖ₑ *
    ‖G.outsideProduct e q T.outside‖ₑ ∂μ

omit hμ in
theorem slotNorm_volume (T : SlotProduct) : slotNorm P e G.dV T = P.productNorm e T :=
  (P.productNorm_eq e T).symm

/-- The pairing of one term with its coefficients and one of the scalars `f, d_P f, Nf` for each
angle. This is `GeometryPair.entry_pairing` for the measure `μ`. -/
theorem measure_entry (t : Term Entry) {L : List Entry} (hL : ∀ l ∈ L, l ∈ coefficientEntries)
    {s : Fin 2 → ScalarSlot} {I₀ : Fin (s 0).rank → Fin 3} {I₁ : Fin (s 1).rank → Fin 3}
    (ht : t.entries = L ++ [.scalar 0 (s 0) I₀,.scalar 1 (s 1) I₁]) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ n, slotNorm P e μ (entrySlots hL s n) ≤
      ENNReal.ofReal (P.weight (entrySlots hL s n) * R))
    {B : Event → Sphere → Sphere → ℝ}
    (hB : ∀ (q : Event) (hq : q.1 ∈ Icc 0 S) (θ : Sphere) (hθ : θ ∈ P.B 0) (θ' : Sphere)
      (hθ' : θ' ∈ P.B 1), B q θ θ' = t.eval normals Entry.value (P.point e hq hθ hθ')) :
    RowPairing P μ B
      (termConstant κ t * (P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-t.degree) * (P.E * R))) := by
  obtain ⟨J₀,J₁,J₂,hJ⟩ := entries_component hL I₀ I₁
  let T := entrySlots hL s fun _ => 0
  obtain ⟨M₀,h₀⟩ := P.symbol_bounded (T.slot 0)
  obtain ⟨M₁,h₁⟩ := P.symbol_bounded (T.slot 1)
  obtain ⟨M₂,h₂⟩ := P.outside_bounded T.outside
  refine measure_term P hμ e t (Y := (T.slot 0).symbol P.symbol e)
    (Y' := (T.slot 1).symbol P.symbol e) (O := fun q => G.outsideProduct e q T.outside) (i := J₀)
    (j := J₁) (k := J₂) (fun q hq θ hθ θ' hθ' => ?_) ((T.slot 0).symbol_borel P.symbol e)
    ((T.slot 1).symbol_borel P.symbol e) (G.outsideProduct_borel e T.outside)
    (slot_real P.symbol e (T.slot 1)) (M := M₀ * M₁ * M₂)
    (fun q hq θ _ θ' _ => P.product_bounded (h₀ e) (h₁ e) (h₂ e) hq θ θ') hR fun m n => ?_
  · let x := P.point e hq hθ hθ'
    have a₁ : (T.slot 0).symbol P.symbol e q θ J₀ = G.attach e q θ
        (P.symbol.scalarArray e (s 0) q θ) (entryFields 0 L) J₀ := by
      change ((G.phase.b q θ ^ (0:ℤ) : ℝ) : ℂ) * _ = _
      rw [zpow_zero,Complex.ofReal_one,one_mul]
      rfl
    have a₂ : (T.slot 1).symbol P.symbol e q θ' J₁ = G.attach e q θ'
        (P.symbol.scalarArray e (s 1) q θ') (entryFields 1 L) J₁ := by
      change ((G.phase.b q θ' ^ (0:ℤ) : ℝ) : ℂ) * _ = _
      rw [zpow_zero,Complex.ofReal_one,one_mul]
      rfl
    have a₃ : ((T.slot 0).symbol P.symbol e q θ J₀ * (T.slot 1).symbol P.symbol e q θ' J₁ *
        G.outsideProduct e q T.outside J₂ : ℂ) =
          ((t.entries.map fun l => l.value x).prod : ℝ) := by
      rw [a₁,a₂]
      refine (hJ x _ _).trans ?_
      have b₁ : P.symbol.scalarArray e (s 0) q θ I₀ = _ := (Entry.value_arrays x).2.1 0 (s 0) I₀
      have b₂ : P.symbol.scalarArray e (s 1) q θ' I₁ = _ := (Entry.value_arrays x).2.1 1 (s 1) I₁
      rw [b₁,b₂,ht,List.map_append,List.prod_append,List.map_cons,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_cons,List.prod_nil,mul_one]
      push_cast
      ring
    have a₄ : monomial e t.monomial q θ θ' (fun n => (t.vectors.get n).2) =
        t.monomial.value (fun u v => ∑ i, u i * v i) (fun u => u) (normals.n x) (normals.n' x)
          fun n => (t.vectors.get n).2 := monomial_components e t.monomial hq θ θ' _
    rw [a₃,a₄,hB q hq θ hθ θ' hθ',t.eval_monomial normals Entry.value x]
    push_cast
    ring
  · have a₁ := h ![m,n]
    rw [P.weight_product] at a₁
    exact a₁

end Measure

/-- The pairing of a row with a finite expansion of inverse degree `d`, for the volume `dV` and for
the volume of every slice. This is `expansion_pairing` for the measure `μ`. The constant is fixed
before the slab, the measure and the cap pair. -/
theorem measure_expansion (κ : GeometryConstants) {c : List (Set Entry)}
    (hc : ∀ A ∈ c, A ⊆ coefficientEntries) {s : Fin 2 → ScalarSlot} {d : ℤ} {f : PairPoint → ℝ}
    (hf : Expands normals Entry.value (c ++ [scalarEntries 0 (s 0),scalarEntries 1 (s 1)]) d f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S Kg : ℝ} {G : ChartedSlab S Kg} (P : GeometryPair κ G)
      {μ : Measure Event}, PairMeasure P μ → ∀ (e : SliceFrame G.slab) {R : ℝ}, 0 ≤ R →
      (∀ (L : List Entry) (hL : ∀ l ∈ L, l ∈ coefficientEntries), List.Forall₂ (· ∈ ·) L c →
        ∀ n, slotNorm P e μ (entrySlots hL s n) ≤
          ENNReal.ofReal (P.weight (entrySlots hL s n) * R)) →
      ∀ {B : Event → Sphere → Sphere → ℝ}, (∀ (q : Event) (hq : q.1 ∈ Icc 0 S) (θ : Sphere)
        (hθ : θ ∈ P.B 0) (θ' : Sphere) (hθ' : θ' ∈ P.B 1), B q θ θ' = f (P.point e hq hθ hθ')) →
      RowPairing P μ B (C * (P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-d) * (P.E * R))) := by
  classical
  obtain ⟨L,h₁,h₂⟩ := hf
  refine ⟨GeometryPair.sumConstant κ d L,GeometryPair.sumConstant_nonneg κ d L,
    fun {S Kg G} P {μ} hμ e {R} hR h {B} hB => ?_⟩
  let F (t : Term Entry) (q : Event) (θ θ' : Sphere) : ℝ :=
    if hq : q.1 ∈ Icc 0 S ∧ θ ∈ P.B 0 ∧ θ' ∈ P.B 1 then
      t.eval normals Entry.value (P.point e hq.1 hq.2.1 hq.2.2) else 0
  have hF (t : Term Entry) (q : Event) (hq : q.1 ∈ Icc 0 S) (θ : Sphere) (hθ : θ ∈ P.B 0)
      (θ' : Sphere) (hθ' : θ' ∈ P.B 1) :
      F t q θ θ' = t.eval normals Entry.value (P.point e hq hθ hθ') :=
    dif_pos (⟨hq,hθ,hθ'⟩ : q.1 ∈ Icc 0 S ∧ θ ∈ P.B 0 ∧ θ' ∈ P.B 1)
  refine (measure_sum P hμ (d := d) (mul_nonneg P.E_nonneg hR) L F (fun t ht => (h₁ t ht).2)
    fun t ht => ?_).congr hμ fun q hq θ hθ θ' hθ' => ?_
  · have a₁ := (h₁ t ht).1
    have a₂ := List.forall₂_take_append _ _ _ a₁
    obtain ⟨l₀,u,⟨I₀,rfl⟩,a₃,a₄⟩ := List.forall₂_cons_right_iff.mp
      (List.forall₂_drop_append _ _ _ a₁)
    obtain ⟨l₁,u',⟨I₁,rfl⟩,a₅,rfl⟩ := List.forall₂_cons_right_iff.mp a₃
    rw [List.forall₂_nil_right_iff.mp a₅] at a₄
    have a₆ : ∀ l ∈ t.entries.take c.length, l ∈ coefficientEntries := by
      intro l hl
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hl
      have hi' : i < c.length := a₂.length_eq ▸ hi
      exact hc _ (List.getElem_mem hi') (a₂.get hi hi')
    exact measure_entry P hμ e t a₆ (s := s) (I₀ := I₀) (I₁ := I₁)
      ((List.take_append_drop c.length t.entries).symm.trans (congrArg _ a₄)) hR
        (h _ a₆ a₂) (hF t)
  · rw [hB q hq _ hθ _ hθ',h₂]
    exact (congrArg List.sum (List.map_congr_left (l := L) fun t _ => hF t q hq _ hθ _ hθ')).symm

end Curvature.Aggregation.CompactEstimates
