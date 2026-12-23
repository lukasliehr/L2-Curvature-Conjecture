import Curvature.Aggregation.AngularSlots.SharpPair
import Curvature.Aggregation.CoefficientBounds.CompactSizes
import Curvature.Aggregation.CoefficientBounds.TermPairing
import Curvature.Aggregation.GeometricRows.Entries

/-!
# Rows with a finite expansion in the entries of the coefficients

For Lemmas `st:fd144-1:scalar-rows` and `st:fd144-1:geometry-rows`. The coefficients in a term of an
expansion are attached to the first cap, to the second cap or stand outside. Together with one of
the scalars `f, d_P f, Nf` for each angle they form a product of Definition `st:fd144-1:slots`, with
the lapse power zero and the radial index one. The product of the entries of the term is one
component of the arrays of this product. If the norms of these products are at most `D_m D_n E R`,
then the pairing of the row is absolutely convergent and at most `C Λ⁻² θ₀^(-d) E R`, with a
constant which is fixed before the datum.
-/

open Filter Set MeasureTheory
open scoped ENNReal NNReal
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere)
open CapTransfer (monomial monomial_components)
open GeometricRows (Entry Expands PairPoint Term normals rowSymbol)
open Optical
open Optical.NormalData (Event)
open TransportCap (SliceFrame)

/-! ### The arrays of a list of entries -/

/-- The entries of the attached coefficients and of the outside coefficients. -/
def coefficientEntries : Set Entry :=
  {l | (∃ m C I, C ∈ attachedFields ∧ l = .field m C I) ∨ ∃ O I, l = .outside O I}

/-- The coefficients at the angle `m` in a list of entries, in their order. -/
def entryFields (m : Fin 2) : List Entry → List CapField
  | [] => []
  | .field m' C _ :: L => if m' = m then C :: entryFields m L else entryFields m L
  | .scalar _ _ _ :: L => entryFields m L
  | .outside _ _ :: L => entryFields m L

/-- The outside coefficients in a list of entries, in their order. -/
def entryOutside : List Entry → List OutsideField
  | [] => []
  | .field _ _ _ :: L => entryOutside L
  | .scalar _ _ _ :: L => entryOutside L
  | .outside O _ :: L => O :: entryOutside L

theorem entryFields_attached {L : List Entry} (hL : ∀ l ∈ L, l ∈ coefficientEntries) (m : Fin 2) :
    ∀ C ∈ entryFields m L, C ∈ attachedFields := by
  induction L with
  | nil => exact fun C h => absurd h List.not_mem_nil
  | cons l L ih =>
    have h := ih fun l' hl' => hL l' (List.mem_cons_of_mem _ hl')
    rcases hL l List.mem_cons_self with ⟨m',C',I,hC,rfl⟩ | ⟨O,I,rfl⟩
    · intro C hC'
      rw [entryFields] at hC'
      split_ifs at hC' with hm
      · rcases List.mem_cons.mp hC' with rfl | h'
        · exact hC
        · exact h C h'
      · exact h C hC'
    · exact h

/-- The product of the entries of a list and of one component of an array at each angle is one
component of the arrays with the attached coefficients. -/
theorem entries_component {L : List Entry} (hL : ∀ l ∈ L, l ∈ coefficientEntries) {r₀ r₁ : ℕ}
    (I₀ : Fin r₀ → Fin 3) (I₁ : Fin r₁ → Fin 3) :
    ∃ (J₀ : Fin (fieldRank r₀ (entryFields 0 L)) → Fin 3)
      (J₁ : Fin (fieldRank r₁ (entryFields 1 L)) → Fin 3)
      (J₂ : Fin (outsideRank (entryOutside L)) → Fin 3),
      ∀ (x : PairPoint) (u : Slots r₀) (v : Slots r₁),
        x.G.attach x.e x.q x.θ u (entryFields 0 L) J₀ *
          x.G.attach x.e x.q x.θ' v (entryFields 1 L) J₁ *
            x.G.outsideProduct x.e x.q (entryOutside L) J₂ =
          ((L.map fun l => l.value x).prod : ℝ) * (u I₀ * v I₁) := by
  induction L with
  | nil =>
    refine ⟨I₀,I₁,fun _ => 0,fun x u v => ?_⟩
    change u I₀ * v I₁ * 1 = _
    rw [List.map_nil,List.prod_nil,Complex.ofReal_one,mul_one,one_mul]
  | cons l L ih =>
    obtain ⟨J₀,J₁,J₂,h⟩ := ih fun l' hl' => hL l' (List.mem_cons_of_mem _ hl')
    rcases hL l List.mem_cons_self with ⟨m,C,I,-,rfl⟩ | ⟨O,I,rfl⟩
    · have hx (x : PairPoint) := (Entry.value_arrays x).1 m C I
      have ha {a b : ℕ} (I : Fin a → Fin 3) (J : Fin b → Fin 3) (x : Slots a) (y : Slots b) :
          tensorProd x y (Fin.append I J) = x I * y J := by
        change x (fun i => Fin.append I J (Fin.castAdd b i)) *
          y (fun j => Fin.append I J (Fin.natAdd a j)) = _
        simp only [Fin.append_left,Fin.append_right]
      fin_cases m
      · refine ⟨Fin.append I J₀,J₁,J₂,fun x u v => ?_⟩
        change tensorProd (x.G.array x.e C x.q x.θ) (x.G.attach x.e x.q x.θ u (entryFields 0 L))
          (Fin.append I J₀) * x.G.attach x.e x.q x.θ' v (entryFields 1 L) J₁ *
            x.G.outsideProduct x.e x.q (entryOutside L) J₂ = _
        have h₁ : x.G.array x.e C x.q x.θ I = _ := hx x
        rw [ha,h₁,List.map_cons,List.prod_cons,Complex.ofReal_mul,mul_assoc (_ : ℂ) _ (_ * _),
          ← h x u v]
        ring
      · refine ⟨J₀,Fin.append I J₁,J₂,fun x u v => ?_⟩
        change x.G.attach x.e x.q x.θ u (entryFields 0 L) J₀ * tensorProd
          (x.G.array x.e C x.q x.θ') (x.G.attach x.e x.q x.θ' v (entryFields 1 L))
            (Fin.append I J₁) * x.G.outsideProduct x.e x.q (entryOutside L) J₂ = _
        have h₁ : x.G.array x.e C x.q x.θ' I = _ := hx x
        rw [ha,h₁,List.map_cons,List.prod_cons,Complex.ofReal_mul,mul_assoc (_ : ℂ) _ (_ * _),
          ← h x u v]
        ring
    · refine ⟨J₀,J₁,Fin.append I J₂,fun x u v => ?_⟩
      have ha {a b : ℕ} (I : Fin a → Fin 3) (J : Fin b → Fin 3) (x : Slots a) (y : Slots b) :
          tensorProd x y (Fin.append I J) = x I * y J := by
        change x (fun i => Fin.append I J (Fin.castAdd b i)) *
          y (fun j => Fin.append I J (Fin.natAdd a j)) = _
        simp only [Fin.append_left,Fin.append_right]
      change x.G.attach x.e x.q x.θ u (entryFields 0 L) J₀ *
        x.G.attach x.e x.q x.θ' v (entryFields 1 L) J₁ * tensorProd (x.G.outsideArray x.e O x.q)
          (x.G.outsideProduct x.e x.q (entryOutside L)) (Fin.append I J₂) = _
      rw [ha,(Entry.value_arrays x).2.2 O I,List.map_cons,List.prod_cons,Complex.ofReal_mul]
      linear_combination ((Entry.outside O I).value x : ℂ) * h x u v

/-- The product of two caps for a list of coefficients and two scalars, with the lapse power zero
and the radial index one. The ranks of the caps are arbitrary. -/
def entrySlots {L : List Entry} (hL : ∀ l ∈ L, l ∈ coefficientEntries) (s : Fin 2 → ScalarSlot)
    (n : Fin 2 → ℕ) : SlotProduct where
  slot m := {
    power := 0
    power_mem := ⟨by norm_num,by norm_num⟩
    index := 1
    index_mem := ⟨by norm_num,by norm_num⟩
    rank := n m
    scalar := s m
    fields := entryFields m L
    fields_mem := entryFields_attached hL m }
  outside := entryOutside L

variable {S Kg : ℝ} {G : ChartedSlab S Kg}

/-- The arrays of the coefficients and of the scalars are real. -/
theorem slot_real (F : SymbolData G) (e : SliceFrame G.slab) (s : CapSlot) (q : Event) (θ : Sphere)
    (J : Fin s.symbolRank → Fin 3) : (s.symbol F e q θ J).im = 0 := by
  have h (L : List CapField) : ∀ J : Fin (fieldRank s.scalar.rank L) → Fin 3,
      (G.attach e q θ (F.scalarArray e s.scalar q θ) L J).im = 0 := by
    induction L with
    | nil => exact fun J => Complex.ofReal_im _
    | cons C L ih =>
      intro J
      change (G.array e C q θ (fun i => J (Fin.castAdd _ i)) *
        G.attach e q θ (F.scalarArray e s.scalar q θ) L fun i => J (Fin.natAdd _ i)).im = 0
      have h₁ : (G.array e C q θ fun i => J (Fin.castAdd _ i)).im = 0 := Complex.ofReal_im _
      rw [Complex.mul_im,ih,h₁,mul_zero,zero_mul,add_zero]
  change (G.lapseFactor s.power q θ * G.attach e q θ (F.scalarArray e s.scalar q θ) s.fields J).im =
    0
  have h₁ : (G.lapseFactor s.power q θ).im = 0 := Complex.ofReal_im _
  rw [Complex.mul_im,h s.fields J,h₁,mul_zero,zero_mul,add_zero]

/-! ### The pairing of a term and of a row -/

namespace GeometryPair

variable {κ : GeometryConstants} (P : GeometryPair κ G) (e : SliceFrame G.slab)

/-- The point of an expansion for a point of the closed slab and two angles in the two caps. -/
def point {q : Event} (hq : q.1 ∈ Icc 0 S) {θ θ' : Sphere} (hθ : θ ∈ P.B 0) (hθ' : θ' ∈ P.B 1) :
    PairPoint where
  S := S
  Kg := Kg
  G := G
  symbol := P.symbol
  e := e
  q := q
  mem := hq
  θ := θ
  θ' := θ'
  separated := (P.cap_gap hq hθ hθ').1.trans_le
    ((P.cap_gap hq hθ hθ').2.1.trans (P.cap_gap hq hθ hθ').2.2)

theorem weight_product (T : SlotProduct) :
    P.weight T = P.D (T.slot 0).rank * P.D (T.slot 1).rank * P.E := by
  rw [ScalarPair.weight,ScalarPair.W,ScalarPair.W,E]
  ring

/-- The pairing of one term with its coefficients and one of the scalars `f, d_P f, Nf` for each
angle. -/
theorem entry_pairing (t : Term Entry) {L : List Entry} (hL : ∀ l ∈ L, l ∈ coefficientEntries)
    {s : Fin 2 → ScalarSlot} {I₀ : Fin (s 0).rank → Fin 3} {I₁ : Fin (s 1).rank → Fin 3}
    (ht : t.entries = L ++ [.scalar 0 (s 0) I₀,.scalar 1 (s 1) I₁]) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ n, P.productNorm e (entrySlots hL s n) ≤
      ENNReal.ofReal (P.weight (entrySlots hL s n) * R))
    {B : Event → Sphere → Sphere → ℝ}
    (hB : ∀ (q : Event) (hq : q.1 ∈ Icc 0 S) (θ : Sphere) (hθ : θ ∈ P.B 0) (θ' : Sphere)
      (hθ' : θ' ∈ P.B 1), B q θ θ' = t.eval normals Entry.value (P.point e hq hθ hθ')) :
    Integrable (fun p : Event × (Space × Space) =>
      pairWeight (P.η 0) (P.η 1) P.spectral.v p.2 * rowSymbol B p.1 p.2) (G.dV.prod volume) ∧
    ‖P.pairing G.dV (rowSymbol B)‖ ≤
      termConstant κ t * (P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-t.degree) * (P.E * R)) := by
  obtain ⟨J₀,J₁,J₂,hJ⟩ := entries_component hL I₀ I₁
  let T := entrySlots hL s fun _ => 0
  obtain ⟨M₀,h₀⟩ := P.symbol_bounded (T.slot 0)
  obtain ⟨M₁,h₁⟩ := P.symbol_bounded (T.slot 1)
  obtain ⟨M₂,h₂⟩ := P.outside_bounded T.outside
  refine P.term_pairing e t (Y := (T.slot 0).symbol P.symbol e) (Y' := (T.slot 1).symbol P.symbol e)
    (O := fun q => G.outsideProduct e q T.outside) (i := J₀) (j := J₁) (k := J₂)
    (fun q hq θ hθ θ' hθ' => ?_) ((T.slot 0).symbol_borel P.symbol e)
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
    rw [P.weight_product,P.productNorm_eq] at a₁
    exact a₁

/-- The entries of one of the scalars at the angle `m`. -/
def _root_.Curvature.Aggregation.CapInputs.scalarEntries (m : Fin 2) (s : ScalarSlot) : Set Entry :=
  range fun I => .scalar m s I

/-- The pairing of a row with a finite expansion of inverse degree `d`. The constant is fixed
before the slab and the cap pair. -/
theorem _root_.Curvature.Aggregation.CapInputs.expansion_pairing (κ : GeometryConstants)
    {c : List (Set Entry)} (hc : ∀ A ∈ c, A ⊆ coefficientEntries) {s : Fin 2 → ScalarSlot} {d : ℤ}
    {f : PairPoint → ℝ} (hf : Expands normals Entry.value
      (c ++ [scalarEntries 0 (s 0),scalarEntries 1 (s 1)]) d f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S Kg : ℝ} {G : ChartedSlab S Kg} (P : GeometryPair κ G)
      (e : SliceFrame G.slab) {R : ℝ}, 0 ≤ R →
      (∀ (L : List Entry) (hL : ∀ l ∈ L, l ∈ coefficientEntries), List.Forall₂ (· ∈ ·) L c →
        ∀ n, P.productNorm e (entrySlots hL s n) ≤
          ENNReal.ofReal (P.weight (entrySlots hL s n) * R)) →
      ∀ {B : Event → Sphere → Sphere → ℝ}, (∀ (q : Event) (hq : q.1 ∈ Icc 0 S) (θ : Sphere)
        (hθ : θ ∈ P.B 0) (θ' : Sphere) (hθ' : θ' ∈ P.B 1), B q θ θ' = f (P.point e hq hθ hθ')) →
      Integrable (fun p : Event × (Space × Space) =>
        pairWeight (P.η 0) (P.η 1) P.spectral.v p.2 * rowSymbol B p.1 p.2) (G.dV.prod volume) ∧
      ‖P.pairing G.dV (rowSymbol B)‖ ≤
        C * (P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-d) * (P.E * R)) := by
  classical
  obtain ⟨L,h₁,h₂⟩ := hf
  refine ⟨sumConstant κ d L,sumConstant_nonneg κ d L,fun {S Kg G} P e {R} hR h {B} hB => ?_⟩
  let F (t : Term Entry) (q : Event) (θ θ' : Sphere) : ℝ :=
    if hq : q.1 ∈ Icc 0 S ∧ θ ∈ P.B 0 ∧ θ' ∈ P.B 1 then
      t.eval normals Entry.value (P.point e hq.1 hq.2.1 hq.2.2) else 0
  have hF (t : Term Entry) (q : Event) (hq : q.1 ∈ Icc 0 S) (θ : Sphere) (hθ : θ ∈ P.B 0)
      (θ' : Sphere) (hθ' : θ' ∈ P.B 1) :
      F t q θ θ' = t.eval normals Entry.value (P.point e hq hθ hθ') :=
    dif_pos (⟨hq,hθ,hθ'⟩ : q.1 ∈ Icc 0 S ∧ θ ∈ P.B 0 ∧ θ' ∈ P.B 1)
  have h₃ := P.sum_pairing (d := d) (mul_nonneg P.E_nonneg hR) L F (fun t ht => (h₁ t ht).2)
    fun t ht => by
      have a₁ := (h₁ t ht).1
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
      exact P.entry_pairing e t a₆ (s := s) (I₀ := I₀) (I₁ := I₁)
        ((List.take_append_drop c.length t.entries).symm.trans (congrArg _ a₄)) hR
          (h _ a₆ a₂) (hF t)
  have hs (q : Event) (hq : q.1 ∈ Icc 0 S) (z : Space × Space)
      (hz : z ∈ P.annularCap 0 ×ˢ P.annularCap 1) :
      rowSymbol (fun q θ θ' => (L.map fun t => F t q θ θ').sum) q z = rowSymbol B q z := by
    have a₁ := congrArg List.sum (List.map_congr_left (l := L) fun t _ =>
      hF t q hq _ hz.1.2 _ hz.2.2)
    rw [rowSymbol,rowSymbol,hB q hq _ hz.1.2 _ hz.2.2,h₂,a₁]
  have h₄ := symbol_congr hs h₃.1
  exact ⟨h₄.1,(congrArg norm h₄.2).trans_le h₃.2⟩

end GeometryPair

end Curvature.Aggregation.CapInputs
