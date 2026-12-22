import Curvature.Initial.Rows.Fields

/-!
# Weighted finite sums of rows

For `st:fd084-1:symbol-rows`, every summand has the same total
symbol counts. They include the occurrences in the differentiated
fields. A proof by closure under addition can be read back as one
finite list for all points.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Rows
open Parabolic.Graph (Ambient)
open RicciCoordinates (axis)
open Side Kind

theorem powers_zero (p : Point) : powers 0 p = 1 := by simp [powers]

theorem powers_add (u v : Grade) (p : Point) :
    powers (u+v) p = powers u p * powers v p := by
  simp only [powers,Prod.fst_add,Prod.snd_add,pow_add]
  ring

theorem powers_unit (s : Side) (p : Point) : powers (unitGrade s) p = symbol s p := by
  cases s <;> simp [powers,unitGrade]

inductive Span {α : Type} (count : α → Grade) (eval : α → Value) : Grade → Value → Prop
  | zero (t) : Span count eval t (fun _ => 0)
  | single {q} (hq : Polynomial q) (u : Grade) (a : α) :
      Span count eval (u + count a) (fun p => q p * powers u p * eval a p)
  | add {t f g} : Span count eval t f → Span count eval t g →
      Span count eval t (fun p => f p + g p)

namespace Span
variable {α β γ : Type} {w : α → Grade} {e : α → Value} {v : β → Grade} {d : β → Value}
  {l : γ → Grade} {r : γ → Value} {t u : Grade} {f g : Value}

theorem atom (a : α) : Span w e (w a) (e a) := by
  simpa only [zero_add,powers_zero,one_mul] using
    (Span.single (count := w) (eval := e) (Polynomial.const 1) 0 a)

theorem congr (hf : Span w e t f) (he : ∀ p, f p = g p) : Span w e t g :=
  funext he ▸ hf

theorem times {q : Value} (hf : Span w e t f) (hq : Polynomial q) (b : Grade) :
    Span w e (b+t) (fun p => q p * powers b p * f p) := by
  induction hf with
  | zero => simp only [mul_zero]; exact .zero _
  | @single q' hq' c a =>
    rw [← add_assoc]
    exact (Span.single (hq.mul hq') (b+c) a).congr fun p => by rw [powers_add]; ring
  | add _ _ h₁ h₂ =>
    exact (h₁.add h₂).congr fun p => by rw [mul_add]

theorem left {q : Value} (hf : Span w e t f) (hq : Polynomial q) :
    Span w e t (fun p => q p * f p) := by
  simpa only [zero_add,powers_zero,mul_one] using hf.times hq 0

theorem right {q : Value} (hf : Span w e t f) (hq : Polynomial q) :
    Span w e t (fun p => f p * q p) :=
  (hf.left hq).congr fun _ => mul_comm _ _

theorem neg (hf : Span w e t f) : Span w e t (fun p => -f p) :=
  (hf.left (Polynomial.const (-1))).congr fun _ => neg_one_mul _

theorem sub (hf : Span w e t f) (hg : Span w e t g) : Span w e t (fun p => f p - g p) :=
  (hf.add hg.neg).congr fun _ => (sub_eq_add_neg ..).symm

theorem sym_left (hf : Span w e t f) (s : Side) :
    Span w e (unitGrade s + t) (fun p => symbol s p * f p) := by
  simpa only [powers_unit,one_mul] using hf.times (Polynomial.const 1) (unitGrade s)

theorem sym_right (hf : Span w e t f) (s : Side) :
    Span w e (t + unitGrade s) (fun p => f p * symbol s p) := by
  rw [add_comm]
  exact (hf.sym_left s).congr fun _ => mul_comm _ _

theorem sum {ι : Type} [Fintype ι] {F : ι → Value} (h : ∀ i, Span w e t (F i)) :
    Span w e t (fun p => ∑ i, F i p) := by
  classical
  suffices hh : ∀ s : Finset ι, Span w e t (fun p => ∑ i ∈ s, F i p) from hh _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero _
  | @insert i s hi ih => exact ((h i).add ih).congr fun _ => by rw [Finset.sum_insert hi]

theorem product (hf : Span w e t f) (hg : Span v d u g)
    (h : ∀ a b, Span l r (w a + v b) (fun p => e a p * d b p)) :
    Span l r (t+u) (fun p => f p * g p) := by
  induction hf with
  | zero => simp only [zero_mul]; exact .zero _
  | add _ _ h₁ h₂ => exact (h₁.add h₂).congr fun p => by rw [add_mul]
  | @single q hq b a =>
    induction hg with
    | zero => simp only [mul_zero]; exact .zero _
    | add _ _ h₁ h₂ => exact (h₁.add h₂).congr fun p => by rw [mul_add]
    | @single q' hq' c a' =>
      rw [add_add_add_comm]
      exact ((h a a').times (hq.mul hq') (b+c)).congr fun p => by rw [powers_add]; ring

end Span

abbrev Raw (s : Side) := Span (fun a : Low => grade s a.kind) (fun a => a.eval s)
abbrev First := Span (fun a : Side × Low => grade a.1 a.2.kind) (fun a => a.2.scaled a.1)
abbrev Second := Span Piece.count Piece.eval

theorem rows {f : Value} (hf : Second (1,1) f) :
    ∃ rs : List Row, ∀ p, p.prefactor p.x * f p = (rs.map fun r => r.value p).sum := by
  suffices h : ∀ {t f}, Second t f → t = (1,1) →
      ∃ rs : List Row, ∀ p, p.prefactor p.x * f p = (rs.map fun r => r.value p).sum from h hf rfl
  intro t g hg
  induction hg with
  | zero => exact fun _ => ⟨[],fun p => by simp⟩
  | @single q hq b a => exact fun h => ⟨[⟨q,hq,b,a,h⟩],fun p => by simp [Row.value]⟩
  | add _ _ ih₁ ih₂ =>
    intro he
    obtain ⟨l,hl⟩ := ih₁ he
    obtain ⟨r,hr⟩ := ih₂ he
    exact ⟨l++r,fun p => by rw [List.map_append,List.sum_append,mul_add,hl,hr]⟩

end Curvature.Initial.Rows
