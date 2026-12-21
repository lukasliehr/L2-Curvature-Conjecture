import Curvature.Bel.Algebra.Polarization
import Curvature.Bel.QComponents

/-!
# Total symmetry of the Bel–Robinson tensor

Theorem 19.12 (`sc:bel:algebra`), part (i). The frame computation in
Lemma 19.11 in fact holds for every unit timelike first vector. The
middle transposition follows by polarizing its two equal placements.
-/

open Module
noncomputable section

namespace Curvature.Bel
open Tensor Tensor.WeightedContractions

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {L : V ≃ₗ[ℝ] Dual ℝ V} {b : Basis Slot ℝ V} {F : Tensor V 0 4}

def TotallySymmetric (A : Tensor V 0 4) : Prop :=
  ∀ (σ : Equiv.Perm Slot) (v : Slot → V),
    covariantEquiv V 4 A (v ∘ σ) = covariantEquiv V 4 A v

theorem totallySymmetric_of_middle (hp : PairInvariant (value F))
    (hm : ∀ a b c d, value F a b c d = value F a c b d) : TotallySymmetric F := by
  let A := covariantEquiv V 4 F
  have he (v : Slot → V) : A v = value F (v 0) (v 1) (v 2) (v 3) :=
    congrArg A (by funext i; fin_cases i <;> rfl)
  intro σ
  refine Background.adjacent_induction (n := 3)
    (fun τ => ∀ v, A (v ∘ τ) = A v) (fun _ => rfl) ?_ ?_ σ
  · intro i v
    rw [he,he v]
    fin_cases i
    · exact (hp.first _ _ _ _).symm
    · exact (hm _ _ _ _).symm
    · exact (hp.second _ _ _ _).symm
  · intro τ ρ ht hr v
    exact (hr (v ∘ τ)).trans (ht v)

private def defect (A : Tensor V 0 4) : Tensor V 0 4 :=
  A - permute (Equiv.swap (1 : Slot) 2) A

private theorem defect_value (A : Tensor V 0 4) (x y z w : V) :
    value (defect A) x y z w = value A x y z w - value A x z y w := by
  rw [defect,value,map_sub,sub_apply]
  exact congrArg (_ - ·) (value_permute _ _ x y z w)

private theorem time_defect (h : IsWeyl L F) (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (o : Orientation ℝ V Slot) (x y t : V) (ht : L t t = -1) :
    value (defect (Q L o F)) t t x y = 0 := by
  obtain ⟨c,hc,hc'⟩ := hb.adapt (symmetric hb) ht
  obtain ⟨e,he,_,hf,ho⟩ := orient_frame hc' o
  have hp := Q_pairs_frame h hf o
  have hm := (Q_components h hf ho).2.2
  refine lastPair_zero e _ t (fun i j => ?_) x y
  rw [defect_value,← he.trans hc,← entries_apply,← entries_apply,sub_eq_zero]
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases j using Fin.cases with
    | zero => rw [hp.exchange 0 0 i.succ 0,hp.first i.succ 0 0 0]
    | succ j => exact (hm i j).1.trans (hm i j).2.symm

theorem Q_middle (h : IsWeyl L F) (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (o : Orientation ℝ V Slot) (a c x y : V) :
    value (Q L o F) a c x y = value (Q L o F) a x c y := by
  let q := value (Q L o F)
  have hp := Q_pairs h hb o
  have ht : L.toLinearMap (b 0) (b 0) = -1 := by simpa using hb 0 0
  have relation (r s u v : V) : q r u s v + q r v s u = 2 * q r s u v := by
    have hh := unit_polarization _ (firstPair (defect (Q L o F)) u v) ht
      (fun t hz => time_defect h hb o u v t hz) r s
    simp only [firstPair_apply,defect_value] at hh
    rw [hp.first s r u v,hp.exchange s u r v] at hh
    unfold q
    linarith only [hh]
  have h₁ := relation a c x y
  have h₂ := relation a x c y
  unfold q at h₁ h₂
  rw [hp.second a y x c] at h₂
  linarith only [h₁,h₂]

theorem Q_symmetric (h : IsWeyl L F) (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (o : Orientation ℝ V Slot) : TotallySymmetric (Q L o F) :=
  totallySymmetric_of_middle (Q_pairs h hb o) (Q_middle h hb o)

end Curvature.Bel
