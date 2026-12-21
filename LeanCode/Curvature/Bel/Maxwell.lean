import Curvature.Bel.Maxwell.Slice

/-!
# Maxwell representation and pair symmetries

Lemma 19.10 (`st:bel:Q-maxwell`). The displayed formula is proved in
any basis. A separate Lorentz frame witnesses the signature of the
fibre. No orientation condition on either basis is needed.
-/

open Module
noncomputable section

namespace Curvature.Bel
open Maxwell Tensor.WeightedContractions

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {L : V ≃ₗ[ℝ] Dual ℝ V} {b : Basis Slot ℝ V} {F : Tensor V 0 4}

/-- The two single contractions and the trace correction, with all
three inverse-metric sums independent of the free indices. -/
theorem Q_maxwell (h : IsWeyl L F) (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (o : Orientation ℝ V Slot) (c : Basis Slot ℝ V) (a d x y : Slot) :
    let R := entries c F
    let g := (Matrix.of fun p q => L (c p) (c q))⁻¹
    let A (x i y j a d : Slot) := ∑ m, ∑ n, g m n * (R a m x i * R d n y j)
    entries c (Q L o F) a d x y =
      ∑ i, ∑ j, g i j * (A x i y j a d + A y j x i a d -
        1/2 * L (c a) (c d) * ∑ r, ∑ s, g r s * A x i y j r s) := by
  dsimp only
  rw [Q_slices c (symmetric hb)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [tensor_components hb o (slice_alternating h.toPairSkew _ _)
    (slice_alternating h.toPairSkew _ _) c a d]
  simp only [pairing_components c (symmetric hb),form_couple c (symmetric hb),form_slice]

/-- Pair exchange in a single square. -/
theorem part_exchange {A : Components} (h : PairSymm A) (a d x y : Slot) :
    part A A a d x y = part A A x y a d := by
  rw [part,part,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h.exchange d j y i,h.exchange a j x i,mul_comm (WeylArray.sign j)]

structure PairInvariant {ι : Type*} (q : FourArray ι) : Prop where
  first : ∀ a d x y, q a d x y = q d a x y
  second : ∀ a d x y, q a d x y = q a d y x
  exchange : ∀ a d x y, q a d x y = q x y a d

theorem Q_pairs_frame (h : IsWeyl L F) (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (o : Orientation ℝ V Slot) : PairInvariant (entries b (Q L o F)) := by
  obtain ⟨c,_,_,hc,ho⟩ := orient_frame hb o
  have he (a d x y : Slot) :
      entries b (Q L o F) a d x y = entries b (Q L o F) x y a d := by
    have hu := (h.entries hb).toPairSymm
    have hv := ((h.dual hc ho).entries hb).toPairSymm
    rw [Q_frame o hb]
    exact congrArg₂ (· + ·) (part_exchange hu a d x y) (part_exchange hv a d x y)
  have hf (a d x y : Slot) :
      entries b (Q L o F) a d x y = entries b (Q L o F) d a x y := by
    rw [Q_slices b (symmetric hb),Q_slices b (symmetric hb)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h₁ := slice_alternating h.toPairSkew (b x) (b i)
    have h₂ := slice_alternating h.toPairSkew (b y) (b j)
    have hp := tensor_symmetric hb o h₁ h₂
    have hs := congrArg (fun A => form b A d a) hp
    simp only [form,Matrix.of_apply,permute_components,
      show ![d,a] ∘ (Equiv.swap (0 : Fin 2) 1).symm = ![a,d] by funext l; fin_cases l <;> rfl] at hs
    exact congrArg (_ * ·) hs
  refine ⟨hf,fun a d x y => ?_,he⟩
  rw [he a d x y,hf x y a d,he y x a d]

theorem PairInvariant.of_frame {A : Tensor V 0 4} (h : PairInvariant (entries b A)) :
    PairInvariant (value A) := by
  have h₁ : A = permute (Equiv.swap (0 : Slot) 1) A := by
    refine entries_ext b fun i j k l => ?_
    rw [entries_permute]; exact h.first _ _ _ _
  have h₂ : A = permute (Equiv.swap (2 : Slot) 3) A := by
    refine entries_ext b fun i j k l => ?_
    rw [entries_permute]; exact h.second _ _ _ _
  have h₃ : A = permute flipPairs A := by
    refine entries_ext b fun i j k l => ?_
    rw [entries_flipPairs]; exact h.exchange _ _ _ _
  constructor
  · intro x y z w
    exact (congrArg (fun B => value B x y z w) h₁).trans (value_permute _ _ x y z w)
  · intro x y z w
    exact (congrArg (fun B => value B x y z w) h₂).trans (value_permute _ _ x y z w)
  · intro x y z w
    exact (congrArg (fun B => value B x y z w) h₃).trans (value_permute _ _ x y z w)

theorem Q_pairs (h : IsWeyl L F) (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (o : Orientation ℝ V Slot) : PairInvariant (value (Q L o F)) :=
  (Q_pairs_frame h hb o).of_frame

end Curvature.Bel
