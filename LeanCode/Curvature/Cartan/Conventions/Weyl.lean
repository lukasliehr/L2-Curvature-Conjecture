import Curvature.Cartan.Conventions.Slots

/-!
# Basis-independent Weyl trace

Zero trace can be checked on the two free basis vectors. For real
tensors the definition then agrees with the slot contraction used
in the Bel–Robinson identities. Taking real or imaginary parts
commutes with this contraction.
-/

open Module
noncomputable section

namespace Curvature.Cartan

variable {V 𝕜 : Type*} [AddCommGroup V] [Module ℝ V] [RCLike 𝕜]
    {L : V ≃ₗ[ℝ] Dual ℝ V} {b : Basis Slot ℝ V}

theorem trace13_zero {F : Form 𝕜 V 4} (h : ∀ i j, trace13 F L b (b i) (b j) = 0)
    (y w : V) : trace13 F L b y w = 0 := by
  let G := (Matrix.of fun p q => L (b p) (b q))⁻¹
  let S (w : V) : V →ₗ[ℝ] 𝕜 :=
    ∑ i, ∑ j, G i j • F.toLinearMap ![b i,0,b j,w] 1
  let T (y : V) : V →ₗ[ℝ] 𝕜 :=
    ∑ i, ∑ j, G i j • F.toLinearMap ![b i,y,b j,0] 3
  have he (y w : V) : S w y = trace13 F L b y w := by
    simp only [S,LinearMap.sum_apply,LinearMap.smul_apply,MultilinearMap.toLinearMap_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have ht : Function.update (![b i,0,b j,w] : Slot → V) 1 y = ![b i,y,b j,w] := by
      funext a; fin_cases a <;> rfl
    rw [ht]
  have hf (y w : V) : T y w = trace13 F L b y w := by
    simp only [T,LinearMap.sum_apply,LinearMap.smul_apply,MultilinearMap.toLinearMap_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have ht : Function.update (![b i,y,b j,0] : Slot → V) 3 w = ![b i,y,b j,w] := by
      funext a; fin_cases a <;> rfl
    rw [ht]
  have hT (i : Slot) : T (b i) = 0 := b.ext fun j => (hf _ _).trans (h i j)
  have hS : S w = 0 := b.ext fun i => by rw [he,← hf,hT]; rfl
  rw [← he,hS]; rfl

theorem trace13_map (F : Form 𝕜 V 4) (q : 𝕜 →ₗ[ℝ] ℝ)
    (L : V ≃ₗ[ℝ] Dual ℝ V) (b : Basis Slot ℝ V) (y w : V) :
    trace13 (q.compMultilinearMap F) L b y w = q (trace13 F L b y w) := by
  simp only [trace13,map_sum,map_smul,LinearMap.compMultilinearMap_apply]

variable [FiniteDimensional ℝ V]

theorem trace13_real (hs : ∀ u v, L u v = L v u) (b : Basis Slot ℝ V)
    (F : Tensor V 0 4) (i j : Slot) :
    trace13 (Tensor.covariantEquiv V 4 F) L b (b i) (b j) =
      Tensor.components b 0 2 (Bel.trace13 L F) (Fin.elim0,![i,j]) := by
  rw [Bel.trace13_components b hs]
  simp only [trace13,smul_eq_mul,Bel.entries_apply,Bel.value]

theorem weyl_real (hb : Observer.LorentzFrame L.toLinearMap b 0) (F : Tensor V 0 4) :
    Weyl L (Tensor.covariantEquiv V 4 F) ↔ Bel.IsWeyl L F := by
  constructor
  · intro h
    refine Bel.isWeyl_of_entries hb ?_
    constructor
    · constructor
      · constructor
        · intro i j k l
          rw [Bel.entries_apply,Bel.entries_apply]
          exact (h.skew _ _ _ _).1
        · intro i j k l
          rw [Bel.entries_apply,Bel.entries_apply]
          exact (h.skew _ _ _ _).2
      · intro i j k l
        rw [Bel.entries_apply,Bel.entries_apply]
        exact h.exchange _ _ _ _
    · intro i j k l
      simp only [Bel.entries_apply]
      exact h.cyclic _ _ _ _
    · intro i j
      rw [← Bel.trace13_frame hb,← trace13_real (Bel.symmetric hb)]
      exact h.trace _ _ _
  · intro h
    refine ⟨⟨fun x y z w => ⟨h.first x y z w,h.second x y z w⟩,h.exchange,?_⟩,?_⟩
    · intro x y z w
      exact (Bel.cyclic_reorder h.toPairSymm x y z w).symm.trans (h.cyclic _ _ _ _)
    · intro c
      refine trace13_zero fun i j => ?_
      rw [trace13_real (Bel.symmetric hb),h.trace,map_zero]
      rfl

end Curvature.Cartan
