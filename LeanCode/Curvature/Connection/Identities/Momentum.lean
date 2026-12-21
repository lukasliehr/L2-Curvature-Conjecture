import Curvature.Connection.Cartan

/-!
# Leaf momentum in spacetime notation

Lemma 37.7 (`st:fm040-1:momentum`). Restrict the true leaf
covariant derivative, expand both moving slots and use the smooth
inclusion to read each directional derivative on spacetime. This
works for every model of an attained level, including at a cap.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection.Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

/-- The two correction terms from differentiating the arguments of k. -/
def momentumEntry (l : Fin 3) (p : M) :=
  (∑ i : Fin 3, D I (C.e i.succ) (C.k i l) p) -
    (∑ m : Fin 3, C.beta m p * C.k m l p) -
    ∑ i : Fin 3, ∑ m : Fin 3, C.r i p m l * C.k i m p

theorem beta_trace (l : Fin 3) (p : M) :
    ∑ m : Fin 3, C.beta m p * C.k m l p =
      ∑ i : Fin 3, ∑ m : Fin 3, C.r i p m i * C.k m l p := by
  simp only [beta,Finset.sum_mul]
  exact Finset.sum_comm

/-- Zero momentum on each attained fibre. The choice of charts on
a fibre is immaterial by `momentum_formula`. -/
def Momentum : Prop :=
  ∀ s ∈ range t, ∃ (K : Type) (_ : TopologicalSpace K)
    (J : ModelWithCorners ℝ Harmonic.X K) (_ : ChartedSpace K (Fibre t s))
    (_ : IsManifold J ∞ (Fibre t s)) (L : Level I J t s (Subtype.val : Fibre t s → M)),
    ∀ q : Fibre t s, ∀ l, C.divK L q (C.leafE J Subtype.val l q) = 0

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
    (L : Level I J t s j)

theorem momentum_formula (p : N) (l : Fin 3) :
    C.divK L p (C.leafE J j l p) = C.momentumEntry l (j p) := by
  have he (i m : Fin 3) :
      C.leafK J j p (C.leafE J j i p) (C.leafE J j m p) = C.k i m (j p) := by
    rw [C.leafK_apply L,C.push_leafE L,C.push_leafE L]
    rfl
  have hd (i : Fin 3) :
      D J (C.leafE J j i) (fun q => C.k i l (j q)) p =
        D I (C.e i.succ) (C.k i l) (j p) := by
    have H := mfderiv_comp_apply p ((C.smooth_k i l).mdifferentiable (j p))
      (L.smooth.mdifferentiable (by simp) p) (C.leafE J j i p)
    rw [C.push_leafE L] at H
    exact H
  rw [C.divK_entry,momentumEntry,C.beta_trace]
  simp only [hd,C.leafDerivative_frame L,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,he,
    Finset.sum_sub_distrib]

theorem momentum_iff : C.Momentum ↔ ∀ p : M, ∀ l, C.momentumEntry l p = 0 := by
  constructor
  · intro hm p l
    obtain ⟨K,hK,J,hJ,hM,L,h⟩ := hm (t p) (mem_range_self p)
    exact (C.momentum_formula L ⟨p,rfl⟩ l).symm.trans (h _ _)
  · intro h s hs
    obtain ⟨K,hK,J,hJ,hM,L⟩ := C.levels s hs
    exact ⟨K,hK,J,hJ,hM,L,fun q l => (C.momentum_formula L q l).trans (h _ _)⟩

theorem momentum_leaf (hm : C.Momentum) (p : N) (l : Fin 3) :
    C.divK L p (C.leafE J j l p) = 0 :=
  (C.momentum_formula L p l).trans (C.momentum_iff.mp hm _ _)

end Curvature.Connection.Setting
