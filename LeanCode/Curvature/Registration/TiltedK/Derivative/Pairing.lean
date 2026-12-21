import Curvature.Registration.TiltedK.Regular
import Curvature.DivCurl.Notation.Components
import Curvature.Geometry.ObserverComparison.Operations
import Curvature.Bel.Cutoff

/-!
# Pairing a spatial two-tensor against an arbitrary tensor

In Lemma 32.24, both normal slots of k vanish, but there is no
corresponding claim for its derivative. A single vanishing factor
is sufficient to replace the Lorentz contraction by the observer
contraction. The derivative in the unit normal direction is a
subarray of the full ordered derivative.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.TiltedK
open Tensor

section Algebra
variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] [DecidableEq ι]
    {L : V ≃ₗ[ℝ] Dual ℝ V} {b : Basis ι ℝ V} {t : ι}

private theorem inverse_diagonal (hb : Observer.LorentzFrame L.toLinearMap b t) :
    (Matrix.of fun i j => L (b i) (b j))⁻¹ =
      Matrix.diagonal (fun i => if i = t then (-1:ℝ) else 1) := by
  have he : Matrix.of (fun i j => L (b i) (b j)) =
      Matrix.diagonal (fun i => if i = t then (-1:ℝ) else 1) :=
    Matrix.ext fun i j => (hb i j).trans (Matrix.diagonal_apply (fun k => if k = t then (-1:ℝ) else 1) i j).symm
  rw [he]
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hj : i = j
  · subst j; by_cases hi : i = t <;> simp [hi]
  · simp [hj]

theorem pairing (hb : Observer.LorentzFrame L.toLinearMap b t)
    (hs : ∀ u v, L u v = L v u) (F G : Tensor V 0 2)
    (hz : ∀ i : Index ι 0 2, t ∈ range i.2 →
      components b 0 2 F i * components b 0 2 G i = 0) :
    metricPair L 0 2 F G = ∑ i, components b 0 2 F i * components b 0 2 G i := by
  rw [metricPair_components b L hs]
  simp only [inverse_diagonal hb,Finset.univ_eq_empty,Finset.prod_empty,one_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · by_cases h : t ∈ range i.2
    · rw [hz i h,zero_mul]
    have hn (a) : i.2 a ≠ t := fun he => h ⟨a,he⟩
    simp [hn]
  · intro j _ hj
    have hh : ∃ a, i.2 a ≠ j.2 a := by
      by_contra! h
      exact hj (Prod.ext (Subsingleton.elim _ _) (funext h).symm)
    obtain ⟨a,ha⟩ := hh
    rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha]),mul_zero]
  · simp

end Algebra

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    (h : IsLorentzian I g) {p : M} {T : TangentSpace I p} {τ : M → ℝ}
    [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ (TangentSpace I p)} {t : ι}

theorem vanishes (ht : clockSquare I g τ p < 0) (he : b t = normal I g τ p)
    (i : Index ι 0 2) (hi : t ∈ range i.2) :
    components b 0 2 (extendedSecondField I h τ p) i = 0 := by
  obtain ⟨a,ha⟩ := hi
  rw [components_eq_evaluate,extendedSecondField_value,Function.comp_apply,Function.comp_apply]
  fin_cases a
  · rw [show i.2 0 = t from ha,he]
    exact (extendedSecond_normal I h τ p ht _).1
  · rw [show i.2 1 = t from ha,he]
    exact (extendedSecond_normal I h τ p ht _).2

theorem inserted_le (ht : g p T T = -1) (F : Tensor (TangentSpace I p) 0 3) :
    h.observerNorm ht (insert 0 T F) ≤ h.observerNorm ht F := by
  obtain ⟨b,hb,ho⟩ := h.adapted ht
  apply le_of_sq_le_sq _ (h.observerNorm_nonneg ht F)
  rw [h.observerNorm_sq,h.observerNorm_sq,h.observerSquared_ortho ht ho hb,
    h.observerSquared_ortho ht ho hb]
  let t : Fin (finrank ℝ E) := ⟨0,h.dim.trans' (by decide : 1 ≤ 2)⟩
  simp only [Fintype.sum_prod_type,Fintype.sum_subsingleton _ Fin.elim0]
  have he (j) : components b 0 2 (insert 0 T F) (Fin.elim0,j) =
      components b 0 3 F (Fin.elim0,Fin.cons t j) := by
    rw [← hb,insert_basis]
  simp only [he]
  rw [DivCurl.sum_tuples_succ (n := 2)]
  exact Finset.single_le_sum (f := fun i =>
    ∑ j : Fin 2 → _, components b 0 3 F (Fin.elim0,Fin.cons i j) ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ t)

theorem spatial_pair (ht : clockSquare I g τ p < 0) (G : Tensor (TangentSpace I p) 0 2) :
    let F := extendedSecondField I h τ p
    metricPair (h.flat p) 0 2 F G = metricPair (h.flat p) 0 2 G F ∧
    |metricPair (h.flat p) 0 2 F G| ≤
      h.observerNorm (normal_unit ht) F * h.observerNorm (normal_unit ht) G := by
  intro F
  obtain ⟨b,hb,ho⟩ := h.adapted (normal_unit ht)
  have he : Observer.LorentzFrame (h.flat p).toLinearMap b _ := ho
  have hz := vanishes h ht hb
  have ha := pairing he (h.symm p) F G (fun i hi => by rw [show components b 0 2 F i = 0 from
    hz i hi,zero_mul])
  have hc := pairing he (h.symm p) G F (fun i hi => by rw [show components b 0 2 F i = 0 from
    hz i hi,mul_zero])
  have hw (A : Tensor (TangentSpace I p) 0 2) :
      Real.sqrt (∑ i, components b 0 2 A i ^ 2) = h.observerNorm (normal_unit ht) A := by
    rw [← h.observerSquared_ortho _ ho hb,← h.observerNorm_sq,
      Real.sqrt_sq (h.observerNorm_nonneg _ _)]
  rw [ha,hc,← hw,← hw]
  exact ⟨Finset.sum_congr rfl fun _ _ => mul_comm _ _,Bel.Cutoff.array_schwarz _ _ _⟩

theorem length_sq (ht : clockSquare I g τ p < 0) :
    let F := extendedSecondField I h τ p
    h.observerNorm (normal_unit ht) F ^ 2 = metricPair (h.flat p) 0 2 F F := by
  intro F
  obtain ⟨b,hb,ho⟩ := h.adapted (normal_unit ht)
  have he : Observer.LorentzFrame (h.flat p).toLinearMap b _ := ho
  rw [h.observerNorm_sq,h.observerSquared_ortho _ ho hb,pairing he (h.symm p) F F]
  · simp only [sq]
  · intro i hi
    rw [show components b 0 2 F i = 0 from vanishes h ht hb i hi,zero_mul]

end Curvature.Registration.TiltedK
