import Curvature.Geometry.ObserverComparison.Operations
import Curvature.Geometry.ObserverComparison.Vectors

/-!
# Changing the adapted observer in every tensor slot

The estimate for an array with n upper slots follows by changing the
first slot and applying induction to the remaining slots. Raising a
lower slot with the same Lorentzian form for both observers preserves
both square sums, so the estimate extends to arbitrary variance.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace Curvature.Tensor

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ} {C : ℝ}

def arrayAction (A : Matrix κ ι ℝ) (v : (Fin n → ι) → ℝ) (I : Fin n → κ) : ℝ :=
  ∑ J, (∏ k, A (I k) (J k)) * v J

omit [Fintype κ] in
theorem arrayAction_cons (A : Matrix κ ι ℝ) (v : (Fin (n+1) → ι) → ℝ)
    (i : κ) (I : Fin n → κ) :
    arrayAction A v (Fin.cons i I) =
      ∑ j, A i j * arrayAction A (fun J => v (Fin.cons j J)) I := by
  rw [arrayAction, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => ι)),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [arrayAction, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  change (∏ k, A (Fin.cons (α := fun _ : Fin (n+1) => κ) i I k)
      (Fin.cons (α := fun _ : Fin (n+1) => ι) j J k)) * v (Fin.cons j J) = _
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc]

theorem arrayAction_bound (A : Matrix κ ι ℝ) (hC : 0 ≤ C)
    (hA : ∀ v : ι → ℝ, (∑ i, (∑ j, A i j * v j) ^ 2) ≤ C * ∑ j, v j ^ 2)
    (v : (Fin n → ι) → ℝ) :
    (∑ I, arrayAction A v I ^ 2) ≤ C ^ n * ∑ J, v J ^ 2 := by
  induction n with
  | zero =>
    simp [arrayAction]
  | succ n ih =>
    let w (a : ι) (J : Fin n → ι) := v (Fin.cons a J)
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => κ)),
      ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => ι)) (fun J => v J ^ 2),
      Fintype.sum_prod_type, Fintype.sum_prod_type (α₁ := ι) (α₂ := Fin n → ι)]
    change (∑ i, ∑ I, arrayAction A v (Fin.cons i I) ^ 2) ≤
      C ^ (n + 1) * ∑ j, ∑ J, w j J ^ 2
    rw [Finset.sum_comm, pow_succ', mul_assoc]
    calc
      _ ≤ ∑ I, C * ∑ j, arrayAction A (w j) I ^ 2 := by
        refine Finset.sum_le_sum fun I _ => ?_
        simp_rw [arrayAction_cons]
        exact hA (fun j => arrayAction A (w j) I)
      _ ≤ _ := by
        rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum (a := C ^ n)]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ih (w i)) hC

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq ι] [DecidableEq κ]

theorem transition_bound {b : Basis ι ℝ V} {c : Basis κ ℝ V}
    {B D : LinearMap.BilinForm ℝ V} (hb : Observer.OrthoFrame B b)
    (hc : Observer.OrthoFrame D c) (h : ∀ x, D x x ≤ C * B x x) (v : ι → ℝ) :
    (∑ i, (∑ j, transition b c i j * v j) ^ 2) ≤ C * ∑ j, v j ^ 2 := by
  let x := ∑ j, v j • b j
  have he (i : κ) : c.repr x i = ∑ j, transition b c i j * v j := by
    rw [← Module.Basis.dualBasis_apply]
    simp only [x, map_sum, map_smul, smul_eq_mul, transition_apply, mul_comm]
  have hv (j : ι) : b.repr x j = v j := by
    rw [← Module.Basis.dualBasis_apply]
    simp only [x, map_sum, map_smul, smul_eq_mul, Module.Basis.dualBasis_apply_self,
      mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq']
  have hh := h x
  rw [hc.squared, hb.squared] at hh
  simpa only [he, hv] using hh

theorem squareSum_transition {b : Basis ι ℝ V} {c : Basis κ ℝ V}
    {B D : LinearMap.BilinForm ℝ V} (hb : Observer.OrthoFrame B b)
    (hc : Observer.OrthoFrame D c) (hC : 0 ≤ C) (h : ∀ x, D x x ≤ C * B x x)
    (F : Tensor V n 0) : squareSum c F ≤ C ^ n * squareSum b F := by
  let v (J : Fin n → ι) := components b n 0 F (J, default)
  have he (I : Fin n → κ) : components c n 0 F (I, default) =
      arrayAction (transition b c) v I := by
    rw [components_transition b c]
    simp only [Fintype.sum_unique, Fin.prod_univ_zero, mul_one]
    rfl
  simp only [squareSum, Index, Fintype.sum_prod_type, Fintype.sum_unique, he]
  exact arrayAction_bound _ hC (transition_bound hb hc h) v

end Curvature.Tensor

namespace Curvature.IsLorentzian

open Observer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [FiniteDimensional ℝ E] {g : BilinearField I M}
    {p : M} {S T : TangentSpace I p} {r s : ℕ} {C : ℝ}

theorem observerSquared_le_of_form (hg : IsLorentzian I g)
    (hs : g p S S = -1) (ht : g p T T = -1) (hC : 0 ≤ C)
    (h : ∀ x, form (g p).toBilinForm S x x ≤ C * form (g p).toBilinForm T x x)
    (F : Tensor (TangentSpace I p) r s) :
    hg.observerSquared hs F ≤ C ^ (r+s) * hg.observerSquared ht F := by
  induction s generalizing r with
  | zero =>
    obtain ⟨b,hT,hb⟩ := hg.adapted ht
    obtain ⟨c,hS,hc⟩ := hg.adapted hs
    have h₁ := hb.ortho
    have h₂ := hc.ortho
    rw [hT] at h₁
    rw [hS] at h₂
    rw [hg.observerSquared_ortho hs hc hS, hg.observerSquared_ortho ht hb hT, Nat.add_zero]
    exact Tensor.squareSum_transition h₁ h₂ hC h F
  | succ s ih =>
    have hh := ih ((Tensor.lower (r := r) (s := s) (hg.flat p) 0 0).symm F)
    rw [hg.observerSquared_raise, hg.observerSquared_raise, show r + 1 + s = r + (s + 1)
      by omega] at hh
    exact hh

theorem observerSquared_comparison (hg : IsLorentzian I g)
    (hs : g p S S = -1) (ht : g p T T = -1) (h : g p S T < 0)
    (F : Tensor (TangentSpace I p) r s) :
    let a := -g p S T
    let C := 1 + 4 * a^2
    (C ^ (r+s))⁻¹ * hg.observerSquared ht F ≤ hg.observerSquared hs F ∧
      hg.observerSquared hs F ≤ C ^ (r+s) * hg.observerSquared ht F := by
  let C := 1 + 4 * (-g p S T)^2
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨_, hb⟩ := hg.observer_form_comparison hs ht h
  refine ⟨?_, hg.observerSquared_le_of_form hs ht hC.le (fun x => (hb x).2) F⟩
  have he (x) : form (g p).toBilinForm T x x ≤ C * form (g p).toBilinForm S x x :=
    (inv_mul_le_iff₀ hC).mp (hb x).1
  exact (inv_mul_le_iff₀ (pow_pos hC _)).mpr (hg.observerSquared_le_of_form ht hs hC.le he F)

end Curvature.IsLorentzian
