import Curvature.Geometry.Constraints
import Curvature.Introduction.Maximal.Constraints

/-!
# Initial-data contractions on an embedded three-surface

The two definitions of divergence contract the derivative direction
against opposite slots of the second form. The adapted-chart calculation
identifies the entries and uses the symmetry of the old slots. This
specialization still requires vacuum only on the hypersurface.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Hypersurface.Embedded
open Harmonic (X)
open Atlas (coordinateBasis differential coefficients)
local notation "I" => 𝓘(ℝ,X)
local notation "B" => Initial.basis
variable {F M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace X M] [ChartedSpace F N]
    [IsManifold I ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
    {j : M → N} {g : BilinearField 𝓘(ℝ,F) N}
    {T : ∀ p : M, TangentSpace 𝓘(ℝ,F) (j p)}
    (h : Embedded (E := X) g j T (-1)) {p : M}

theorem initial_contractions (p : M) :
    Initial.trace h.induced h.form p = h.mean p ∧
    Initial.normSq h.induced h.form p = h.normSq p := by
  obtain ⟨b,hb⟩ := h.induced.exists_ortho p
  have he : Matrix.of (fun i j => h.induced.flat p (b i) (b j)) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact hb i j
  rw [Initial.trace_components _ _ b,Initial.normSq_components _ _ b,
    Initial.inverseGram,he,inv_one,h.mean_eq_sum b hb,h.normSq_eq_sum b hb]
  simp only [Matrix.one_apply,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq,Finset.sum_ite_irrel,Finset.sum_const_zero,sq,and_self]

private theorem left_slot (A : Chart.Form X) (v w : X) :
    (∑ i, (B).dualBasis i v * A ((B) i) w) = A v w := by
  conv_rhs => rw [← (B).sum_repr v]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Basis.dualBasis_apply]

private theorem right_slot (A : Chart.Form X) (v w : X) :
    (∑ i, (B).dualBasis i w * A v ((B) i)) = A v w := by
  conv_rhs => rw [← (B).sum_repr w]
  simp only [map_sum,map_smul,smul_eq_mul,Basis.dualBasis_apply]

theorem initial_entry (A : Adapted X F j) (hp : p ∈ A.χ.source) (a i l : Fin 3) :
    Tensor.components (coordinateBasis A.hχ hp B) 0 3
      (Tensor.covariantDerivative B h.induced.toSmoothMetric (Tensor.ofFormField h.form) p)
      (Fin.elim0,![a,i,l]) =
      (h.slice A).db (A.χ p) ((B) a) ((B) i) ((B) l) := by
  let s := h.slice A
  have hx : A.χ p ∈ s.U := A.χ.map_source hp
  have he (Q : Fin 2 → Fin 3) :
      Tensor.inChart B A.χ (Tensor.ofFormField h.form) Fin.elim0 Q =ᶠ[𝓝 (A.χ p)]
        fun y => s.b y ((B) (Q 0)) ((B) (Q 1)) := by
    filter_upwards [A.χ.open_target.mem_nhds (A.χ.map_source hp)] with y hy
    rw [Tensor.inChart_ofFormField B A.hχ h.form _ _ hy,h.form_coefficients A hy]
  have hd := ((s.smooth_b.contDiffAt
    (s.metric.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hD := (Chart.hasFDerivAt_eval (Chart.hasFDerivAt_eval hd ((B) i)) ((B) l)).fderiv
  have ht : Fin.tail ![a,i,l] = ![i,l] := by ext k; fin_cases k <;> rfl
  rw [← Tensor.inChart_apply B A.hχ hp,
    Tensor.covariantDerivative_inChart h.induced.toSmoothMetric A.hχ hp isOpen_univ
      (mem_univ _) (h.form_tensor B) Fin.elim0 ![a,i,l],ht,Tensor.covarAt_apply,
    (he ![i,l]).fderiv_eq (𝕜 := ℝ)]
  change fderiv ℝ (fun y => s.b y ((B) i) ((B) l)) (A.χ p) ((B) a) + _ - _ = _
  rw [hD]
  simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero,Fin.sum_univ_two,
    (he _).eq_of_nhds,Function.update_self,Function.update_of_ne (show (0:Fin 2) ≠ 1 by decide),
    Function.update_of_ne (show (1:Fin 2) ≠ 0 by decide),ContinuousLinearMap.flip_apply,
    left_slot,right_slot,Slice.db,sub_add_eq_sub_sub]
  rfl

theorem initial_divergence (p : M) (hz : ∀ v, h.divergence p v = 0) :
    Initial.divergence h.induced h.form p = 0 := by
  obtain ⟨A,hp⟩ := adapted_at h.embedding p
  let s := h.slice A
  let b := coordinateBasis A.hχ hp B
  have hx : A.χ p ∈ s.U := A.χ.map_source hp
  have he : Initial.inverseGram h.induced b = (Chart.gram (s.h (A.χ p)) B)⁻¹ := by
    rw [Initial.inverseGram,h.induced.gram_in_chart A.hχ hp]
    rfl
  apply b.ext
  intro i
  have hd : differential A.hχ hp (b i) = (B) i := (differential A.hχ hp).apply_symm_apply _
  have hv := hz (b i)
  rw [h.divergence_inChart A hp,hd,s.divergence_coordinates B hx] at hv
  rw [Initial.divergence_components _ _ b,he,LinearMap.zero_apply,← hv,Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
  rw [s.metric.inverse_gram_symm hx B l a,h.initial_entry A hp,s.db_symm hx _ ((B) i)]

theorem initial_constraints (hv : h.ambient.VacuumOn (range j)) (hm : ∀ p, h.mean p = 0) :
    Initial.Constraints h.induced h.form := by
  intro p
  obtain ⟨hs,hd⟩ := h.constraints_on hv hm p
  obtain ⟨ht,hn⟩ := h.initial_contractions p
  exact ⟨ht.trans (hm p),h.initial_divergence p hd,hs.trans hn.symm⟩

end Curvature.Hypersurface.Embedded
