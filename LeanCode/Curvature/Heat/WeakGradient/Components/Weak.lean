import Curvature.Heat.WeakGradient.Components.Rows
import Curvature.Sobolev.WeakDerivative

/-!
# Scalar weak equations of the bundle components

Lemma 22.11(5) (`st:heat-a:form-domain`). First identify the formal
adjoint of the special column against compact tests, using their
density and ordinary integration by parts. A smooth scalar multiplier
then yields the distributional equation for any compact smooth component.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Distributions
noncomputable section

namespace Curvature.Heat.Plane.BundleData
open Sobolev (axis HasWeakDeriv testD integrable_test_smul)

variable (B : BundleData) {c : ℝ} (P : Comparable c)
    {F : B.H P} {G : B.G P}

private theorem test_pair_support (s t : B.tests) :
    HasCompactSupport (fun x => ⟪t.val x,s.val x⟫_ℂ) := by
  obtain ⟨K,hK,h⟩ := t.property.2
  exact HasCompactSupport.of_support_subset_isCompact hK fun x hx =>
    by_contra fun hn => hx (by simp [h x hn])

private theorem test_pair_integrable (s t : B.tests) :
    Integrable (fun x => ⟪t.val x,s.val x⟫_ℂ) volume :=
  (contDiffOn_univ.mp (B.smooth_pair s.property.1 t.property.1)).continuous
    |>.integrable_of_hasCompactSupport (B.test_pair_support s t)

theorem column_adjoint (t : B.tests) (i : Fin 2) :
    B.testClass P (B.adjoint P (B.column P t i)) =
      -B.testClass P (B.inverseWeight P (B.testRow t i)) := by
  apply (B.test_dense P 2 (by simp)).eq_of_inner_left ℂ
  intro s
  change ⟪B.testClass P (B.adjoint P (B.column P t i)),B.testClass P s⟫_ℂ = _
  rw [inner_neg_left]
  refine (B.parts P s (B.column P t i)).symm.trans ((B.column_test P t s i).trans ?_)
  refine Eq.trans ?_ (congrArg Neg.neg (B.inverseWeight_test P (B.testRow t i) s).symm)
  apply eq_neg_of_add_eq_zero_left
  have hh := (compact_partial (contDiffOn_univ.mp (B.smooth_pair s.property.1 t.property.1))
    (B.test_pair_support s t) i).2
  simp only [B.metric_rule isOpen_univ (mem_univ _) s.property.1 t.property.1] at hh
  exact (integral_add (B.test_pair_integrable (B.testRow s i) t)
    (B.test_pair_integrable s (B.testRow t i))).symm.trans hh

theorem weak_row (h : B.Weak P F G) (t : B.tests) (i : Fin 2) :
    (∫ x, ⟪B.coords.encode t.val x,P.row G i x⟫_ℂ) =
      -∫ x, ⟪B.coords.encode (B.testRow t i).val x,F x⟫_ℂ := by
  rw [← B.column_pair,h,B.column_adjoint,inner_neg_left,B.inverseWeight_pair]

private def times (t : B.tests) (φ : 𝓓((⊤ : Opens X),ℝ)) : B.tests :=
  ⟨B.weight φ t.val,B.test_weight φ.contDiff t.property⟩

private theorem times_pair (t : B.tests) (φ : 𝓓((⊤ : Opens X),ℝ)) (x : X) (v : B.ModelC) :
    ⟪B.coords.encode (B.times t φ).val x,v⟫_ℂ = φ x • ⟪B.coords.encode t.val x,v⟫_ℂ := by
  rw [B.encode,B.encode]
  change ⟪B.iso x ((φ x : ℂ) • t.val x),v⟫_ℂ = _
  rw [map_smul,inner_smul_left,Complex.conj_ofReal,Complex.real_smul]

private theorem times_pair_deriv (t : B.tests) (φ : 𝓓((⊤ : Opens X),ℝ)) (i : Fin 2)
    (x : X) (v : B.ModelC) :
    ⟪B.coords.encode (B.testRow (B.times t φ) i).val x,v⟫_ℂ =
      φ x • ⟪B.coords.encode (B.testRow t i).val x,v⟫_ℂ +
        testD [axis i] φ x • ⟪B.coords.encode t.val x,v⟫_ℂ := by
  rw [B.encode,B.encode,B.encode,Sobolev.testD_cons,Sobolev.testD_nil]
  change ⟪B.iso x (B.along (B.weight φ t.val) x (axis i)),v⟫_ℂ =
    φ x • ⟪B.iso x (B.along t.val x (axis i)),v⟫_ℂ + _
  rw [B.leibniz isOpen_univ (mem_univ x) φ.contDiff.contDiffOn t.property.1]
  simp only [map_add,map_smul,inner_add_left,inner_smul_left,Complex.conj_ofReal,Complex.real_smul]

/-- Covariant weak differentiation gives the full scalar product rule
for a fixed smooth test component, with no choice of trivialization. -/
theorem component_weak (h : B.Weak P F G) (s : B.tests) (i : Fin 2) :
    HasWeakDeriv volume ⊤ [axis i]
      (fun x => ⟪B.coords.encode s.val x,F x⟫_ℂ)
      (fun x => ⟪B.coords.encode s.val x,P.row G i x⟫_ℂ +
        ⟪B.coords.encode (fun y => B.cov s.val y i) x,F x⟫_ℂ) := by
  have hf := P.memLp_iff.mp (Lp.memLp F)
  have hg := P.row_memLp (P.memLp_iff.mp (Lp.memLp G)) i
  have hf' (t : B.tests) := ((B.component_mem P t hf).locallyIntegrable
    (by norm_num)).locallyIntegrableOn (⊤ : Opens X)
  have hg' := ((B.component_mem P s hg).locallyIntegrable
    (by norm_num)).locallyIntegrableOn (⊤ : Opens X)
  refine ⟨hf' s,hg'.add (hf' (B.testRow s i)),fun φ => ?_⟩
  have H := B.weak_row P h (B.times s φ) i
  have hs := integrable_test_smul (hf' s) (testD [axis i] φ)
  have hd := integrable_test_smul (hf' (B.testRow s i)) φ
  have hu := integrable_test_smul hg' φ
  simp only [B.times_pair,B.times_pair_deriv,integral_add hd hs] at H
  change (∫ x, φ x • (⟪B.coords.encode s.val x,P.row G i x⟫_ℂ +
    ⟪B.coords.encode (B.testRow s i).val x,F x⟫_ℂ)) = _
  simp only [smul_add,List.length_singleton,pow_one,neg_smul,one_smul,integral_add hu hd]
  rw [H]
  abel

end Curvature.Heat.Plane.BundleData
