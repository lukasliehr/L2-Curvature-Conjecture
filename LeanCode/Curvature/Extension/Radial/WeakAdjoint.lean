import Curvature.Extension.Radial.Adjoint

/-!
# Adjoint identities on actual weak derivatives

The two signs in `st:ce-radial-b:cutoff` follow by applying the weak scalar
test identity to every ordered entry. Matrix symmetry and the trace-free
condition may hold almost everywhere.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology Distributions RealInnerProductSpace

noncomputable section

namespace Curvature.Extension.Radial

variable {Ω : Weighted.Region}

/-- Integrability of both representatives and equality of their integrals. -/
structure IntegralMatch (f g : X → ℝ) : Prop where
  left : Integrable f
  right : Integrable g
  eq : (∫ x, f x) = ∫ x, g x

namespace IntegralMatch

theorem sub {f g h k : X → ℝ} (hf : IntegralMatch f g) (hh : IntegralMatch h k) :
    IntegralMatch (fun x => f x - h x) (fun x => g x - k x) := by
  refine ⟨hf.left.sub hh.left, hf.right.sub hh.right, ?_⟩
  rw [integral_sub hf.left hh.left, integral_sub hf.right hh.right, hf.eq, hh.eq]

theorem sum {ι : Type*} [Fintype ι] {f g : ι → X → ℝ} (h : ∀ i, IntegralMatch (f i) (g i)) :
    IntegralMatch (fun x => ∑ i, f i x) (fun x => ∑ i, g i x) := by
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).left),
    integrable_finsetSum _ (fun i _ => (h i).right), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (h i).left), integral_finsetSum _ (fun i _ => (h i).right)]
  exact Finset.sum_congr rfl fun i _ => (h i).eq

end IntegralMatch

theorem weak_partial₂ {f : X → ℝ} (hf : Weighted.LocalSobolev Ω 2 f) (i j : Spatial)
    (φ : 𝓓(Ω, ℝ)) :
    IntegralMatch
      (fun x => φ x * Weighted.derivative Ω (Weighted.multiplicity ![i,j]) f x)
      (fun x => partial₂ i j φ x * f x) := by
  have H := Weighted.ordered_weak hf le_rfl ![i,j]
  have he : Weighted.directions ![i,j] = [basisVector i, basisVector j] := by
    simp [Weighted.directions, List.ofFn_succ, basisVector]
  rw [he] at H
  have ht : (fun x => partial₂ i j φ x) = Sobolev.testD [basisVector i, basisVector j] φ :=
    Sobolev.directional_testD φ [basisVector i, basisVector j]
  refine ⟨Sobolev.integrable_test_smul H.target φ, ?_, ?_⟩
  · rw [show partial₂ i j φ = _ from ht]
    exact Sobolev.integrable_test_smul H.source _
  · rw [show partial₂ i j φ = _ from ht]
    have h := H.equation φ
    norm_num [smul_eq_mul] at h
    exact h

theorem weak_partial₁ {f : X → ℝ} (hf : Weighted.LocalSobolev Ω 1 f) (i : Spatial)
    (φ : 𝓓(Ω, ℝ)) :
    IntegralMatch
      (fun x => φ x * Weighted.derivative Ω (Weighted.multiplicity ![i]) f x)
      (fun x => -(partial₁ i φ x * f x)) := by
  have H := Weighted.ordered_weak hf le_rfl ![i]
  have he : Weighted.directions ![i] = [basisVector i] := by
    simp [Weighted.directions, List.ofFn_succ, basisVector]
  rw [he] at H
  have ht : (fun x => partial₁ i φ x) = Sobolev.testD [basisVector i] φ :=
    Sobolev.directional_testD φ [basisVector i]
  refine ⟨Sobolev.integrable_test_smul H.target φ, ?_, ?_⟩
  · rw [show partial₁ i φ = _ from ht]
    exact (Sobolev.integrable_test_smul H.source _).neg
  · rw [show partial₁ i φ = _ from ht, integral_neg]
    have h := H.equation φ
    norm_num [smul_eq_mul] at h
    exact h

theorem LStar_pair (M : Matrix3) (f : X → ℝ) (x : X) :
    matrixPair M (LStar f x) =
      ∑ i, ∑ j, (partial₂ i j f x * M i j - partial₂ i i f x * M j j) := by
  rw [matrixPair_comm]
  simp only [matrixPair, LStar, Matrix.of_apply, sub_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib, Fintype.sum_ite_eq]
  unfold laplace
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i j => partial₂ j j f x * M i i)]

theorem L_adjoint {V : X → Matrix3}
    (hV : ∀ i j, Weighted.LocalSobolev Ω 2 (fun x => V x i j)) (φ : 𝓓(Ω, ℝ)) :
    IntegralMatch (fun x => φ x * L Ω V x) (fun x => matrixPair (V x) (LStar φ x)) := by
  simp_rw [L, Finset.mul_sum, mul_sub, LStar_pair]
  exact IntegralMatch.sum fun i => IntegralMatch.sum fun j =>
    (weak_partial₂ (hV i j) i j φ).sub (weak_partial₂ (hV j j) i i φ)

def testVector (φ : Spatial → 𝓓(Ω, ℝ)) (x : X) : X := WithLp.toLp 2 (fun j => φ j x)

theorem D_adjoint {U : X → Matrix3}
    (hU : ∀ i j, Weighted.LocalSobolev Ω 1 (fun x => U x i j))
    (hs : ∀ᵐ x, (U x).IsSymm) (ht : ∀ᵐ x, (U x).trace = 0)
    (φ : Spatial → 𝓓(Ω, ℝ)) :
    IntegralMatch (fun x => ∑ j, φ j x * D Ω U x j)
      (fun x => matrixPair (U x) (DStar (testVector φ) x)) := by
  have H := IntegralMatch.sum fun j => IntegralMatch.sum fun i => weak_partial₁ (hU i j) i (φ j)
  have he : (fun x => ∑ j, ∑ i, -(partial₁ i (φ j) x * U x i j)) =ᵐ[volume]
      (fun x => matrixPair (U x) (DStar (testVector φ) x)) := by
    filter_upwards [hs, ht] with x hx hx'
    rw [matrixPair_DStar hx hx', Finset.sum_comm]
    simp only [Finset.sum_neg_distrib]
    apply congrArg Neg.neg
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  simp_rw [D_apply, Finset.mul_sum]
  exact ⟨H.left, H.right.congr he, H.eq.trans (integral_congr_ae he)⟩

end Curvature.Extension.Radial
