import Curvature.Extension.Radial.RightInverse.Testing.Weighted

/-!
# Single-convolution identities for the two constraints

Part 5, Theorem 25.6 (`sc:ce-radial:momentum-right-inverse`). The
compact and weighted source statements use the same matrix-valued
test. The latter follows directly from joint integrability on compact
output sets.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology RealInnerProductSpace

namespace Curvature.Extension.Radial

private theorem K₂_entry (d : Dir) (z : X) (r : ℝ) (i j : Spatial) :
    K₂ d z r i j = K₂ d z 1 i j * r := by
  simp [K₂_apply, mul_comm]

private theorem K₁_entry (d : Dir) (z r : X) (i j : Spatial) :
    K₁ d z r i j = ∑ k, kernelColumn d k z i j * r k := by
  simp only [K₁_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm (r _)]

theorem K₂_compact_test (d : Dir) {f : X → ℝ} (hf : Integrable f) (hK : HasCompactSupport f)
    {V : X → Matrix3}
    (hV : ∀ i j, (fun x ↦ V x i j) =ᵐ[volume] fun x ↦ ∫ y, K₂ d (x-y) (f y) i j)
    {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    IntegralMatch (fun x ↦ matrixPair (V x) (LStar φ x)) (fun y ↦ φ y * f y) := by
  refine K₂_test d f ?_ hV hφ hc
  intro i j A hA
  obtain ⟨hk, h0, hs, -⟩ := K₂_entries d i j
  have hi := homogeneous_locallyIntegrable (d := 2) (.inr rfl) hk h0 hs
  have he (q : X × X) : K₂ d (q.1-q.2) (f q.2) i j = K₂ d (q.1-q.2) 1 i j * f q.2 :=
    K₂_entry _ _ _ _ _
  simp_rw [he]
  exact compact_kernel_integrable hi hf hK A hA

theorem K₁_compact_test (d : Dir) {f : X → X} (hf : Integrable f) (hK : HasCompactSupport f)
    {U : X → Matrix3}
    (hU : ∀ i j, (fun x ↦ U x i j) =ᵐ[volume] fun x ↦ ∫ y, K₁ d (x-y) (f y) i j)
    {φ : X → X} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    IntegralMatch (fun x ↦ matrixPair (U x) (DStar φ x)) (fun y ↦ ⟪φ y, f y⟫) := by
  refine K₁_test d f ?_ hU hφ hc
  intro i j A hA
  simp_rw [K₁_entry]
  apply integrable_finsetSum
  intro k _
  obtain ⟨hk, h0, hs, -⟩ := K₁_entries d k i j
  have hi := homogeneous_locallyIntegrable (d := 1) (.inl rfl) hk h0 hs
  let L : X →L[ℝ] ℝ := EuclideanSpace.proj k
  exact compact_kernel_integrable hi (L.integrable_comp hf) (hK.comp_left (map_zero L)) A hA

theorem K₂_weighted_test (d : Dir) {f : X → ℝ}
    (hp : MemLp (fun x ↦ Classical.p x • f x) 2 volume)
    {V : X → Matrix3}
    (hV : ∀ i j, (fun x ↦ V x i j) =ᵐ[volume] fun x ↦ ∫ y, K₂ d (x-y) (f y) i j)
    {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    IntegralMatch (fun x ↦ matrixPair (V x) (LStar φ x)) (fun y ↦ φ y * f y) := by
  refine K₂_test d f ?_ hV hφ hc
  intro i j A hA
  obtain ⟨hk, h0, hs, -⟩ := K₂_entries d i j
  have he (q : X × X) : K₂ d (q.1-q.2) (f q.2) i j = K₂ d (q.1-q.2) 1 i j * f q.2 :=
    K₂_entry _ _ _ _ _
  simp_rw [he]
  exact weighted_kernel_integrable (g := 2) (.inr rfl) hk h0 hs hp A hA

theorem K₁_weighted_test (d : Dir) {f : X → X}
    (hp : MemLp (fun x ↦ Classical.p x • f x) 2 volume)
    {U : X → Matrix3}
    (hU : ∀ i j, (fun x ↦ U x i j) =ᵐ[volume] fun x ↦ ∫ y, K₁ d (x-y) (f y) i j)
    {φ : X → X} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    IntegralMatch (fun x ↦ matrixPair (U x) (DStar φ x)) (fun y ↦ ⟪φ y, f y⟫) := by
  refine K₁_test d f ?_ hU hφ hc
  intro i j A hA
  simp_rw [K₁_entry]
  apply integrable_finsetSum
  intro k _
  obtain ⟨hk, h0, hs, -⟩ := K₁_entries d k i j
  have hfk : MemLp (fun x ↦ Classical.p x • f x k) 2 volume :=
    by simpa only [map_smul] using! hp.continuousLinearMap_comp (EuclideanSpace.proj k : X →L[ℝ] ℝ)
  exact weighted_kernel_integrable (g := 1) (.inl rfl) hk h0 hs hfk A hA

end Curvature.Extension.Radial
