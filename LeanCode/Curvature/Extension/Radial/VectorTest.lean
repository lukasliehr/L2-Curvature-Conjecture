import Curvature.Extension.Radial.Profiles

/-!
# The vector ray identity

Two compactly supported integrations by parts in the profile variable
move the derivatives to the strain. Rescaling produces the factor `t²`.
The minus sign in the adjoint cancels the one from the third ray derivative.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology Distributions RealInnerProductSpace

noncomputable section

namespace Curvature.Extension.Radial

open Sobolev

variable {v : X → X}

theorem DStar_compact (hk : HasCompactSupport v) (i j : Spatial) :
    HasCompactSupport (fun x => DStar v x i j) := by
  apply HasCompactSupport.of_support_subset_isCompact (show IsCompact (tsupport v) from hk)
  refine Function.support_subset_iff'.mpr ?_
  intro x hx
  have H (a b : Spatial) : jac v x a b = 0 := by
    have he : (fun y => v y b) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [isClosed_tsupport v |>.isOpen_compl |>.mem_nhds hx] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy]
      rfl
    simp only [jac, Matrix.of_apply, partial₁, he.fderiv_eq (𝕜 := ℝ)]
    simp
  simp [DStar, strain, project, H, Matrix.trace, Matrix.diag_apply]

theorem DStar_smooth (hv : ContDiff ℝ ∞ v) (i j : Spatial) :
    ContDiff ℝ ∞ (fun x => DStar v x i j) :=
  (strain_smooth hv i j).neg

theorem transfer_two {A B : X → ℝ} (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) (hk : HasCompactSupport B) (μ ν : Spatial) (t : ℝ) :
    IntegralMatch (fun z => partial₂ μ ν B z * A (t • z))
      (fun z => B z * (t ^ 2 * partial₂ μ ν A (t • z))) := by
  let φ : 𝓓((⊤ : Weighted.Region), ℝ) := ⟨B, hB, hk, subset_univ _⟩
  let F (z : X) := A (t • z)
  have hc : ContDiff ℝ ∞ F := hA.comp (by fun_prop)
  have H := hasWeakDeriv_directional (Ω := (⊤ : Weighted.Region)) (μ := volume)
    hc.contDiffOn [basisVector μ, basisVector ν]
  have ht : (testD [basisVector μ, basisVector ν] φ : X → ℝ) = partial₂ μ ν B :=
    (directional_testD _ _).symm
  have hf : directional [basisVector μ, basisVector ν] F =
      fun z => t ^ 2 * partial₂ μ ν A (t • z) := by
    simpa only [zero_add, List.length_cons, List.length_nil] using!
      directional_affine hA [basisVector μ, basisVector ν] 0 t
  have hl := integrable_test_smul H.source (testD [basisVector μ, basisVector ν] φ)
  have hr := integrable_test_smul H.target φ
  have he := H.equation φ
  rw [ht] at hl
  rw [hf] at hr
  rw [ht, hf] at he
  norm_num [smul_eq_mul] at he
  exact ⟨hl, hr, he.symm⟩

private theorem exchange (f : Spatial → Spatial → Spatial → Spatial → ℝ) :
    (∑ i, ∑ j, ∑ μ, ∑ ν, f i j μ ν) = ∑ μ, ∑ ν, ∑ i, ∑ j, f i j μ ν := by
  let G (a b : Spatial × Spatial) := f a.1 a.2 b.1 b.2
  simpa only [Fintype.sum_prod_type, G] using
    (Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := G))

theorem vectorProfile_pair (d : Dir) (k : Spatial) (z : X) (v : X → X) (x : X) :
    matrixPair (vectorProfile d k z) (DStar v x) =
      -(1 / 2 : ℝ) * ∑ μ, ∑ ν, ∑ i, ∑ j,
        partial₂ μ ν (cubicTest d k μ ν i j) z * strain v x i j := by
  simp only [matrixPair, vectorProfile, DStar, Matrix.of_apply, Matrix.neg_apply, mul_neg,
    mul_assoc, Finset.sum_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, vectorTerm]
  rw [exchange, neg_mul]

theorem vectorProfile_transfer (d : Dir) (k : Spatial) (hv : ContDiff ℝ ∞ v) (t : ℝ) :
    IntegralMatch (fun z => matrixProduct 0 (vectorProfile d k) (DStar v) (t,z))
      (fun z => -(1 / 2 : ℝ) * (t ^ 2 * density d z * directional [z,z,z]
        (fun y => v y k) (t • z))) := by
  let A (μ ν i j : Spatial) (z : X) :=
    partial₂ μ ν (cubicTest d k μ ν i j) z * strain v (t • z) i j
  let B (μ ν i j : Spatial) (z : X) :=
    cubicTest d k μ ν i j z * (t ^ 2 * partial₂ μ ν (fun y => strain v y i j) (t • z))
  have h (μ ν i j) : IntegralMatch (A μ ν i j) (B μ ν i j) :=
    transfer_two (strain_smooth hv i j) (cubicTest_smooth d k μ ν i j)
      (compact_of_profile (cubicTest_support d k μ ν i j)) μ ν t
  have H := IntegralMatch.sum fun μ => IntegralMatch.sum fun ν =>
    IntegralMatch.sum fun i => IntegralMatch.sum fun j => h μ ν i j
  have hL (z : X) : matrixProduct 0 (vectorProfile d k) (DStar v) (t,z) =
      -(1 / 2 : ℝ) * ∑ μ, ∑ ν, ∑ i, ∑ j, A μ ν i j z := by
    simp only [matrixProduct, pow_zero, one_mul, A, vectorProfile_pair]
  have hR (z : X) : t ^ 2 * density d z * directional [z,z,z] (fun y => v y k) (t • z) =
      ∑ μ, ∑ ν, ∑ i, ∑ j, B μ ν i j z := by
    rw [third_from_strain hv]
    simp only [matrixPair, Matrix.of_apply, Finset.mul_sum, B, cubicTest]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hL, hR]
  exact ⟨H.left.const_mul _, H.right.const_mul _, by rw [integral_const_mul,
    integral_const_mul, H.eq]⟩

def thirdProduct (d : Dir) (h : X → ℝ) (p : ℝ × X) : ℝ :=
  p.1 ^ 2 * density d p.2 * directional [p.2,p.2,p.2] h (p.1 • p.2)

theorem thirdProduct_integrable (d : Dir) {h : X → ℝ} (hh : ContDiff ℝ ∞ h)
    (hk : HasCompactSupport h) :
    Integrable (thirdProduct d h) (positiveLine.prod volume) := by
  obtain ⟨R, _, hR⟩ := Sobolev.exists_support_radius hk
  have hc : Continuous (thirdProduct d h) := by
    unfold thirdProduct
    simp_rw [third_expansion hh]
    have h₁ := (density_smooth d).continuous
    have h₂ (l i j : Spatial) := (directional_contDiff hh
      [basisVector l, basisVector i, basisVector j]).continuous
    fun_prop
  have hs : HasCompactSupport (thirdProduct d h) := by
    apply ray_product_compact (J := fun t z => t ^ 2 * density d z * directional [z,z,z] h (t • z))
      (d := d) (R := R)
    intro t z ht
    have hz : density d z ≠ 0 := by intro H; simp [H] at ht
    have hv : directional [z,z,z] h (t • z) ≠ 0 := by intro H; simp [H] at ht
    exact ⟨mem_closedBall_iff_norm.mp (density_support d (subset_tsupport _ hz)),
      mem_closedBall_zero_iff.mp (hR (directional_support _ (subset_tsupport _ hv)))⟩
  exact (hc.integrable_of_hasCompactSupport
    (μ := (volume : Measure ℝ).prod (volume : Measure X)) hs).mono_measure
    (Measure.prod_mono Measure.restrict_le_self le_rfl)

theorem thirdProduct_integral (d : Dir) {h : X → ℝ} (hh : ContDiff ℝ ∞ h)
    (hk : HasCompactSupport h) :
    (∫ p, thirdProduct d h p ∂positiveLine.prod volume) = -2 * h 0 := by
  rw [integral_prod_symm _ (thirdProduct_integrable d hh hk)]
  have he (z : X) : (∫ t, thirdProduct d h (t, z) ∂positiveLine) = density d z * (-2 * h 0) := by
    have h₁ (t : ℝ) : thirdProduct d h (t, z) =
        density d z * (t ^ 2 * directional [z,z,z] h (t • z)) := by
      unfold thirdProduct
      dsimp only
      ring
    simp_rw [h₁]
    rw [integral_const_mul]
    by_cases hz : density d z = 0
    · simp [hz]
    have h₀ := (norm_bounds (mem_closedBall_iff_norm.mp
      (density_support d (subset_tsupport _ hz)))).1
    rw [(ray_two_three hh hk h₀).2]
  simp_rw [he]
  rw [integral_mul_const, density_mass, one_mul]

theorem kernelColumn_pairing (d : Dir) (k : Spatial) (hv : ContDiff ℝ ∞ v)
    (hk : HasCompactSupport v) :
    Integrable (fun x => matrixPair (kernelColumn d k x) (DStar v x)) ∧
    (∫ x, matrixPair (kernelColumn d k x) (DStar v x)) = v 0 k := by
  have hJ (i j) := (DStar_smooth hv i j).continuous
  have hB := vectorProfile_compact d k
  have hi := matrixProduct_integrable hB hJ (DStar_compact hk) 0
  obtain ⟨hl, he⟩ := matrixRay_pairing hB hJ (DStar_compact hk) (by norm_num : (-3 : ℤ) + 3 = (↑(0 : ℕ)))
  let f (z : X) := v z k
  have hf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have hf' : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (show IsCompact (tsupport v) from hk)
    refine Function.support_subset_iff'.mpr ?_
    intro z hz
    unfold f
    rw [image_eq_zero_of_notMem_tsupport hz]
    rfl
  refine ⟨hl, he.trans ?_⟩
  rw [integral_prod _ hi]
  have h (t : ℝ) : (∫ z, matrixProduct 0 (vectorProfile d k) (DStar v) (t,z)) =
      -(1 / 2 : ℝ) * ∫ z, thirdProduct d f (t,z) := by
    rw [← integral_const_mul]
    exact (vectorProfile_transfer d k hv t).eq
  simp_rw [h]
  rw [integral_const_mul, ← integral_prod _ (thirdProduct_integrable d hf hf'),
    thirdProduct_integral d hf hf']
  unfold f
  ring

theorem K₁_matrixPair (d : Dir) (x w : X) (A : Matrix3) :
    matrixPair (K₁ d x w) A = ∑ k, w k * matrixPair (kernelColumn d k x) A := by
  rw [K₁_apply]
  simp only [matrixPair, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- The order-one kernel recovers the tested vector at the origin with Euclidean
pairing. The matrix output is symmetric and trace-free at every point. -/
theorem K₁_pairing (d : Dir) (w : X) (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v) :
    Integrable (fun x => matrixPair (K₁ d x w) (DStar v x)) ∧
    (∫ x, matrixPair (K₁ d x w) (DStar v x)) = ⟪w, v 0⟫ := by
  simp_rw [K₁_matrixPair]
  have H (k) (_ : k ∈ Finset.univ) := (kernelColumn_pairing d k hv hk).1.const_mul (w k)
  refine ⟨integrable_finsetSum _ H, ?_⟩
  rw [integral_finsetSum _ H]
  simp_rw [integral_const_mul, fun k => (kernelColumn_pairing d k hv hk).2]
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

end Curvature.Extension.Radial
