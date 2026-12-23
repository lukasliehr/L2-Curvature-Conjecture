import Curvature.Aggregation.CapRows.SourceTests
import Curvature.Aggregation.OrientedGram.PairRows
import Curvature.Aggregation.OrientedGram.SignedTest
import Curvature.Aggregation.PreparedPair.SpatialGrouping

/-!
# The ordered comparison with the angular gradient

Proposition `st:p1-geometry:rows`. For a signed test and an order `o ∈ 𝒟` let `Z_o = I_o[c₊F U(G)]`
and `X_o = I_o[C(VF)U(G)]`. The second identity of Lemma `st:p1-adjoint:identity` and the grouping
`C F[L',U]G + C H F U(G) = C F g_t(∇log n,U)L'G + FM/(λλ')` give
`Z_o - X_o = I_{o,0}[C F U(G)] - I_{o,S}[C F U(G)] + I_o[Cq(NF)U(G)] + I_o[C(LF)U(G)]
  + I_o[C F U(L'G)] + I_o[C F g_t(∇log n,U)L'G] + I_o[FM/(λλ')]`.
By Theorem `st:p1-source:tests` and Lemmas `st:fd137-2:basic-rows` and `st:fd137-2:spatial-rows` the
modulus of the right side is at most `(2K_S+4K_G)W_o`, with constants which are fixed before the
test. The signed term `X_o` is kept.
-/

open Set
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation.GeometricGradient

open Angular (Space Sphere)
open CapRows (basic_rows source_tests temporalRow)
open Optical.NormalData (Event)
open OrientedGram (firstRow secondRow secondTrace)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A}

/-- The difference `Z_o - X_o` of a prepared pair. The two last rows of the second identity are
grouped into the temporal commutator and the combined spatial row. -/
theorem difference_expansion {C : PrefixChoices p} {κ : ProductConstants} (d : PairDatum C κ)
    (h : d.Admissible d.X.dV d.spatialMultiplier) :
    (d.I fun q z => firstRow d.phase d.F d.F q z 2) -
        (d.I fun q z => secondRow d.phase d.F d.F q z 0) =
      d.It 0 (secondTrace d.phase d.F d.F) - d.It d.S (secondTrace d.phase d.F d.F) +
        (d.I fun q z => secondRow d.phase d.F d.F q z 1) +
        (d.I fun q z => secondRow d.phase d.F d.F q z 2) +
        (d.I fun q z => secondRow d.phase d.F d.F q z 3) +
        d.I (temporalRow d) + d.I d.spatialMultiplier := by
  have h₁ := d.pair_bounds.1.second
  rw [Fin.sum_univ_six] at h₁
  linear_combination h₁ + (PairDatum.commutator_integrals h).2

/-- The powers in the common kernel. For `0 ≤ η ≤ 1`, `Λ ≥ 1` and `r > 0` the bounds of the rows are
controlled by `r⁻³`, `Λ^(-1/12) r⁻²` and `Λ^(-1/2) r⁻¹`. -/
private theorem kernel_powers {η Λ r : ℝ} (hη : η ∈ Icc (0:ℝ) 1) (hΛ : 1 ≤ Λ) (hr : 0 < r) :
    η * (Λ ^ (-1/12 : ℝ) * r ^ (-3:ℤ)) ≤ r ^ (-3:ℤ) ∧
    Λ ^ (-1/6 : ℝ) * r ^ (-2:ℤ) ≤ Λ ^ (-1/12 : ℝ) * r ^ (-2:ℤ) := by
  have h₀ : 0 < Λ := zero_lt_one.trans_le hΛ
  have h₁ : Λ ^ (-1/12 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hΛ (by norm_num)
  have h₂ : 0 ≤ Λ ^ (-1/12 : ℝ) := Real.rpow_nonneg h₀.le _
  have h₃ : 0 ≤ r ^ (-3:ℤ) := zpow_nonneg hr.le _
  constructor
  · calc η * (Λ ^ (-1/12 : ℝ) * r ^ (-3:ℤ)) ≤ 1 * (1 * r ^ (-3:ℤ)) :=
          mul_le_mul hη.2 (mul_le_mul_of_nonneg_right h₁ h₃) (mul_nonneg h₂ h₃) zero_le_one
      _ = _ := by ring
  · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hΛ (by norm_num))
      (zpow_nonneg hr.le _)

/-- The comparison for a prepared pair, with the modulus of the difference. The constant `K_S` is
the one of the two source tests, and `K_G` is the sum of the constants of the basic rows and of the
combined spatial row. -/
theorem pair_comparison (C : PrefixChoices p) (κ : ProductConstants) :
    ∃ K_S K_G : ℝ, 0 ≤ K_S ∧ 0 ≤ K_G ∧ ∀ d : PairDatum C κ,
      ‖(d.I fun q z => firstRow d.phase d.F d.F q z 2) -
          d.I fun q z => secondRow d.phase d.F d.F q z 0‖ ≤
        (2 * K_S + 4 * K_G) * (d.E * commonKernel d.pair.j d.r) := by
  obtain ⟨K_S,hS,H⟩ := source_tests C κ
  obtain ⟨K_b,hb,H'⟩ := basic_rows C κ
  obtain ⟨K_s,hs,H''⟩ := PairDatum.spatial_rows C κ
  have hS₀ : 0 ≤ K_S := zero_le_one.trans hS
  have hb₀ : 0 ≤ K_b := zero_le_one.trans hb
  refine ⟨K_S,K_b + K_s,hS₀,add_nonneg hb₀ hs,fun d => ?_⟩
  obtain ⟨⟨-,-,a₁⟩,-,-,a₂⟩ := H d
  obtain ⟨⟨-,b₁⟩,⟨-,b₂⟩,-,b₃⟩ := H' d
  obtain ⟨c₀,c₁⟩ := H'' d
  obtain ⟨-,hr,-,-,hE⟩ := d.sizes
  obtain ⟨⟨-,-,hη⟩,-,-,-,-,-,-,-,-,-,hΛ⟩ := d.spec
  have hη' : d.η ∈ Icc (0:ℝ) 1 := ⟨hη.1.le,hη.2.trans (by norm_num)⟩
  obtain ⟨k₁,k₂⟩ := kernel_powers hη' hΛ hr
  have hΛ₀ : 0 < d.Λ := zero_lt_one.trans_le hΛ
  -- the three summands of the kernel
  obtain ⟨w₁,hw₁⟩ : ∃ w, w = d.r ^ (-3:ℤ) := ⟨_,rfl⟩
  obtain ⟨w₂,hw₂⟩ : ∃ w, w = d.Λ ^ (-1/12 : ℝ) * d.r ^ (-2:ℤ) := ⟨_,rfl⟩
  obtain ⟨w₃,hw₃⟩ : ∃ w, w = d.Λ ^ (-1/2 : ℝ) * d.r ^ (-1:ℤ) := ⟨_,rfl⟩
  have p₁ : 0 ≤ w₁ := hw₁ ▸ (zpow_pos hr _).le
  have p₂ : 0 ≤ w₂ := hw₂ ▸ (mul_pos (Real.rpow_pos_of_pos hΛ₀ _) (zpow_pos hr _)).le
  have p₃ : 0 ≤ w₃ := hw₃ ▸ (mul_pos (Real.rpow_pos_of_pos hΛ₀ _) (zpow_pos hr _)).le
  have hK : commonKernel d.pair.j d.r = w₁ + w₂ + w₃ := by
    rw [hw₁,hw₂,hw₃]
    rfl
  -- the bounds of the seven terms
  have t₁ := b₂ 0 (mem_insert _ _)
  have t₂ := b₂ d.S (mem_insert_of_mem _ (mem_singleton _))
  have t₃ : ‖d.I (temporalRow d)‖ ≤ K_b * d.E * w₁ :=
    b₃.trans (mul_le_mul_of_nonneg_left (k₁.trans_eq hw₁.symm) (mul_nonneg hb₀ hE))
  have t₄ : ‖d.I fun q z => secondRow d.phase d.F d.F q z 3‖ ≤ K_S * d.E * (w₁ + w₂) := by
    refine a₂.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hS₀ hE))
    rw [hw₁,hw₂]
    exact add_le_add le_rfl k₂
  have t₅ : ‖d.I d.spatialMultiplier‖ ≤ K_s * d.E * (w₁ + w₂) := by
    have h₁ : d.r ^ (-3:ℤ) + d.Λ ^ (-1/6 : ℝ) * d.r ^ (-2:ℤ) ≤ w₁ + w₂ := by
      rw [hw₁,hw₂]
      exact add_le_add le_rfl k₂
    calc _ ≤ K_s * d.E * d.η * (d.r ^ (-3:ℤ) + d.Λ ^ (-1/6 : ℝ) * d.r ^ (-2:ℤ)) := c₁
      _ ≤ K_s * d.E * 1 * (w₁ + w₂) := mul_le_mul (mul_le_mul_of_nonneg_left hη'.2
          (mul_nonneg hs hE)) h₁ (by positivity) (by positivity)
      _ = _ := by rw [mul_one]
  rw [← hw₁] at t₁ t₂
  rw [← hw₃] at b₁
  rw [← hw₁,← hw₂] at a₁
  rw [difference_expansion d c₀,hK]
  have hn {a b c d e f g : ℂ} : ‖a - b + c + d + e + f + g‖ ≤
      ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl))
          le_rfl)
  refine hn.trans ?_
  have q₁ := mul_nonneg hE p₁
  have q₂ := mul_nonneg hE p₂
  have q₃ := mul_nonneg hE p₃
  have m₁ := mul_nonneg hb₀ q₁
  have m₂ := mul_nonneg hb₀ q₂
  have m₃ := mul_nonneg hb₀ q₃
  have m₄ := mul_nonneg hs q₁
  have m₅ := mul_nonneg hs q₂
  have m₆ := mul_nonneg hs q₃
  have m₇ := mul_nonneg hS₀ q₃
  linarith [t₁,t₂,b₁,a₁,t₄,t₃,t₅]

/-- **Proposition `st:p1-geometry:rows`.** There are constants `K_S, K_G ≥ 0`, chosen after the
numerical choices of a signed test and before the test, such that
`Re Z_o ≤ Re X_o + (2K_S+4K_G)W_o` for every test and every order `o ∈ 𝒟`. -/
theorem gradient_comparison (C : PrefixChoices p) (κ : ProductConstants) :
    ∃ K_S K_G : ℝ, 0 ≤ K_S ∧ 0 ≤ K_G ∧ ∀ t : SignedTest C κ, ∀ o ∈ t.orders,
      (t.Z o).re ≤ (t.crossRow o).re + (2 * K_S + 4 * K_G) * t.W o := by
  obtain ⟨K_S,K_G,hS,hG,H⟩ := pair_comparison C κ
  refine ⟨K_S,K_G,hS,hG,fun t o ho => ?_⟩
  have h : ‖t.Z o - t.crossRow o‖ ≤ (2 * K_S + 4 * K_G) * t.W o := H (t.datum ho)
  have h₁ := (Complex.re_le_norm (t.Z o - t.crossRow o)).trans h
  rw [Complex.sub_re] at h₁
  linarith

end Curvature.Aggregation.GeometricGradient
