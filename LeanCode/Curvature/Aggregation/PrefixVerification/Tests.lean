import Curvature.Aggregation.PrefixData.Parameters

/-!
# The numerical conditions of the verification

The ranges in the statement of `st:zp-s147:prepared-prefix` for the full parameters of
`st:fd147-3:parameters`. The separation threshold satisfies `r_* ≥ 1`, the numbers `H ≤ K ≤ A` are
at least one, the diameter bound satisfies `0 < d₀ ≤ 1/4` and `K d₀ < 1`, the aperture is within the
radius bounds of the angular assembly, the buffers and the shear comparison, with the two margins
of the angular theorem, and it satisfies the three further tests at `K`, `A` and `r_*`. The
separation factor lies in `(0,1]`.
-/

open Set
noncomputable section

universe u

namespace Curvature.Aggregation.PrefixVerification

open Initial.Annulus (Parameters)
open PrefixData (FullChoices)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The numerical conditions of the theorem hold for all full parameters. The bound of the aperture
by `(1-Kd₀)/(4K)` is another form of `K(d₀+4c_*) ≤ 1`. -/
theorem parameter_tests (G : FullChoices.{u} p) :
    let K := G.comparisons.K
    let a := G.comparisons.A
    let κ := G.cap.caps
    (1 ≤ G.r ∧ κ.r = G.r) ∧ (2 ≤ G.comparisons.H ∧ G.comparisons.H ≤ K ∧ 1 ≤ K ∧ K ≤ a) ∧
    (0 < κ.d₀ ∧ κ.d₀ ≤ G.tests.dIn ∧ G.tests.dIn ≤ 1/4 ∧ K * κ.d₀ < 1) ∧
    (0 < κ.c ∧ κ.c ≤ min G.tests.c G.cF ∧ κ.c ≤ G.cShear ∧ κ.c ≤ 1/512 ∧
      192 * G.tests.C₁ * Real.exp G.tests.Kr * κ.c ≤ G.r) ∧
    (κ.c ≤ min (1/8) (128 * K^2)⁻¹ ∧ 6 * (2 * max 1 (max a K)) * κ.c / G.r ≤ (100 * K^3)⁻¹ ∧
      K * (κ.d₀ + 4 * κ.c) ≤ 1 ∧ κ.c ≤ (1 - K * κ.d₀) / (4 * K)) ∧
    κ.c₀ ∈ Ioc (0:ℝ) 1 := by
  obtain ⟨⟨h₁,h₂,h₃,-,-⟩,-⟩ := G.comparisons.spec
  obtain ⟨t₁,t₂,t₃,t₄,t₅,t₆⟩ := G.tests_spec
  have hK : 1 ≤ G.comparisons.K := (one_le_two.trans h₁).trans h₂
  have hK₀ : 0 < G.comparisons.K := zero_lt_one.trans_le hK
  have hc : 0 < G.cap.caps.c := G.cap.caps.c_mem.1
  have t₇ : G.cap.caps.c ≤ min (min G.tests.c G.cF) (min G.cShear (1/512)) := t₅
  have hd : G.comparisons.K * G.cap.caps.d₀ + 4 * (G.comparisons.K * G.cap.caps.c) ≤ 1 :=
    le_trans (le_of_eq (by ring)) t₃
  have hp : 0 < G.comparisons.K * G.cap.caps.c := mul_pos hK₀ hc
  refine ⟨⟨G.one_le_r,t₄⟩,⟨h₁,h₂,hK,G.comparisons.K_le_A₀.trans G.comparisons.A₀_le_A⟩,
    ⟨G.cap.caps.d₀_mem.1,t₆,G.tests.dIn_mem.2,by linarith⟩,
    ⟨hc,t₇.trans (min_le_left _ _),t₇.trans ((min_le_right _ _).trans (min_le_left _ _)),
      t₇.trans ((min_le_right _ _).trans (min_le_right _ _)),G.cap.ray.trans_eq t₄⟩,
    ⟨t₁,t₄ ▸ t₂,t₃,?_⟩,G.cap.caps.c₀_mem⟩
  rw [le_div_iff₀ (by positivity)]
  linarith

end Curvature.Aggregation.PrefixVerification
