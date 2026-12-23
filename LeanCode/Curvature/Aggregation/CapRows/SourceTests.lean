import Curvature.Aggregation.CapRows.BasicRows
import Curvature.Aggregation.CapTransfer.TestPairs

/-!
# Testing each full source on the opposite cap

Theorem `st:p1-source:tests`. On every prepared pair and in both of its orders the rows
`C(LF) U(G)` and `C F U(L'G)` of the second null adjoint are absolutely integrable for the product
of `dV` with the frequencies, their spectral integrals are absolutely integrable in `dV`, and

* `|I[C(LF)U(G)]| ≤ K E (r⁻³ + Λ^(-1/12) r⁻²)`,
* `|I[C F U(L'G)]| ≤ K E (r⁻³ + Λ^(-1/6) r⁻²)`.

The products of the caps of `Lf` and `d_P f`, and of `f` and `d_P(Lf)`, on the two opposite caps are
bounded in `L¹(dV)` by `√Λ (1 + θ₀Λ^t)` with `t = 5/12` and `t = 1/3` (Lemma
`st:fd139-1:test-transport`). The vector `U/q²` is separated from the two caps, with the inverse
degree three. The constant is fixed before the datum.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Aggregation.CapRows

open Angular (Space Sphere)
open CapInputs CompactNormal
open CapTransfer (TestRow scalarSlots transferConstant transferConstant_nonneg)
open Optical Optical.AngularGeometry
open Optical.NormalData (Event)
open OrientedGram (secondRow)

/-- The powers of a test with the size `√Λ(1+θ₀Λ^t)` and the inverse degree three. -/
theorem test_cost {S Kg : ℝ} {G : ChartedSlab S Kg} {κ : PairConstants} (P : ScalarPair κ G)
    (t : ℝ) : P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-3:ℤ) *
      (√P.spectral.Λ * (1 + P.gap * P.spectral.Λ ^ t)) =
        P.r ^ (-3:ℤ) + P.spectral.Λ ^ (t - 1/2) * P.r ^ (-2:ℤ) := by
  have h₁ := P.degree_cost 3 (1/2)
  have h₂ := P.degree_cost 2 (t + 1/2)
  have h₃ : P.gap ^ (-2:ℤ) = P.gap ^ (-3:ℤ) * P.gap := by
    rw [← zpow_add_one₀ P.gap_pos.ne']
    norm_num
  rw [show (1/2 - 2 + ((3:ℤ) : ℝ) / 2 : ℝ) = 0 by norm_num,Real.rpow_zero,one_mul] at h₁
  rw [show (t + 1/2 - 2 + ((2:ℤ) : ℝ) / 2 : ℝ) = t - 1/2 by push_cast; ring,h₃,
    Real.rpow_add (ScalarPair.Λ_pos P.spectral)] at h₂
  rw [← h₁,← h₂,Real.sqrt_eq_rpow]
  ring

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {κ : ProductConstants}

/-- The spectral integral of a row is absolutely convergent at every point of the slab, and it is
absolutely integrable in `dV`, together with the integral of the absolute value of the density. -/
structure SpectralRow (d : PairDatum C κ) (B : Event → Space × Space → ℂ) : Prop where
  point : ∀ q : Event, q.1 ∈ Icc 0 d.S → Integrable (d.density B q) d.frequencies
  integral : Integrable (fun q => ∫ z, d.density B q z ∂d.frequencies) d.X.dV
  absolute : Integrable (fun q => ∫ z, ‖d.density B q z‖ ∂d.frequencies) d.X.dV

theorem _root_.Curvature.Aggregation.PairDatum.ConvergentRow.spectral {d : PairDatum C κ}
    {B : Event → Space × Space → ℂ} (h : d.ConvergentRow B) : SpectralRow d B where
  point := h.point
  integral := Integrable.integral_prod_left h.bulk
  absolute := Integrable.integral_norm_prod_left h.bulk

/-- The two products of the caps of a source and of the opposite gradient. -/
private theorem opposite_caps (C : PrefixChoices p) (κ : ProductConstants) : ∃ Ct : ℝ, 1 ≤ Ct ∧
    ∀ (d : PairDatum C κ) (m n : ℕ), let P := d.record
      (∫⁻ q, ‖P.A 0 P.frame 1 m (fun q θ => single (d.X.symbolRate d.pair.r q θ)) q‖ₑ *
        ‖P.A 1 P.frame 1 n (slopeArray P.frame d.f) q‖ₑ ∂d.X.dV ≤
          ENNReal.ofReal (P.D m * P.D n * P.E *
            (Ct * (√P.spectral.Λ * (1 + P.gap * P.spectral.Λ ^ (5/12 : ℝ)))))) ∧
      ∫⁻ q, ‖P.A 0 P.frame 1 m (fun q θ => single (d.f q θ)) q‖ₑ *
        ‖P.A 1 P.frame 1 n (slopeArray P.frame (d.X.symbolRate d.pair.r)) q‖ₑ ∂d.X.dV ≤
          ENNReal.ofReal (P.D m * P.D n * P.E *
            (Ct * (√P.spectral.Λ * (1 + P.gap * P.spectral.Λ ^ (1/3 : ℝ))))) := by
  by_cases hχ : ∀ x, ‖fderiv ℝ C.χ₀ x‖ ≤ κ.Ksh
  · obtain ⟨Ct,hCt,H⟩ := pair_products C κ hχ
    refine ⟨Ct,hCt,fun d m n => ?_⟩
    intro P
    have h (s : TestRow) := ((H d.field d.pair 0 (.inl rfl)).2 0 P.frame m n).2 s
      (T := s.array d.X d.pair.r P.frame) fun q hq θ _ => (TestRow.array_norm hq P.frame s θ).le
    have h₁ : scalarSlots (TestRow.gradient.first d.X d.pair.r 0) =
        fun q θ => single (d.X.symbolRate d.pair.r q θ) :=
      funext fun q => funext fun θ => congrArg single (source_rate d.X d.pair.r q θ)
    have h₂ := h .gradient
    have h₃ := h .rate
    rw [h₁] at h₂
    simp only [TestRow.factor,TestRow.exponent,one_mul] at h₂ h₃
    exact ⟨h₂,h₃⟩
  · exact ⟨1,le_rfl,fun d => absurd d.field.cutoff hχ⟩

/-- **Theorem `st:p1-source:tests`.** The rows `C(LF)U(G)` and `C F U(L'G)` of the second null
adjoint. The constant is fixed after the choices `C` of the prefix and the constants `κ` of the
records, before the datum. The opposite order is the datum `d.swap`. -/
theorem source_tests (C : PrefixChoices p) (κ : ProductConstants) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ d : PairDatum C κ,
      (d.ConvergentRow (fun q z => secondRow d.phase d.F d.F q z 2) ∧
        SpectralRow d (fun q z => secondRow d.phase d.F d.F q z 2) ∧
        ‖d.I fun q z => secondRow d.phase d.F d.F q z 2‖ ≤
          K * d.E * (d.r ^ (-3:ℤ) + d.Λ ^ (-1/12 : ℝ) * d.r ^ (-2:ℤ))) ∧
      d.ConvergentRow (fun q z => secondRow d.phase d.F d.F q z 3) ∧
        SpectralRow d (fun q z => secondRow d.phase d.F d.F q z 3) ∧
        ‖d.I fun q z => secondRow d.phase d.F d.F q z 3‖ ≤
          K * d.E * (d.r ^ (-3:ℤ) + d.Λ ^ (-1/6 : ℝ) * d.r ^ (-2:ℤ)) := by
  obtain ⟨Ct,hCt,H⟩ := opposite_caps C κ
  let k := transferConstant κ.toGeometryConstants (screenMonomial 2) slotContraction
  have hk : 0 ≤ k := transferConstant_nonneg _ _ _
  have hC : 0 ≤ Ct := zero_le_one.trans hCt
  refine ⟨1 + k * Ct,le_add_of_nonneg_right (mul_nonneg hk hC),fun d => ?_⟩
  let P := d.record
  have hr := d.sizes.2.1
  have hΛ (a : ℝ) : 0 ≤ d.Λ ^ a := Real.rpow_nonneg d.sizes.1.le a
  have e : d.record.E = d.E := d.record_eq.2.2.2.2.2.2.1
  have hc := (second_convergent d).1
  have f₀ := symbol_cylinder P.toGeometryPair
  have f₁ := cylinder_null f₀
  have hL (t : ℝ) : 0 ≤ Ct * (√P.spectral.Λ * (1 + P.gap * P.spectral.Λ ^ t)) :=
    mul_nonneg hC (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg zero_le_one
      (mul_nonneg P.gap_pos.le (hΛ t))))
  have hK (t : ℝ) : k * (P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (1 - 2 * (2:ℕ) : ℤ) *
      (P.E * (Ct * (√P.spectral.Λ * (1 + P.gap * P.spectral.Λ ^ t))))) ≤
        (1 + k * Ct) * d.E * (d.r ^ (-3:ℤ) + d.Λ ^ (t - 1/2) * d.r ^ (-2:ℤ)) := by
    have h₁ : P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-3:ℤ) *
        (√P.spectral.Λ * (1 + P.gap * P.spectral.Λ ^ t)) =
          d.r ^ (-3:ℤ) + d.Λ ^ (t - 1/2) * d.r ^ (-2:ℤ) := test_cost P.toScalarPair t
    have h₂ : 0 ≤ d.r ^ (-3:ℤ) + d.Λ ^ (t - 1/2) * d.r ^ (-2:ℤ) :=
      add_nonneg (zpow_nonneg hr.le _) (mul_nonneg (hΛ _) (zpow_nonneg hr.le _))
    calc _ = k * Ct * (d.E * (P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-3:ℤ) *
          (√P.spectral.Λ * (1 + P.gap * P.spectral.Λ ^ t)))) := by
          rw [show (1 - 2 * ((2:ℕ) : ℤ) : ℤ) = -3 by norm_num,← e]
          ring
      _ = k * Ct * (d.E * (d.r ^ (-3:ℤ) + d.Λ ^ (t - 1/2) * d.r ^ (-2:ℤ))) := by rw [h₁]
      _ ≤ _ := by
          rw [mul_assoc (1 + k * Ct)]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
            (mul_nonneg d.sizes.2.2.2.2 h₂)
  refine ⟨⟨hc 2,(hc 2).spectral,?_⟩,hc 3,(hc 3).spectral,?_⟩
  · have h₁ : d.I (fun q z => secondRow d.phase d.F d.F q z 2) =
        d.I (GeometricRows.rowSymbol fun q θ θ' => realRow d q θ θ' 1) :=
      d.I_congr fun q hq z hz => (rows_real hq hz).2.1
    rw [h₁]
    have h₂ := slot_row P.toGeometryPair (volume_measure P.toGeometryPair) P.frame f₁ f₀ 2
      (hL (5/12)) fun m n => (H d m n).1
    refine (h₂.2.trans (hK (5/12))).trans_eq ?_
    norm_num
  · have h₁ : d.I (fun q z => secondRow d.phase d.F d.F q z 3) =
        d.I (GeometricRows.rowSymbol fun q θ θ' => realRow d q θ θ' 2) :=
      d.I_congr fun q hq z hz => (rows_real hq hz).2.2.1
    rw [h₁]
    have h₂ := slot_row P.toGeometryPair (volume_measure P.toGeometryPair) P.frame f₀ f₁ 2
      (hL (1/3)) fun m n => (H d m n).2
    refine (h₂.2.trans (hK (1/3))).trans_eq ?_
    norm_num

end Curvature.Aggregation.CapRows
