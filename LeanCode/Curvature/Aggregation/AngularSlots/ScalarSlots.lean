import Curvature.Aggregation.AngularSlots.Lift
import Curvature.Aggregation.Lengths

/-!
# Weighted scalar slots on the two physical caps

Lemma `st:a29-s144:scalar-slots`. The caps `A_ν^k[b^r f;v_i]` with `|r| ≤ 3` and `i = 0,1,2` are
bounded in `L^p(dμ₄)`, `2 ≤ p ≤ ∞`, by `D_k e γ_ν Λ^(1-2/p)` and along the rays of the centre by
`D_k e γ_ν`. The first bound interpolates between the `L²` input and the pointwise bound of the
bulk lift for `|b^r f| ≤ 8 C₀ e`. The constant is `512 C₀`.
-/

open Filter Set MeasureTheory Metric
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Aggregation.CapInputs.ScalarPair

open Angular (Space Sphere σ)
open Optical Optical.AngularGeometry
open Optical.NormalData (Event)
open TransportCap (Plane SliceFrame rank)

variable {S Kg : ℝ} {κ : PairConstants} {G : ChartedSlab S Kg} (P : ScalarPair κ G) (m : Fin 2)

/-- The weight `W_σ(k) = D_k e γ_σ` of a cap of rank `k`. -/
def W (k : ℕ) : ℝ := P.D k * P.symbol.e * P.γ m

theorem W_nonneg (k : ℕ) : 0 ≤ P.W m k :=
  mul_nonneg (mul_nonneg (P.D_pos k).le P.symbol.e_pos.le) (P.γ_nonneg m)

/-- The weighted symbols `b^r f` with `|r| ≤ 3` are bounded by `8 C₀ e` for the angles of the
caps. -/
theorem weighted_le {q : Event} (hq : q.1 ∈ Icc 0 S) {θ : Sphere} (hθ : θ ∈ P.B m) {r : ℤ}
    (hr : r ∈ Icc (-3:ℤ) 3) : ‖P.symbol.weighted r q θ‖ ≤ 8 * κ.single.C * P.symbol.e := by
  have h₁ := G.lapse_power hq θ hr
  have h₂ := (P.cap m).estimates.sup_le q hq θ hθ
  have h₃ : ‖P.symbol.weighted r q θ‖ = G.phase.b q θ ^ r * |P.symbol.f q θ| := by
    rw [SymbolData.weighted,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos h₁.1]
  rw [h₃]
  exact (mul_le_mul h₁.2 h₂ (abs_nonneg _) (by norm_num)).trans_eq (by ring)

/-- The scalar caps are Borel on the slab. -/
theorem scalar_borel (e : SliceFrame G.slab) (i : ℤ) (k : ℕ) (r : ℤ) :
    Measurable ((Icc 0 S ×ˢ univ).restrict (P.A m e i k (P.symbol.weighted r))) :=
  ((P.cap m).cap_borel e (-i) k ((P.cap m).weighted_borel e P.symbol r)).1

theorem scalar_strongly (e : SliceFrame G.slab) (i : ℤ) (k : ℕ) (r : ℤ) :
    AEStronglyMeasurable (P.A m e i k (P.symbol.weighted r)) G.dV :=
  slab_strongly G.dV_mem (P.scalar_borel m e i k r)

/-- The pointwise bound of the scalar caps. -/
theorem scalar_top (e : SliceFrame G.slab) {i : ℤ} (hi : i ∈ Icc (0:ℤ) 2) (k : ℕ) {r : ℤ}
    (hr : r ∈ Icc (-3:ℤ) 3) : eLpNorm (P.A m e i k (P.symbol.weighted r)) ⊤ G.dV ≤
      ENNReal.ofReal (512 * κ.single.C * P.W m k * P.spectral.Λ) := by
  have h₁ := P.lift_bulk m e k hi ((P.cap m).weighted_borel e P.symbol r) (p := ⊤) le_top
  have hC : 0 ≤ 8 * κ.single.C * P.symbol.e := by
    have := zero_le_one.trans κ.single.one_le_C
    have := P.symbol.e_pos.le
    positivity
  have h₂ : ⨆ θ ∈ P.B m, eLpNorm (fun q => P.symbol.weighted r q θ) ⊤ G.dV ≤
      ENNReal.ofReal (8 * κ.single.C * P.symbol.e) := by
    refine iSup₂_le fun θ hθ => ?_
    rw [eLpNorm_exponent_top]
    refine eLpNormEssSup_le_of_ae_enorm_bound (G.dV_mem.mono fun q hq => ?_)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (P.weighted_le m hq hθ hr)
  refine (h₁.2.1.trans (h₁.1.trans (mul_le_mul' le_rfl h₂))).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by
    have := (P.D_pos k).le
    have := P.γ_nonneg m
    have := (Λ_pos P.spectral).le
    positivity)]
  congr 1
  rw [W]
  ring

/-- Lemma `st:a29-s144:scalar-slots`. The scalar caps of both centres, for all ranks, the three
radial data and the lapse powers `-3,…,3`. At `p = ∞` the exponent `1-2/p` is one. -/
theorem scalar_slots (e : SliceFrame G.slab) {i : ℤ} (hi : i ∈ Icc (0:ℤ) 2) (k : ℕ) {r : ℤ}
    (hr : r ∈ Icc (-3:ℤ) 3) :
    (∀ p : ℝ≥0∞, 2 ≤ p → eLpNorm (P.A m e i k (P.symbol.weighted r)) p G.dV ≤
      ENNReal.ofReal (512 * κ.single.C * P.W m k * P.spectral.Λ ^ (1 - 2 / p.toReal))) ∧
    G.ray (P.ν m) (P.A m e i k (P.symbol.weighted r)) ≤
      ENNReal.ofReal (512 * κ.single.C * P.W m k) := by
  have hC : 1 ≤ 512 * κ.single.C := by linarith [κ.single.one_le_C]
  have hW := P.W_nonneg m k
  have hΛ := Λ_pos P.spectral
  have h₂ : eLpNorm (P.A m e i k (P.symbol.weighted r)) 2 G.dV ≤ ENNReal.ofReal (P.W m k) :=
    (P.bounds m).bulk e i hi k r hr
  refine ⟨fun p hp => ?_,((P.bounds m).ray e i hi k r hr).trans
    (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hW hC))⟩
  by_cases ht : p = ⊤
  · rw [ht,ENNReal.toReal_top,div_zero,sub_zero,Real.rpow_one]
    exact P.scalar_top m e hi k hr
  have hr₂ : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono ht hp
  have hr₀ : 0 < p.toReal := by linarith
  have hm : MemLp (P.A m e i k (P.symbol.weighted r)) 2 G.dV :=
    ⟨P.scalar_strongly m e i k r,h₂.trans_lt ENNReal.ofReal_lt_top⟩
  have hM : 0 ≤ 512 * κ.single.C * P.W m k * P.spectral.Λ :=
    mul_nonneg (mul_nonneg (zero_le_one.trans hC) hW) hΛ.le
  have ht₁ : ∀ᵐ q ∂G.dV, ‖P.A m e i k (P.symbol.weighted r) q‖ ≤
      512 * κ.single.C * P.W m k * P.spectral.Λ := by
    have h := P.scalar_top m e hi k hr
    rw [eLpNorm_exponent_top] at h
    filter_upwards [ae_le_eLpNormEssSup (f := P.A m e i k (P.symbol.weighted r)) (μ := G.dV)]
      with q hq
    exact (ENNReal.ofReal_le_ofReal_iff hM).mp ((ofReal_norm _).trans_le (hq.trans h))
  have h₃ := (bounded_lp hm hM ht₁ hr₂).2
  rw [ENNReal.ofReal_toReal ht] at h₃
  refine (ENNReal.rpow_le_rpow_iff hr₀).mp (h₃.trans ?_)
  have h₄ : (P.W m k * P.spectral.Λ ^ (1 - 2 / p.toReal)) ^ p.toReal =
      (P.W m k * P.spectral.Λ) ^ (p.toReal - 2) * P.W m k ^ 2 := by
    rw [Real.mul_rpow hW (Real.rpow_nonneg hΛ.le _),Real.mul_rpow hW hΛ.le,← Real.rpow_mul hΛ.le,
      show (1 - 2 / p.toReal) * p.toReal = p.toReal - 2 by field_simp]
    rcases hW.eq_or_lt with h | h
    · rw [← h,Real.zero_rpow hr₀.ne']
      simp
    · rw [show p.toReal = (p.toReal - 2) + 2 by ring,Real.rpow_add h]
      norm_num
      ring
  have h₅ : (512 * κ.single.C * P.W m k * P.spectral.Λ) ^ (p.toReal - 2) * P.W m k ^ 2 ≤
      (512 * κ.single.C * P.W m k * P.spectral.Λ ^ (1 - 2 / p.toReal)) ^ p.toReal := by
    rw [mul_assoc (512 * κ.single.C),mul_assoc (512 * κ.single.C),
      Real.mul_rpow (zero_le_one.trans hC) (mul_nonneg hW hΛ.le),
      Real.mul_rpow (zero_le_one.trans hC) (mul_nonneg hW (Real.rpow_nonneg hΛ.le _)),h₄,mul_assoc]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hC (by linarith))
      (mul_nonneg (Real.rpow_nonneg (mul_nonneg hW hΛ.le) _) (sq_nonneg _))
  calc ENNReal.ofReal ((512 * κ.single.C * P.W m k * P.spectral.Λ) ^ (p.toReal - 2)) *
        eLpNorm (P.A m e i k (P.symbol.weighted r)) 2 G.dV ^ 2 ≤
      ENNReal.ofReal ((512 * κ.single.C * P.W m k * P.spectral.Λ) ^ (p.toReal - 2)) *
        ENNReal.ofReal (P.W m k) ^ 2 := by gcongr
    _ = ENNReal.ofReal ((512 * κ.single.C * P.W m k * P.spectral.Λ) ^ (p.toReal - 2) *
        P.W m k ^ 2) := by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hM _),ENNReal.ofReal_pow hW]
    _ ≤ ENNReal.ofReal ((512 * κ.single.C * P.W m k *
        P.spectral.Λ ^ (1 - 2 / p.toReal)) ^ p.toReal) := ENNReal.ofReal_le_ofReal h₅
    _ = _ := (ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hC) hW)
        (Real.rpow_nonneg hΛ.le _)) hr₀.le).symm

end Curvature.Aggregation.CapInputs.ScalarPair
