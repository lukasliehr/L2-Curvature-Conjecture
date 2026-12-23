import Curvature.Aggregation.AngularSlots.Split

/-!
# Single weighted slots

Lemma `st:fd144-1:single-slots`. The caps of `b^r` times `f`, `τf, χf, df, ζf, αf`, `d_P f` and
`Nf`, on either cap, for `0 ≤ i ≤ 2`, every rank and `|r| ≤ 3`. The bounds are multiples of
`W_σ = D_m e γ_σ` with one constant, which depends only on the constants of the datum. The
coefficients are split at the centre. The own `L²` norm of the residual is at most `C η e δ` for
`τ, χ, d` and at most `C η e δ^(1/2)` for `ζ, α`.
-/

open Filter Set MeasureTheory Metric Module
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere σ)
open Optical Optical.AngularGeometry
open Optical.NormalData (Event)
open TransportCap (SliceFrame)

variable {S Kg : ℝ}

/-- The constant of Lemma `st:fd144-1:single-slots`. -/
def GeometryConstants.slot (κ : GeometryConstants) (Kg : ℝ) : ℝ :=
  512 * κ.single.C + κ.K₁ * √(2 * Kg) +
    512 * √(1 + |κ.ℓ|) * κ.K₁ * (κ.single.C + κ.K₁ * (4 * κ.single.K + 1) + 1)

namespace ChartedSlab

variable (G : ChartedSlab S Kg)

/-- The power `b^r` of the null lapse with complex values. -/
def lapseFactor (r : ℤ) (q : Event) (θ : Sphere) : ℂ := ((G.phase.b q θ ^ r : ℝ) : ℂ)

theorem lapseFactor_borel (r : ℤ) : JointBorel S (G.lapseFactor r) := by
  have h : JointBorel S G.phase.b :=
    TransportCap.joint_borel (Optical.PhaseSlab.joint_b (P := G.phase))
  exact Complex.measurable_ofReal.comp (h.pow_const r)

theorem lapseFactor_le {q : Event} (hq : q.1 ∈ Icc 0 S) (θ : Sphere) {r : ℤ}
    (hr : r ∈ Icc (-3:ℤ) 3) : ‖G.lapseFactor r q θ‖ₑ ≤ ENNReal.ofReal 8 := by
  have h := G.lapse_power hq θ hr
  rw [← ofReal_norm,lapseFactor,Complex.norm_real,Real.norm_of_nonneg h.1.le]
  exact ENNReal.ofReal_le_ofReal h.2

end ChartedSlab

namespace GeometryPair

variable {κ : GeometryConstants} {G : ChartedSlab S Kg} (P : GeometryPair κ G) (m : Fin 2)

/-! ### The amplitude and the residuals -/

theorem K₁_pos (_P : GeometryPair κ G) : 0 < κ.K₁ := zero_lt_one.trans_le κ.one_le_K₁

/-- `|f| ≤ K₁ e χ₀` on the caps. -/
theorem symbol_cutoff {q : Event} (hq : q.1 ∈ Icc 0 S) {θ : Sphere} (hθ : θ ∈ P.B m) :
    |P.symbol.f q θ| ≤ κ.K₁ * P.symbol.e * P.symbol.χ₀ q.2 := by
  have h₁ := (P.geometry m).trace q hq θ hθ
  have h₂ : |G.phase.b q θ - 1| ≤ 1 / 64 := (G.near q hq θ).trans (by norm_num)
  have h₃ := (P.symbol.mem q.2).1
  have h₄ : P.symbol.f q θ =
    P.symbol.χ₀ q.2 * PhaseSlab.tau G.phase q θ * (G.phase.b q θ - 1) ^ P.symbol.p := rfl
  rw [h₄,abs_mul,abs_mul,abs_pow,abs_of_nonneg h₃,SymbolData.e]
  have h₅ := pow_le_pow_left₀ (abs_nonneg _) h₂ P.symbol.p
  have h₆ : 0 ≤ κ.K₁ * P.symbol.η := mul_nonneg P.K₁_pos.le P.symbol.η_mem.1.le
  calc P.symbol.χ₀ q.2 * |PhaseSlab.tau G.phase q θ| * |G.phase.b q θ - 1| ^ P.symbol.p
      ≤ P.symbol.χ₀ q.2 * (κ.K₁ * P.symbol.η) * (1 / 64) ^ P.symbol.p := by gcongr
    _ = _ := by ring

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {r : ℤ} (hr : r ∈ Icc (-3:ℤ) 3)
include hr

theorem weighted_cutoff {q : Event} (hq : q.1 ∈ Icc 0 S) {θ : Sphere} (hθ : θ ∈ P.B m) :
    ‖P.symbol.weighted r q θ‖ ≤ 8 * κ.K₁ * P.symbol.e * P.symbol.χ₀ q.2 := by
  have h₁ := G.lapse_power hq θ hr
  have h₃ : ‖P.symbol.weighted r q θ‖ = G.phase.b q θ ^ r * |P.symbol.f q θ| := by
    rw [SymbolData.weighted,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos h₁.1]
  rw [h₃]
  exact (mul_le_mul h₁.2 (P.symbol_cutoff m hq hθ) (abs_nonneg _) (by norm_num)).trans_eq (by ring)

/-- Own norms with the amplitude. -/
theorem own_weighted (Z : Event → Sphere → W) (d : ℝ≥0∞) :
    G.own (P.B m) d (fun q θ => P.symbol.weighted r q θ • Z q θ) ≤
      ENNReal.ofReal (8 * κ.single.C * P.symbol.e) * G.own (P.B m) d Z :=
  G.own_scale fun q hq θ hθ => by
    rw [enorm_smul]
    exact mul_le_mul' ((ofReal_norm _).symm.trans_le
      (ENNReal.ofReal_le_ofReal (P.weighted_le m hq hθ hr))) le_rfl

/-- Own norms with the amplitude and the cutoff. -/
theorem own_cutoff (Z : Event → Sphere → W) (d : ℝ≥0∞) :
    G.own (P.B m) d (fun q θ => P.symbol.weighted r q θ • Z q θ) ≤
      ENNReal.ofReal (8 * κ.K₁ * P.symbol.e) *
        G.own (P.B m) d fun q θ => (P.symbol.χ₀ q.2 : ℂ) • Z q θ :=
  G.own_scale fun q hq θ hθ => by
    rw [← ofReal_norm,← ofReal_norm,norm_smul,norm_smul,Complex.norm_real,
      Real.norm_of_nonneg (P.symbol.mem q.2).1,← ENNReal.ofReal_mul (mul_nonneg
        (mul_nonneg (by norm_num) P.K₁_pos.le) P.symbol.e_pos.le),← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (P.weighted_cutoff m hr hq hθ)
      (norm_nonneg _))

omit hr in
/-- The powers of `Λ` in the residuals, with `√Λ δ = c_*`. -/
theorem residual_powers : √P.spectral.Λ * P.δ ≤ 1 ∧
    √P.spectral.Λ * √P.δ ≤ P.spectral.Λ ^ (1 / 4 : ℝ) ∧ P.δ ≤ √P.δ ∧ 0 ≤ P.δ ∧
      1 ≤ P.spectral.Λ ^ (1 / 4 : ℝ) := by
  have h₁ := ScalarPair.one_le_Λ P.spectral
  have h₂ : 0 < √P.spectral.Λ := Real.sqrt_pos.mpr (zero_lt_one.trans_le h₁)
  have h₃ : 1 ≤ √P.spectral.Λ := Real.one_le_sqrt.mpr h₁
  have h₄ : √P.spectral.Λ * P.δ = P.spectral.c := by
    rw [ScalarPair.δ]
    field_simp
  have h₅ : 0 ≤ P.δ := div_nonneg P.spectral.c_pos.le h₂.le
  have h₆ : P.δ ≤ 1 := (div_le_one h₂).mpr (P.spectral.c_le.trans h₃)
  refine ⟨h₄.trans_le P.spectral.c_le,?_,?_,h₅,Real.one_le_rpow h₁ (by norm_num)⟩
  · rw [show (1 / 4 : ℝ) = 1 / 2 * (1 / 2) by norm_num,Real.rpow_mul (zero_le_one.trans h₁),
      ← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,← Real.sqrt_mul (zero_le_one.trans h₁)]
    refine Real.sqrt_le_sqrt ?_
    have h₇ : P.spectral.Λ * P.δ = √P.spectral.Λ * P.spectral.c := by
      rw [← h₄,← mul_assoc,Real.mul_self_sqrt (zero_le_one.trans h₁)]
    rw [h₇]
    exact mul_le_of_le_one_right h₂.le P.spectral.c_le
  · refine Real.le_sqrt_of_sq_le ?_
    rw [sq]
    exact mul_le_of_le_one_right h₅ h₆

omit hr in
/-- The contribution of a residual with the own norm `8 a e x`. -/
theorem residual_real {a x y : ℝ} (ha : 0 ≤ a) (hx : √P.spectral.Λ * x ≤ y) (k : ℕ) :
    64 * √(1 + |κ.ℓ|) * (P.D k * P.γ m * √P.spectral.Λ) * (8 * a * P.symbol.e * x) ≤
      512 * √(1 + |κ.ℓ|) * a * (P.W m k * y) := by
  have h : 0 ≤ 512 * √(1 + |κ.ℓ|) * a * P.W m k :=
    mul_nonneg (by positivity) (P.W_nonneg m k)
  calc _ = 512 * √(1 + |κ.ℓ|) * a * P.W m k * (√P.spectral.Λ * x) := by
        rw [ScalarPair.W]
        ring
    _ ≤ 512 * √(1 + |κ.ℓ|) * a * P.W m k * y := mul_le_mul_of_nonneg_left hx h
    _ = _ := by ring

omit hr in
theorem lift_nonneg (k : ℕ) :
    0 ≤ 64 * √(1 + |κ.ℓ|) * (P.D k * P.γ m * √P.spectral.Λ) :=
  mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (P.D_pos k).le (P.γ_nonneg m))
    (Real.sqrt_nonneg _))

/-! ### The coefficients -/

variable (e₀ e : SliceFrame G.slab)

omit hr in
/-- The residuals of `τ, χ, d`. -/
theorem smooth_residual {C : CapField} (hC : C ∈ ({.tau,.chi,.d} : Set CapField)) :
    G.own (P.B m) 2 (fun q θ => G.array e₀ C q θ - G.array e₀ C q (P.ν m)) ≤
      ENNReal.ofReal (κ.K₁ * P.symbol.η * P.δ) := by
  rw [← P.δ_eq m]
  refine (G.own_mono fun q hq θ _ => ?_).trans ((P.geometry m).increment C hC)
  rw [Real.enorm_eq_ofReal (G.increment_nonneg _ _ _ _),← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (G.array_norm hq e₀ C θ (P.ν m)).2.le

omit hr in
/-- The residuals of `ζ` with the cutoff. -/
theorem zeta_residual : G.own (P.B m) 2 (fun q θ =>
    (P.symbol.χ₀ q.2 : ℂ) • (G.array e₀ .zeta q θ - G.array e₀ .zeta q (P.ν m))) ≤
      ENNReal.ofReal (κ.K₁ * P.symbol.η * √P.δ) := by
  rw [← P.δ_eq m]
  refine (G.own_mono fun q hq θ _ => ?_).trans (P.geometry m).torsion
  have h := (P.symbol.mem q.2).1
  rw [Real.enorm_eq_ofReal (mul_nonneg h (G.increment_nonneg _ _ _ _)),← ofReal_norm,norm_smul,
    Complex.norm_real,Real.norm_of_nonneg h]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (G.array_norm hq e₀ .zeta θ (P.ν m)).2.le h)

omit hr in
theorem joint_cutoff : JointBorel S fun q (_ : Sphere) => (P.symbol.χ₀ q.2 : ℂ) :=
  .of_slab ((Complex.measurable_ofReal.comp (P.symbol.smooth.continuous.measurable.comp
    measurable_snd)).comp measurable_subtype_coe)

omit hr in
/-- The residuals of `α = k₁ - ζ` with the cutoff. -/
theorem alpha_residual : G.own (P.B m) 2 (fun q θ =>
    (P.symbol.χ₀ q.2 : ℂ) • (G.array e₀ .alpha q θ - G.array e₀ .alpha q (P.ν m))) ≤
      ENNReal.ofReal (κ.K₁ * P.symbol.η * ((4 * κ.single.K + 1) * √P.δ)) := by
  obtain ⟨-,-,h₁,h₂,-⟩ := P.residual_powers
  have hK : 0 ≤ κ.single.K := zero_le_one.trans κ.single.one_le_K
  have hη : 0 ≤ κ.K₁ * P.symbol.η := mul_nonneg P.K₁_pos.le P.symbol.η_mem.1.le
  have hz : JointBorel S fun q θ => (P.symbol.χ₀ q.2 : ℂ) •
      (G.array e₀ .zeta q θ - G.array e₀ .zeta q (P.ν m)) :=
    P.joint_cutoff.comp₂ ((G.array_borel e₀ .zeta).comp₂
      (.of_slab ((G.array_borel e₀ .zeta).at_angle (P.ν m))) (Φ := fun x y => x - y)
        (continuous_fst.sub continuous_snd).measurable) (Φ := fun c x => c • x)
          (continuous_fst.smul continuous_snd).measurable
  have hk : JointBorel S fun q θ => ((4 * κ.single.K * P.δ : ℝ) : ℂ) • G.array e₀ .k q θ :=
    (measurable_const_smul _).comp (G.array_borel e₀ .k)
  refine (G.own_split hk hz (by norm_num) fun q hq θ hθ => ?_).trans ?_
  · have h₃ := (P.symbol.mem q.2).1
    have h₄ := (P.symbol.mem q.2).2
    have h₅ : ‖(P.symbol.χ₀ q.2 : ℂ)‖ = P.symbol.χ₀ q.2 := by
      rw [Complex.norm_real,Real.norm_of_nonneg h₃]
    have h₆ : ‖((4 * κ.single.K * P.δ : ℝ) : ℂ)‖ = 4 * κ.single.K * P.δ := by
      rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    have h₇ : G.slab.length q (PhaseSlab.normal G.phase q θ -
        PhaseSlab.normal G.phase q (P.ν m)) ≤ κ.single.K * P.δ :=
      ((P.cap m).chord q hq θ hθ).trans (mul_le_mul_of_nonneg_left (P.mem_B.mp hθ) hK)
    have h₈ : G.increment .k₁ q θ (P.ν m) ≤ 4 * κ.single.K * P.δ * G.size .k q θ := by
      refine (G.kappa_increment hq θ (P.ν m)).trans ?_
      have := G.size_nonneg .k q θ
      nlinarith
    have h₉ : ‖G.array e₀ .k₁ q θ - G.array e₀ .k₁ q (P.ν m)‖ =
      G.increment .k₁ q θ (P.ν m) := (G.array_norm hq e₀ .k₁ θ (P.ν m)).2
    have h₁₀ : ‖G.array e₀ .alpha q θ - G.array e₀ .alpha q (P.ν m)‖ ≤
        G.increment .k₁ q θ (P.ν m) + ‖G.array e₀ .zeta q θ - G.array e₀ .zeta q (P.ν m)‖ := by
      rw [← h₉]
      refine (congrArg norm ?_).trans_le (norm_sub_le
        (ChartedSlab.covArray e₀ q (Canonical.k₁ G.phase q θ) -
          ChartedSlab.covArray e₀ q (Canonical.k₁ G.phase q (P.ν m)))
        (ChartedSlab.covArray e₀ q (Canonical.zeta G.phase q θ) -
          ChartedSlab.covArray e₀ q (Canonical.zeta G.phase q (P.ν m))))
      rw [ChartedSlab.array_alpha e₀ hq θ,ChartedSlab.array_alpha e₀ hq (P.ν m)]
      exact sub_sub_sub_comm _ _ _ _
    rw [← ofReal_norm,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_add (norm_nonneg _)
      (norm_nonneg _),norm_smul,norm_smul,norm_smul,h₅,h₆,(G.array_norm hq e₀ .k θ θ).1]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left h₁₀ h₃).trans ?_)
    rw [mul_add]
    exact add_le_add ((mul_le_of_le_one_left (G.increment_nonneg _ _ _ _) h₄).trans h₈) le_rfl
  · have h₃ : G.own (P.B m) 2 (fun q θ => ((4 * κ.single.K * P.δ : ℝ) : ℂ) • G.array e₀ .k q θ) ≤
        ENNReal.ofReal (4 * κ.single.K * P.δ) * ENNReal.ofReal (κ.K₁ * P.symbol.η) := by
      refine (G.own_scale fun q _ θ _ => ?_).trans (mul_le_mul' le_rfl
        ((G.own_array e₀ .k).trans_le ((P.geometry m).own .k (by simp) 2 (by simp))))
      rw [enorm_smul,← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    refine (add_le_add h₃ (P.zeta_residual m e₀)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_le_mul_of_nonneg_left h₁ (mul_nonneg hK hη)]

/-! ### The rows -/

variable {i : ℤ} (hi : i ∈ Icc (0:ℤ) 2) (k : ℕ)
include hi

/-- The rows of `τf, χf, df`. -/
theorem row_smooth {C : CapField} (hC : C ∈ ({.tau,.chi,.d} : Set CapField)) :
    eLpNorm (P.A m e i k fun q θ => P.symbol.weighted r q θ • G.array e₀ C q θ) 2 G.dV ≤
      ENNReal.ofReal (κ.slot Kg * (P.symbol.η * P.W m k)) := by
  have hC₀ := zero_lt_one.trans_le κ.single.one_le_C
  have hK : 0 ≤ κ.single.K := zero_le_one.trans κ.single.one_le_K
  have hK₁ := P.K₁_pos
  have hη := P.symbol.η_mem.1.le
  have he := P.symbol.e_pos.le
  obtain ⟨h₁,-,-,h₂,-⟩ := P.residual_powers
  have hW := P.W_nonneg m k
  refine (P.slot_split m (G.array_borel e₀ C) e hi k hr).trans ((add_le_add
    ((P.centre_tensor m ((G.array_borel e₀ C).at_angle (P.ν m)) e hi k hr).trans
      (mul_le_mul' le_rfl ((G.array_Q e₀ C _ _).trans_le ((P.geometry m).centre C hC))))
    (mul_le_mul' le_rfl ((P.own_weighted m hr _ 2).trans
      (mul_le_mul' le_rfl (P.smooth_residual m e₀ hC))))).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (P.lift_nonneg m k),← ENNReal.ofReal_add (by positivity)
      (mul_nonneg (P.lift_nonneg m k) (by positivity))]
  refine ENNReal.ofReal_le_ofReal ((add_le_add le_rfl (P.residual_real m hC₀.le
    (y := κ.K₁ * P.symbol.η) ?_ k)).trans ?_)
  · calc _ = κ.K₁ * P.symbol.η * (√P.spectral.Λ * P.δ) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) h₁
  · calc _ = (κ.K₁ * √(2 * Kg) + 512 * √(1 + |κ.ℓ|) * κ.K₁ * κ.single.C) *
          (P.symbol.η * P.W m k) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [GeometryConstants.slot]
        have h₃ : 0 ≤ 512 * √(1 + |κ.ℓ|) * κ.K₁ * (κ.K₁ * (4 * κ.single.K + 1) + 1) := by
          positivity
        linarith

/-- The centre values of `ζ` and `α = k₁ - ζ` times the scalar cap. -/
theorem rough_centre {C : CapField} (hC : C ∈ ({.zeta,.alpha} : Set CapField)) :
    eLpNorm (fun q => capTensor (G.array e₀ C q (P.ν m))
      (P.A m e i k (P.symbol.weighted r) q)) 2 G.dV ≤
        ENNReal.ofReal (√(2 * Kg) * P.W m k) * ENNReal.ofReal (κ.K₁ * P.symbol.η) := by
  have h₁ (C : CapField) := P.centre_tensor m ((G.array_borel e₀ C).at_angle (P.ν m)) e hi k hr
  have h₂ := (P.geometry m).torsion_centre
  rcases hC with rfl | rfl
  · refine (h₁ .zeta).trans (mul_le_mul' le_rfl ((G.array_Q e₀ .zeta _ _).trans_le ?_))
    exact le_self_add.trans h₂
  · refine (norm_split (P.centre_measurable m ((G.array_borel e₀ .k₁).at_angle (P.ν m)) e i k r)
      (P.centre_measurable m ((G.array_borel e₀ .zeta).at_angle (P.ν m)) e i k r)
        (G.dV_mem.mono fun q hq => ?_) (by norm_num)).trans ?_
    · rw [capTensor_enorm,capTensor_enorm,capTensor_enorm,← add_mul]
      refine mul_le_mul' ?_ le_rfl
      rw [ChartedSlab.array_alpha e₀ hq]
      exact enorm_sub_le
    · refine (add_le_add ((eLpNorm_enorm _).trans_le ((h₁ .k₁).trans (mul_le_mul' le_rfl
        (G.array_Q e₀ .k₁ _ _).le))) ((eLpNorm_enorm _).trans_le ((h₁ .zeta).trans
          (mul_le_mul' le_rfl (G.array_Q e₀ .zeta _ _).le)))).trans ?_
      rw [← mul_add,add_comm]
      exact mul_le_mul' le_rfl h₂

omit hr hi in
theorem rough_residual {C : CapField} (hC : C ∈ ({.zeta,.alpha} : Set CapField)) :
    G.own (P.B m) 2 (fun q θ =>
      (P.symbol.χ₀ q.2 : ℂ) • (G.array e₀ C q θ - G.array e₀ C q (P.ν m))) ≤
        ENNReal.ofReal (κ.K₁ * P.symbol.η * ((4 * κ.single.K + 1) * √P.δ)) := by
  rcases hC with rfl | rfl
  · refine (P.zeta_residual m e₀).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg P.K₁_pos.le P.symbol.η_mem.1.le)))
    refine le_mul_of_one_le_left (Real.sqrt_nonneg _) ?_
    linarith [κ.single.one_le_K]
  · exact P.alpha_residual m e₀

/-- The rows of `ζf, αf`. -/
theorem row_rough {C : CapField} (hC : C ∈ ({.zeta,.alpha} : Set CapField)) :
    eLpNorm (P.A m e i k fun q θ => P.symbol.weighted r q θ • G.array e₀ C q θ) 2 G.dV ≤
      ENNReal.ofReal (κ.slot Kg * (P.symbol.η * P.spectral.Λ ^ (1 / 4 : ℝ) * P.W m k)) := by
  have hC₀ := zero_lt_one.trans_le κ.single.one_le_C
  have hK : 0 ≤ κ.single.K := zero_le_one.trans κ.single.one_le_K
  have hK₁ := P.K₁_pos
  have hη := P.symbol.η_mem.1.le
  have he := P.symbol.e_pos.le
  obtain ⟨-,h₁,-,h₂,h₃⟩ := P.residual_powers
  have hW := P.W_nonneg m k
  set l := P.spectral.Λ ^ (1 / 4 : ℝ)
  refine (P.slot_split m (G.array_borel e₀ C) e hi k hr).trans ((add_le_add
    (P.rough_centre m hr e₀ e hi k hC) (mul_le_mul' le_rfl ((P.own_cutoff m hr _ 2).trans
      (mul_le_mul' le_rfl (P.rough_residual m e₀ hC))))).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (P.lift_nonneg m k),← ENNReal.ofReal_add (by positivity)
      (mul_nonneg (P.lift_nonneg m k) (by positivity))]
  refine ENNReal.ofReal_le_ofReal ((add_le_add le_rfl (P.residual_real m hK₁.le
    (y := κ.K₁ * P.symbol.η * ((4 * κ.single.K + 1) * l)) ?_ k)).trans ?_)
  · calc _ = κ.K₁ * P.symbol.η * (4 * κ.single.K + 1) * (√P.spectral.Λ * √P.δ) := by ring
      _ ≤ κ.K₁ * P.symbol.η * (4 * κ.single.K + 1) * l :=
        mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = _ := by ring
  · have h₄ : √(2 * Kg) * P.W m k * (κ.K₁ * P.symbol.η) ≤
        κ.K₁ * √(2 * Kg) * (P.symbol.η * l * P.W m k) := by
      calc _ = κ.K₁ * √(2 * Kg) * (P.symbol.η * 1 * P.W m k) := by ring
        _ ≤ _ := by gcongr
    refine (add_le_add h₄ le_rfl).trans ?_
    calc _ = (κ.K₁ * √(2 * Kg) + 512 * √(1 + |κ.ℓ|) * κ.K₁ *
          (κ.K₁ * (4 * κ.single.K + 1))) * (P.symbol.η * l * P.W m k) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [GeometryConstants.slot]
        have h₃ : 0 ≤ 512 * √(1 + |κ.ℓ|) * κ.K₁ * (κ.single.C + 1) := by positivity
        linarith

/-- The rows of `d_P f, Nf`. -/
theorem row_gradient {s : ScalarSlot} (hs : s ∈ ({.dP,.N} : Set ScalarSlot)) :
    eLpNorm (P.A m e i k fun q θ => G.lapseFactor r q θ • P.symbol.scalarArray e₀ s q θ) 2 G.dV ≤
      ENNReal.ofReal (κ.slot Kg * (√P.spectral.Λ * P.W m k)) := by
  have hC₀ := zero_lt_one.trans_le κ.single.one_le_C
  have hK : 0 ≤ κ.single.K := zero_le_one.trans κ.single.one_le_K
  have hK₁ := P.K₁_pos
  have he := P.symbol.e_pos.le
  have hW := P.W_nonneg m k
  have hY : JointBorel S fun q θ => G.lapseFactor r q θ • P.symbol.scalarArray e₀ s q θ :=
    (G.lapseFactor_borel r).comp₂ (P.symbol.scalarArray_borel e₀ s) (Φ := fun c x => c • x)
      (continuous_fst.smul continuous_snd).measurable
  have h₁ := P.lift_face m e k hi (hY.on_cap P.toScalarPair m) (fun q hq θ _ hθ =>
    (congrArg _ (P.symbol.scalarArray_off hq e₀ s hθ)).trans (smul_zero _)) (p := 2)
      (by norm_num) le_rfl
  have h₂ : G.own (P.B m) 2 (P.symbol.scalarArray e₀ s) ≤ ENNReal.ofReal (κ.K₁ * P.symbol.e) := by
    rcases hs with rfl | rfl
    · refine (G.own_mono fun q hq θ _ => ?_).trans (P.geometry m).symbol_section
      rw [← ofReal_norm,P.symbol.scalarArray_norm hq,P.symbol.scalarSize_dP]
      exact Real.ofReal_le_enorm _
    · refine (G.own_mono fun q hq θ _ => ?_).trans (P.geometry m).symbol_normal
      rw [← ofReal_norm,P.symbol.scalarArray_norm hq,P.symbol.scalarSize_N hq,← ofReal_norm]
      rfl
  have h₃ : G.own (P.B m) 2 (fun q θ => G.lapseFactor r q θ • P.symbol.scalarArray e₀ s q θ) ≤
      ENNReal.ofReal 8 * ENNReal.ofReal (κ.K₁ * P.symbol.e) :=
    (G.own_scale fun q hq θ _ => (enorm_smul _ _).trans_le
      (mul_le_mul' (G.lapseFactor_le hq θ hr) le_rfl)).trans (mul_le_mul' le_rfl h₂)
  refine (h₁.2.1.trans (h₁.1.trans (mul_le_mul' le_rfl h₃))).trans ?_
  rw [← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (P.lift_nonneg m k)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ = 512 * √(1 + |κ.ℓ|) * κ.K₁ * (√P.spectral.Λ * P.W m k) := by
        rw [ScalarPair.W]
        ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [GeometryConstants.slot]
      have h₃ : 0 ≤ 512 * κ.single.C + κ.K₁ * √(2 * Kg) + 512 * √(1 + |κ.ℓ|) * κ.K₁ *
        (κ.single.C + κ.K₁ * (4 * κ.single.K + 1)) := by positivity
      linarith

/-- Lemma `st:fd144-1:single-slots`. All rows of the table with the common factor `W_σ`. -/
theorem single_slots :
    (∀ p : ℝ≥0∞, 2 ≤ p → eLpNorm (P.A m e i k (P.symbol.weighted r)) p G.dV ≤
      ENNReal.ofReal (κ.slot Kg * (P.spectral.Λ ^ (1 - 2 / p.toReal) * P.W m k))) ∧
    G.ray (P.ν m) (P.A m e i k (P.symbol.weighted r)) ≤
      ENNReal.ofReal (κ.slot Kg * P.W m k) ∧
    (∀ C ∈ ({.tau,.chi,.d} : Set CapField),
      eLpNorm (P.A m e i k fun q θ => P.symbol.weighted r q θ • G.array e₀ C q θ) 2 G.dV ≤
        ENNReal.ofReal (κ.slot Kg * (P.symbol.η * P.W m k))) ∧
    (∀ C ∈ ({.zeta,.alpha} : Set CapField),
      eLpNorm (P.A m e i k fun q θ => P.symbol.weighted r q θ • G.array e₀ C q θ) 2 G.dV ≤
        ENNReal.ofReal (κ.slot Kg * (P.symbol.η * P.spectral.Λ ^ (1 / 4 : ℝ) * P.W m k))) ∧
    ∀ s ∈ ({.dP,.N} : Set ScalarSlot),
      eLpNorm (P.A m e i k fun q θ => G.lapseFactor r q θ • P.symbol.scalarArray e₀ s q θ)
        2 G.dV ≤ ENNReal.ofReal (κ.slot Kg * (√P.spectral.Λ * P.W m k)) := by
  have h₁ : 512 * κ.single.C ≤ κ.slot Kg := by
    have hC₀ := zero_lt_one.trans_le κ.single.one_le_C
    have hK : 0 ≤ κ.single.K := zero_le_one.trans κ.single.one_le_K
    have hK₁ := P.K₁_pos
    rw [GeometryConstants.slot,add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  have h₂ := P.scalar_slots m e hi k hr
  have hW := P.W_nonneg m k
  refine ⟨fun p hp => (h₂.1 p hp).trans (ENNReal.ofReal_le_ofReal ?_),
    h₂.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h₁ hW)),
    fun C hC => P.row_smooth m hr e₀ e hi k hC,fun C hC => P.row_rough m hr e₀ e hi k hC,
    fun s hs => P.row_gradient m hr e₀ e hi k hs⟩
  have h₃ := Real.rpow_nonneg (ScalarPair.Λ_pos P.spectral).le (1 - 2 / p.toReal)
  calc _ = 512 * κ.single.C * (P.spectral.Λ ^ (1 - 2 / p.toReal) * P.W m k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg h₃ hW)

end GeometryPair

end Curvature.Aggregation.CapInputs
