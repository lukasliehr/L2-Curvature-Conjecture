import Curvature.Aggregation.AngularSlots.Pairs

/-!
# Two of the coefficients `τ, χ` on one cap

For the first case of `st:fd144-1:sharp-pair`. With the centre values `B_i` and `R_i = C_i - B_i`,
`C₁ ⊗ C₂ = C₁ ⊗ B₂ + B₁ ⊗ C₂ - B₁ ⊗ B₂ + R₁ ⊗ R₂`. The cap of the last term is bounded in `L²(dμ₄)`.
If a factor is `R_τ`, its supremum is at most `2 K₁ η`. For `R_χ = χ_ω - χ_σ` and
`M = Y^o_ω - Y^o_σ` one has `|R_χ|² ≤ 8 K₁ η |R_χ| + |M|²`. The first majorant is estimated by the
supported lift, the second one by the bulk lift.
-/

open Filter Set MeasureTheory Metric Module
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Aggregation.CapInputs.GeometryPair

open Angular (Space Sphere σ)
open Background (holder_nonnegative)
open Optical Optical.AngularGeometry
open Optical.NormalData (Event)
open TransportCap (SliceFrame tensorLength)

variable {S Kg : ℝ} {κ : GeometryConstants} {G : ChartedSlab S Kg} (P : GeometryPair κ G)
    (m : Fin 2)

/-- The supported lift for a symbol with the own `L²` norm `8 C₀ e x`. -/
theorem lift_residual {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] [MeasurableSpace W] [BorelSpace W] {Y : Event → Sphere → W}
    (hY : P.Borel m Y) (hs : P.Supported m Y) {x y : ℝ}
    (hx : G.own (P.B m) 2 Y ≤ ENNReal.ofReal (8 * κ.single.C * P.symbol.e * x))
    (hy : √P.spectral.Λ * x ≤ y) (e : SliceFrame G.slab) {i : ℤ} (hi : i ∈ Icc (0:ℤ) 2) (k : ℕ) :
    eLpNorm (P.total m e i k Y) 2 G.dV ≤
      ENNReal.ofReal (512 * √(1 + |κ.ℓ|) * κ.single.C * (P.W m k * y)) := by
  refine ((P.lift_face m e k hi hY hs (p := 2) (by norm_num) le_rfl).1.trans
    (mul_le_mul' le_rfl hx)).trans ?_
  rw [← ENNReal.ofReal_mul (P.lift_nonneg m k)]
  exact ENNReal.ofReal_le_ofReal
    (P.residual_real m (zero_le_one.trans κ.single.one_le_C) hy k)

/-- The length of `Y^o_ω - Y^o_σ`. -/
def rough (q : Event) (θ : Sphere) : ℝ := tensorLength G.slab q (P.Y q θ - P.Y q (P.ν m),0)

theorem rough_nonneg (q : Event) (θ : Sphere) : 0 ≤ P.rough m q θ := TransportCap.length_nonneg _

theorem rough_borel : P.Borel m (P.rough m) := by
  have h := (((P.geometry m).borel_Y.sub ((P.geometry m).borel_Y.section
    (P.cap m).center_mem)).length G.slab)
  refine (congrArg Measurable (funext fun z => ?_)).mpr h
  exact congrArg (tensorLength G.slab z.val.1) (Prod.ext rfl (sub_zero _).symm)

/-- `|χ_ω - χ_σ|² ≤ 8 K₁ η |χ_ω - χ_σ| + |Y^o_ω - Y^o_σ|²`. -/
theorem chi_square {q : Event} (hq : q.1 ∈ Icc 0 S) {θ : Sphere} (hθ : θ ∈ P.B m) :
    G.increment .chi q θ (P.ν m) ^ 2 ≤
      8 * (κ.K₁ * P.symbol.η) * G.increment .chi q θ (P.ν m) + P.rough m q θ ^ 2 := by
  have h₁ : G.increment .chi q θ (P.ν m) ≤ 4 * (κ.K₁ * P.symbol.η) + P.rough m q θ :=
    shear_increment hq hθ (P.cap m).center_mem
  have h₂ := G.increment_nonneg .chi q θ (P.ν m)
  have h₃ := P.rough_nonneg m q θ
  have h₄ : 0 ≤ κ.K₁ * P.symbol.η := mul_nonneg P.K₁_pos.le P.symbol.η_mem.1.le
  rcases le_total (G.increment .chi q θ (P.ν m)) (4 * (κ.K₁ * P.symbol.η)) with h | h
  · nlinarith [sq_nonneg (P.rough m q θ)]
  · nlinarith [mul_self_le_mul_self (sub_nonneg.mpr h) (sub_le_iff_le_add'.mpr h₁)]

/-- The square of the rough increment at one angle. -/
theorem rough_square {θ : Sphere} (hθ : θ ∈ P.B m) :
    eLpNorm (fun q => P.rough m q θ ^ 2) 2 G.dV ≤
      ENNReal.ofReal ((κ.K₁ * P.symbol.η * P.δ) ^ 2) := by
  have h₀ : 0 ≤ κ.K₁ * P.symbol.η * P.δ := mul_nonneg
    (mul_nonneg P.K₁_pos.le P.symbol.η_mem.1.le) P.residual_powers.2.2.2.1
  have h₁ : eLpNorm (fun q => P.rough m q θ) 4 G.dV ≤
      ENNReal.ofReal (κ.K₁ * P.symbol.η * P.δ) := by
    rw [← P.δ_eq m]
    exact (P.geometry m).split θ hθ
  have h₂ : AEMeasurable (fun q => ‖P.rough m q θ‖ₑ) G.dV := by
    have h : Measurable ((Icc 0 S ×ˢ univ).restrict fun q => P.rough m q θ) :=
      (P.rough_borel m).comp (f := fun q : ↥(Icc 0 S ×ˢ (univ : Set Space)) =>
        (⟨(q.val,θ),q.property,hθ⟩ : ↥((Icc 0 S ×ˢ (univ : Set Space)) ×ˢ P.B m)))
          (measurable_subtype_coe.prodMk measurable_const).subtype_mk
    exact (slab_strongly G.dV_mem h).enorm
  have h₃ : eLpNorm (fun q => P.rough m q θ ^ 2) 2 G.dV =
      eLpNorm (fun q => ‖P.rough m q θ‖ₑ * ‖P.rough m q θ‖ₑ) 2 G.dV :=
    eLpNorm_congr_enorm_ae (.of_forall fun q => by rw [sq,enorm_mul,enorm_eq_self])
  rw [h₃,sq,ENNReal.ofReal_mul h₀]
  have h₄ := (eLpNorm_enorm (μ := G.dV) (p := 4) fun q => P.rough m q θ).trans_le h₁
  exact (holder_nonnegative holder_four_four h₂ h₂).trans (mul_le_mul' h₄ h₄)

/-! ### The residuals -/

variable (e₀ : SliceFrame G.slab)

/-- The difference `C_ω - C_σ` in components. -/
def residual (C : CapField) (q : Event) (θ : Sphere) : Slots C.rank :=
  G.array e₀ C q θ - G.array e₀ C q (P.ν m)

theorem residual_borel (C : CapField) : JointBorel S (P.residual m e₀ C) :=
  (G.array_borel e₀ C).comp₂ (.of_slab ((G.array_borel e₀ C).at_angle (P.ν m)))
    (Φ := fun x y => x - y) (continuous_fst.sub continuous_snd).measurable

theorem residual_norm {q : Event} (hq : q.1 ∈ Icc 0 S) (C : CapField) (θ : Sphere) :
    ‖P.residual m e₀ C q θ‖ = G.increment C q θ (P.ν m) := (G.array_norm hq e₀ C θ (P.ν m)).2

theorem residual_own {C : CapField} (hC : C ∈ ({.tau,.chi,.d} : Set CapField)) :
    G.own (P.B m) 2 (P.residual m e₀ C) ≤ ENNReal.ofReal (κ.K₁ * P.symbol.η * P.δ) :=
  P.smooth_residual m e₀ hC

theorem trace_residual {q : Event} (hq : q.1 ∈ Icc 0 S) {θ : Sphere} (hθ : θ ∈ P.B m) :
    G.increment .tau q θ (P.ν m) ≤ 2 * (κ.K₁ * P.symbol.η) := by
  rw [G.increment_tau hq]
  have h₁ := (P.geometry m).trace q hq θ hθ
  have h₂ := (P.geometry m).trace q hq (P.ν m) (P.cap m).center_mem
  linarith [abs_sub (PhaseSlab.tau G.phase q θ) (PhaseSlab.tau G.phase q (P.ν m))]

variable {r : ℤ} (hr : r ∈ Icc (-3:ℤ) 3) (e : SliceFrame G.slab) {i : ℤ} (hi : i ∈ Icc (0:ℤ) 2)
    (k : ℕ)
include hr hi

/-- A symbol which is bounded by `b^r f` times the residual of one of `τ, χ` and by `a K₁ η`. -/
theorem single_residual {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] [MeasurableSpace W] [BorelSpace W] {Z : Event → Sphere → W}
    (hZ : JointBorel S Z) {C : CapField} (hC : C ∈ ({.tau,.chi,.d} : Set CapField)) {a : ℝ}
    (ha : 0 ≤ a) (h : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ ∈ P.B m,
      ‖Z q θ‖ ≤ a * (κ.K₁ * P.symbol.η) * G.increment C q θ (P.ν m)) :
    eLpNorm (P.total m e i k fun q θ => P.symbol.weighted r q θ • Z q θ) 2 G.dV ≤
      ENNReal.ofReal (512 * √(1 + |κ.ℓ|) * κ.single.C *
        (P.W m k * (a * (κ.K₁ * P.symbol.η) ^ 2))) := by
  have hC₀ := zero_lt_one.trans_le κ.single.one_le_C
  have he := P.symbol.e_pos.le
  have hA : 0 ≤ κ.K₁ * P.symbol.η := mul_nonneg P.K₁_pos.le P.symbol.η_mem.1.le
  have hY : JointBorel S fun q θ => P.symbol.weighted r q θ • Z q θ :=
    (P.joint_weighted r).comp₂ hZ (Φ := fun c x => c • x)
      (continuous_fst.smul continuous_snd).measurable
  refine P.lift_residual m (hY.on_cap P.toScalarPair m)
    ((P.weighted_supported m r).smul P.toScalarPair m Z)
      (x := a * (κ.K₁ * P.symbol.η) ^ 2 * P.δ) ?_ ?_ e hi k
  · refine (P.own_weighted m hr Z 2).trans ?_
    refine (mul_le_mul' le_rfl ((G.own_scale (c := a * (κ.K₁ * P.symbol.η))
      (X₁ := P.residual m P.frame C) fun q hq θ hθ => ?_).trans
        (mul_le_mul' le_rfl (P.residual_own m P.frame hC)))).trans_eq ?_
    · rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (by positivity),
        P.residual_norm m P.frame hq]
      exact ENNReal.ofReal_le_ofReal (h q hq θ hθ)
    · rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
  · calc _ = a * (κ.K₁ * P.symbol.η) ^ 2 * (√P.spectral.Λ * P.δ) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) P.residual_powers.1

/-- The cap of `b^r f R₁ ⊗ R₂` for the residuals of two of the coefficients `τ, χ`. -/
theorem pair_residual {C₁ C₂ : CapField} (h₁ : C₁ ∈ ({.tau,.chi} : Set CapField))
    (h₂ : C₂ ∈ ({.tau,.chi} : Set CapField)) :
    eLpNorm (P.total m e i k fun q θ => P.symbol.weighted r q θ •
      tensorProd (P.residual m e₀ C₁ q θ) (P.residual m e₀ C₂ q θ)) 2 G.dV ≤
        ENNReal.ofReal (4608 * √(1 + |κ.ℓ|) * κ.single.C *
          (P.W m k * (κ.K₁ * P.symbol.η) ^ 2)) := by
  have hC₀ := zero_lt_one.trans_le κ.single.one_le_C
  have he := P.symbol.e_pos.le
  have hW := P.W_nonneg m k
  set A := κ.K₁ * P.symbol.η with hA'
  have hA : 0 ≤ A := mul_nonneg P.K₁_pos.le P.symbol.η_mem.1.le
  have hT (C₁ C₂ : CapField) : JointBorel S fun q θ =>
      tensorProd (P.residual m e₀ C₁ q θ) (P.residual m e₀ C₂ q θ) :=
    (P.residual_borel m e₀ C₁).comp₂ (P.residual_borel m e₀ C₂) (Φ := tensorProd)
      tensorProd_continuous.measurable
  have hs : 1 ≤ √(1 + |κ.ℓ|) := Real.one_le_sqrt.mpr (by linarith [abs_nonneg κ.ℓ])
  have h₃ {C : CapField} (h : C ∈ ({.tau,.chi} : Set CapField)) :
      C ∈ ({.tau,.chi,.d} : Set CapField) := by rcases h with rfl | rfl <;> simp
  have h₄ : ENNReal.ofReal (512 * √(1 + |κ.ℓ|) * κ.single.C * (P.W m k * (2 * A ^ 2))) ≤
      ENNReal.ofReal (4608 * √(1 + |κ.ℓ|) * κ.single.C * (P.W m k * A ^ 2)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have h : 0 ≤ √(1 + |κ.ℓ|) * κ.single.C * (P.W m k * A ^ 2) := by positivity
    linarith
  rcases h₁ with rfl | rfl
  · refine (P.single_residual m hr e hi k (hT .tau C₂) (h₃ h₂) (a := 2) (by norm_num)
      fun q hq θ hθ => ?_).trans h₄
    rw [tensorProd_norm,P.residual_norm m e₀ hq,P.residual_norm m e₀ hq]
    exact mul_le_mul_of_nonneg_right (P.trace_residual m hq hθ) (G.increment_nonneg _ _ _ _)
  rcases h₂ with rfl | rfl
  · refine (P.single_residual m hr e hi k (hT .chi .tau) (C := .chi) (by simp) (a := 2)
      (by norm_num) fun q hq θ hθ => ?_).trans h₄
    rw [tensorProd_norm,P.residual_norm m e₀ hq,P.residual_norm m e₀ hq,mul_comm]
    exact mul_le_mul_of_nonneg_right (P.trace_residual m hq hθ) (G.increment_nonneg _ _ _ _)
  · let Z₁ : Event → Sphere → Slots CapField.chi.rank := fun q θ =>
      ((8 * A : ℝ) : ℂ) • P.residual m e₀ .chi q θ
    have hZ₁ : JointBorel S Z₁ := (measurable_const_smul _).comp (P.residual_borel m e₀ .chi)
    have hZ₁' {q : Event} (hq : q.1 ∈ Icc 0 S) (θ : Sphere) :
        ‖Z₁ q θ‖ = 8 * A * G.increment .chi q θ (P.ν m) := by
      rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
        P.residual_norm m e₀ hq]
    have h₅ := P.single_residual m hr e hi k hZ₁ (C := .chi) (by simp) (a := 8) (by norm_num)
      fun q hq θ _ => (hZ₁' hq θ).le
    let Y₂ : Event → Sphere → ℂ := fun q θ =>
      P.symbol.weighted r q θ * ((P.rough m q θ ^ 2 : ℝ) : ℂ)
    have hY₂ : P.Borel m Y₂ := ((P.joint_weighted r).on_cap P.toScalarPair m).mul
      (Complex.measurable_ofReal.comp ((P.rough_borel m).pow_const 2))
    have h₆ : eLpNorm (P.total m e i k Y₂) 2 G.dV ≤
        ENNReal.ofReal (512 * κ.single.C * (P.W m k * A ^ 2)) := by
      refine ((P.lift_bulk m e k hi hY₂ (p := 2) (by norm_num)).1.trans (mul_le_mul' le_rfl
        (iSup₂_le fun θ hθ => (norm_scale (c := 8 * κ.single.C * P.symbol.e)
          (g := fun q => P.rough m q θ ^ 2) (G.dV_mem.mono fun q hq => ?_) 2).trans
            (mul_le_mul' le_rfl (P.rough_square m hθ))))).trans ?_
      · rw [enorm_mul]
        refine mul_le_mul' ((ofReal_norm _).symm.trans_le
          (ENNReal.ofReal_le_ofReal (P.weighted_le m hq hθ hr))) ?_
        rw [← ofReal_norm,Complex.norm_real,ofReal_norm]
      · have h₇ : 0 ≤ P.D k * P.γ m := mul_nonneg (P.D_pos k).le (P.γ_nonneg m)
        have h₈ := (ScalarPair.Λ_pos P.spectral).le
        rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        obtain ⟨h₉,-,-,h₁₀,-⟩ := P.residual_powers
        calc _ = 512 * κ.single.C * (P.W m k * A ^ 2) * (√P.spectral.Λ * P.δ) ^ 2 := by
              rw [mul_pow (√P.spectral.Λ),Real.sq_sqrt h₈,ScalarPair.W]
              ring
          _ ≤ _ := mul_le_of_le_one_right (by positivity)
            (pow_le_one₀ (mul_nonneg (Real.sqrt_nonneg _) h₁₀) h₉)
    have hY₁ : P.Borel m fun q θ => P.symbol.weighted r q θ • Z₁ q θ :=
      ((P.joint_weighted r).comp₂ hZ₁ (Φ := fun c x => c • x)
        (continuous_fst.smul continuous_snd).measurable).on_cap P.toScalarPair m
    refine ((norm_split (P.total_measurable m e i k hY₁) (P.total_measurable m e i k hY₂)
      (G.dV_mem.mono fun q hq => ?_) (by norm_num)).trans (add_le_add h₅ h₆)).trans ?_
    · rw [enorm_eq_self]
      refine ScalarPair.total_add e i k hY₁ hq fun θ hθ => ?_
      rw [← ofReal_norm,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_add (norm_nonneg _)
        (norm_nonneg _),norm_smul,norm_smul,norm_mul,tensorProd_norm,hZ₁' hq,
        P.residual_norm m e₀ hq,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),← mul_add,
        ← sq]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (P.chi_square m hq hθ)
        (norm_nonneg _))
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h : 0 ≤ κ.single.C * (P.W m k * A ^ 2) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hs h]

end Curvature.Aggregation.CapInputs.GeometryPair
