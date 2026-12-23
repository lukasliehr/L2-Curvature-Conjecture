import Curvature.Aggregation.CapTransfer.AbsoluteCaps
import Curvature.Aggregation.CompactNormal.MildRows
import Curvature.Aggregation.CompactNormal.OwnNorms
import Curvature.Aggregation.CompactNormal.Quotients

/-!
# The rows with `Lf` and `L'N'f'` and the endpoints

For Lemma `st:fm144-3:compact-normal`. In the row `(Lf)G/q` both caps are taken in `L²`, with the
sizes `Λ^(5/12)` and `Λ^(1/2)`. In the row `fL'G/q` the cap of `f` has the size `Λ^(1/3)` in `L³`,
and the cap of `L'G` has the size `Λ^(1/2)` in `L^(3/2)` by the supported lift of the own norm. On
the slices `t = 0, S` the caps of `f` and of `N'f'` have the sizes `1` and `Λ^(1/2)` in `L²`. With
the inverse degree two these rows cost `Λ^(-1/12) r⁻²`, `Λ^(-1/6) r⁻²` and `Λ^(-1/2) r⁻²`.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Real Topology
noncomputable section

namespace Curvature.Aggregation.CompactNormal

open Angular (Space Sphere)
open CapInputs
open GeometricRows (rowSymbol)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open Slab (side)

variable {S Kg : ℝ} {G : ChartedSlab S Kg} {κ : NormalConstants}

/-- The derivatives of a function which vanishes off a closed interval of the labels vanish there,
too. -/
theorem label_diff {θ : Sphere} {lo hi : ℝ} {X : Event → ℝ}
    (h : ∀ q : Event, q.1 ∈ Icc 0 S → G.phase.phase θ q ∉ Icc lo hi → X q = 0) {q : Event}
    (hq : q.1 ∈ Icc 0 S) (hθ : G.phase.phase θ q ∉ Icc lo hi) (v : ℝ × Space) :
    diff (E := Space) (Time.Domain.closedInterval G.pos) X q v = 0 := by
  have h₁ : X =ᶠ[𝓝[side (Icc 0 S) Space] q] fun _ => 0 := by
    have hu : ContinuousOn (fun q : Event => G.phase.phase θ q) (side (Icc 0 S) Space) :=
      (PhaseSlab.joint_continuousOn (PhaseSlab.joint_u (P := G.phase))).comp
        (f := fun z : Event => (z,θ)) (continuous_id.prodMk continuous_const).continuousOn
          fun z hz => ⟨⟨hz.1,mem_univ _⟩,mem_univ _⟩
    filter_upwards [self_mem_nhdsWithin,
      hu q ⟨hq,mem_univ _⟩ (isClosed_Icc.isOpen_compl.mem_nhds hθ)] with z hz hz'
    exact h z hz.1 hz'
  have h₂ : (diff (E := Space) (Time.Domain.closedInterval G.pos) X q : ℝ × Space →L[ℝ] ℝ) = 0 := by
    change fderivWithin ℝ X (side (Icc 0 S) Space) q = 0
    rw [h₁.fderivWithin_eq (h q hq hθ)]
    exact fderivWithin_const_apply _
  exact DFunLike.congr_fun h₂ v

/-! ### The caps of the scalars -/

section Caps

variable (P : NormalPair κ G) (m : Fin 2) (k : ℕ)

theorem one_index : (1:ℤ) ∈ Icc (0:ℤ) 1 ∧ (1:ℤ) ∈ Icc (0:ℤ) 2 ∧ (0:ℤ) ∈ Icc (-3:ℤ) 3 :=
  ⟨⟨by norm_num,le_rfl⟩,⟨by norm_num,by norm_num⟩,⟨by norm_num,by norm_num⟩⟩

/-- The caps of `Lf` in `L²`. -/
theorem null_slot : eLpNorm (P.A m P.frame 1 k fun q θ =>
    ((G.nullD θ (fun q => P.symbol.f q θ) q : ℝ) : ℂ)) 2 G.dV ≤
      ENNReal.ofReal (P.W m k * (κ.Kb * P.spectral.Λ ^ (5 / 12 : ℝ))) := by
  refine ((P.normal m).null_cap P.frame 1 one_index.1 k).trans_eq (congrArg _ ?_)
  change κ.Kb * P.D k * P.symbol.e * P.γ m * _ = _
  rw [ScalarPair.W]
  ring

/-- The caps of `Nf` in `L²`. -/
theorem normal_slot : eLpNorm (P.A m P.frame 1 k fun q θ =>
    ((G.normalD θ (fun q => P.symbol.f q θ) q : ℝ) : ℂ)) 2 G.dV ≤
      ENNReal.ofReal (P.W m k * (κ.slot Kg * √P.spectral.Λ)) := by
  have h := P.row_gradient m one_index.2.2 P.frame P.frame one_index.2.1 k (s := .N) (.inr rfl)
  have h₁ : (fun (q : Event) (θ : Sphere) =>
      G.lapseFactor 0 q θ • P.symbol.scalarArray P.frame .N q θ) =
        fun q θ => single (G.normalD θ (fun q => P.symbol.f q θ) q) := by
    funext q θ
    rw [ChartedSlab.lapseFactor,zpow_zero,Complex.ofReal_one,one_smul]
    rfl
  have h₂ : eLpNorm (P.A m P.frame 1 k fun q θ =>
      single (G.normalD θ (fun q => P.symbol.f q θ) q)) 2 G.dV ≤
        ENNReal.ofReal (κ.slot Kg * (√P.spectral.Λ * P.W m k)) :=
    (congrArg (fun Y : Event → Sphere → Slots 0 => eLpNorm (P.A m P.frame 1 k Y) 2 G.dV)
      h₁).symm.trans_le h
  refine (single_cap P.toScalarPair m P.frame k
    (fun q θ => G.normalD θ (fun q => P.symbol.f q θ) q) 2 G.dV).symm.trans_le
      (h₂.trans_eq (congrArg _ ?_))
  ring

/-- The caps of `f` in `L³`. -/
theorem scalar_slot : eLpNorm (P.A m P.frame 1 k fun q θ => (P.symbol.f q θ : ℂ)) 3 G.dV ≤
    ENNReal.ofReal (P.W m k * (κ.slot Kg * P.spectral.Λ ^ (1 / 3 : ℝ))) := by
  have h := (P.single_slots m one_index.2.2 P.frame P.frame one_index.2.1 k).1 3 (by norm_num)
  rw [P.symbol.weighted_zero] at h
  refine h.trans_eq (congrArg _ ?_)
  have h₁ : (1 - 2 / (3:ℝ≥0∞).toReal : ℝ) = 1 / 3 := by norm_num
  rw [h₁]
  ring

theorem ownConstant_nonneg (κ : NormalConstants) : 0 ≤ ownConstant κ := by
  have h₁ := zero_le_one.trans κ.one_le_Kb
  have h₂ := zero_le_one.trans κ.one_le_K₁
  unfold ownConstant
  positivity

/-- The constant of the supported lift of `L(Nf)`. -/
def secondConstant (κ : NormalConstants) : ℝ := 64 * √(1 + |κ.ℓ|) * ownConstant κ

theorem secondConstant_nonneg (κ : NormalConstants) : 0 ≤ secondConstant κ :=
  mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (ownConstant_nonneg κ)

/-- The caps of `L(Nf)` in `L^(3/2)`. -/
theorem second_slot : eLpNorm (P.A m P.frame 1 k fun q θ =>
    ((G.nullD θ (G.normalD θ fun q => P.symbol.f q θ) q : ℝ) : ℂ)) (3 / 2) G.dV ≤
      ENNReal.ofReal (P.W m k * (secondConstant κ * √P.spectral.Λ)) := by
  let X (q : Event) (θ : Sphere) : ℝ := G.nullD θ (G.normalD θ fun q => P.symbol.f q θ) q
  have hX : CylinderScalar P.toGeometryPair X :=
    cylinder_null (cylinder_normal (symbol_cylinder P.toGeometryPair))
  have hY : JointBorel S fun q θ => (X q θ : ℂ) :=
    Complex.continuous_ofReal.measurable.comp (TransportCap.joint_borel hX.joint)
  have hs : P.Supported m fun q θ => (X q θ : ℂ) := fun q hq θ _ hθ => by
    refine Complex.ofReal_eq_zero.mpr (label_diff (fun r hr hr' => ?_) hq hθ _)
    exact label_diff (fun p hp hp' => P.symbol.off p hp θ hp') hr hr' _
  obtain ⟨h₁,h₂,-⟩ := P.lift_face m P.frame k one_index.2.1 (hY.on_cap P.toScalarPair m) hs
    three_halves.1 three_halves.2
  have h₃ : G.own (P.B m) (3 / 2) (fun q θ => (X q θ : ℂ)) ≤
      ENNReal.ofReal (ownConstant κ * P.symbol.e) := by
    refine (G.own_mono fun q _ θ _ => ?_).trans (second_own P m)
    rw [← ofReal_norm,Complex.norm_real,ofReal_norm]
  refine h₂.trans (h₁.trans ((mul_le_mul' le_rfl h₃).trans_eq ?_))
  rw [← ENNReal.ofReal_mul (P.lift_nonneg m k)]
  congr 1
  rw [ScalarPair.W,secondConstant]
  ring

variable {t : ℝ} (ht : t ∈ ({0,S} : Set ℝ))

/-- A norm on the image of a slice. -/
theorem slice_norm {W : Type*} [NormedAddCommGroup W] (F : Event → W) (p : ℝ≥0∞) (t : ℝ) :
    eLpNorm F p ((PhaseSlab.sliceVolume G.slab t).map (Prod.mk t)) =
      eLpNorm (fun x => F (t,x)) p (PhaseSlab.sliceVolume G.slab t) :=
  (MeasurableEmbedding.prodMk_left t MeasurableEmbedding.id).eLpNorm_map_measure

theorem end_time (G : ChartedSlab S Kg) {t : ℝ} (ht : t ∈ ({0,S} : Set ℝ)) : t ∈ Icc 0 S := by
  rcases ht with rfl | h
  · exact ⟨le_rfl,G.pos.le⟩
  · rw [mem_singleton_iff.mp h]
    exact ⟨G.pos.le,le_rfl⟩

include ht

/-- The caps of `f` and of `Nf` on the slices at the two ends. -/
theorem end_slots : eLpNorm (P.A m P.frame 1 k fun q θ => (P.symbol.f q θ : ℂ)) 2
      ((PhaseSlab.sliceVolume G.slab t).map (Prod.mk t)) ≤ ENNReal.ofReal (P.W m k * κ.Kb) ∧
    eLpNorm (P.A m P.frame 1 k fun q θ =>
      ((G.normalD θ (fun q => P.symbol.f q θ) q : ℝ) : ℂ)) 2
        ((PhaseSlab.sliceVolume G.slab t).map (Prod.mk t)) ≤
      ENNReal.ofReal (P.W m k * (2 * π * κ.Kb * √P.spectral.Λ)) := by
  rw [slice_norm,slice_norm]
  constructor
  · refine ((P.normal m).end_cap P.frame 1 one_index.1 k t ht).trans_eq (congrArg _ ?_)
    change κ.Kb * P.D k * P.symbol.e * P.γ m = _
    rw [ScalarPair.W]
    ring
  · obtain ⟨h₁,-,-,h₂⟩ := CapTransfer.record_caps m P.frame k (end_time G ht) P
    refine h₁.trans (ENNReal.ofReal_le_ofReal (h₂.trans_eq ?_))
    rw [ScalarPair.W]
    ring

end Caps

/-! ### The costs -/

section Cost

variable {κ : PairConstants} (P : ScalarPair κ G)

/-- The inverse degree two at a size `Λ^a` with `a ≤ 11/12`. -/
theorem rough_cost {a : ℝ} (ha : a ≤ 11 / 12) :
    P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-2:ℤ) * P.spectral.Λ ^ a ≤ normalCost P := by
  have hr := zero_lt_one.trans_le P.one_le_r
  rw [P.degree_cost]
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
    (ScalarPair.one_le_Λ P.spectral) (y := a - 2 + ((2:ℤ) : ℝ) / 2) (z := -1/12) ?_)
      (zpow_nonneg hr.le _)).trans (cost_parts P).2.1
  push_cast
  linarith

/-- The product of the sizes `x Λ^a` and `y Λ^b` of the two caps at the inverse degree two. -/
theorem quotient_cost {C E x y a b : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : a + b ≤ 11 / 12) : C * (E * (P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-2:ℤ) *
      ((x * P.spectral.Λ ^ a) * (y * P.spectral.Λ ^ b)))) ≤ C * (x * y) * (E * normalCost P) := by
  calc _ = C * (x * y) * (E * (P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-2:ℤ) *
        P.spectral.Λ ^ (a + b))) := by
        rw [Real.rpow_add (ScalarPair.Λ_pos P.spectral)]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (rough_cost P h) hE)
        (mul_nonneg hC (mul_nonneg hx hy))

theorem slot_constant (κ : GeometryConstants) (Kg : ℝ) : 0 ≤ κ.slot Kg := by
  have h₁ := zero_le_one.trans κ.single.one_le_C
  have h₂ := zero_le_one.trans κ.one_le_K₁
  have h₃ := zero_le_one.trans κ.single.one_le_K
  unfold GeometryConstants.slot
  positivity

end Cost

/-- The constant of the two rough rows and of the endpoints. -/
def roughConstant (κ : NormalConstants) (Kg : ℝ) : ℝ :=
  termConstant κ.toGeometryConstants quotientTerm * (κ.Kb * κ.slot Kg +
    κ.slot Kg * secondConstant κ + κ.Kb * (2 * π * κ.Kb))

theorem roughConstant_parts (κ : NormalConstants) (Kg : ℝ) : 0 ≤ roughConstant κ Kg ∧
    termConstant κ.toGeometryConstants quotientTerm * (κ.Kb * κ.slot Kg) ≤ roughConstant κ Kg ∧
    termConstant κ.toGeometryConstants quotientTerm * (κ.slot Kg * secondConstant κ) ≤
      roughConstant κ Kg ∧
    termConstant κ.toGeometryConstants quotientTerm * (κ.Kb * (2 * π * κ.Kb)) ≤
      roughConstant κ Kg := by
  have h₀ := termConstant_nonneg κ.toGeometryConstants quotientTerm
  have h₁ := zero_le_one.trans κ.one_le_Kb
  have h₂ := slot_constant κ.toGeometryConstants Kg
  have h₃ := secondConstant_nonneg κ
  have h₄ : 0 ≤ κ.Kb * κ.slot Kg := mul_nonneg h₁ h₂
  have h₅ : 0 ≤ κ.slot Kg * secondConstant κ := mul_nonneg h₂ h₃
  have h₆ : 0 ≤ κ.Kb * (2 * π * κ.Kb) := by positivity
  refine ⟨mul_nonneg h₀ (add_nonneg (add_nonneg h₄ h₅) h₆),?_,?_,?_⟩ <;>
    exact mul_le_mul_of_nonneg_left (by linarith) h₀

/-- The pairings of `(Lf)G/q`, `fL'G/q` and of the endpoint row. The constant is fixed before the
slab and the cap pair. -/
theorem rough_rows (P : NormalPair κ G) :
    (∀ i ∈ ({0,3} : Set (Fin 9)),
      ‖P.pairing G.dV (bulkSymbol G.phase P.symbol.f P.symbol.f i)‖ ≤
        roughConstant κ Kg * (P.E * normalCost P.toScalarPair)) ∧
    ∀ t ∈ ({0,S} : Set ℝ), ‖P.pairing ((PhaseSlab.sliceVolume G.slab t).map (Prod.mk t))
      (endSymbol G.phase P.symbol.f P.symbol.f)‖ ≤
        roughConstant κ Kg * (P.E * normalCost P.toScalarPair) := by
  have hT := termConstant_nonneg κ.toGeometryConstants quotientTerm
  have hb := zero_le_one.trans κ.one_le_Kb
  have hs := slot_constant κ.toGeometryConstants Kg
  have h₂ := secondConstant_nonneg κ
  have hE := P.E_nonneg
  have hΛ : 0 ≤ √P.spectral.Λ := Real.sqrt_nonneg _
  have hp (a : ℝ) : 0 ≤ P.spectral.Λ ^ a := Real.rpow_nonneg (ScalarPair.Λ_pos _).le a
  have hR : 0 ≤ P.E * normalCost P.toScalarPair := mul_nonneg hE (cost_parts P.toScalarPair).1
  obtain ⟨-,c₁,c₂,c₃⟩ := roughConstant_parts κ Kg
  have f₀ := symbol_cylinder P.toGeometryPair
  have h22 : (2:ℝ≥0∞)⁻¹ + 2⁻¹ = 1⁻¹ := by rw [ENNReal.inv_two_add_inv_two,inv_one]
  refine ⟨fun i hi => ?_,fun t ht => ?_⟩
  · rcases hi with rfl | h
    · have h := quotient_pairing P.toGeometryPair (volume_measure P.toGeometryPair)
        (cylinder_null f₀) (cylinder_normal f₀) h22 (mul_nonneg hb (hp _)) (mul_nonneg hs hΛ)
          (null_slot P 0) (normal_slot P 1)
      rw [Real.sqrt_eq_rpow] at h
      exact h.trans ((quotient_cost P.toScalarPair hT hE hb hs (by norm_num)).trans
        (mul_le_mul_of_nonneg_right c₁ hR))
    · rw [mem_singleton_iff.mp h]
      have h := quotient_pairing P.toGeometryPair (volume_measure P.toGeometryPair) f₀
        (cylinder_null (cylinder_normal f₀)) ((add_comm _ _).trans holder_three_halves)
          (mul_nonneg hs (hp _)) (mul_nonneg h₂ hΛ) (scalar_slot P 0) (second_slot P 1)
      rw [Real.sqrt_eq_rpow] at h
      exact h.trans ((quotient_cost P.toScalarPair hT hE hs h₂ (by norm_num)).trans
        (mul_le_mul_of_nonneg_right c₂ hR))
  · have h₃ : 0 ≤ 2 * π * κ.Kb := by positivity
    have h := quotient_pairing P.toGeometryPair (slice_measure P.toGeometryPair
      (end_time G ht)) f₀ (cylinder_normal f₀) h22 hb (mul_nonneg h₃ hΛ)
        (fun k => (end_slots P 0 k ht).1) fun k => (end_slots P 1 k ht).2
    have h₄ := quotient_cost P.toScalarPair (a := 0) (b := 1/2) hT hE hb h₃ (by norm_num)
    rw [Real.rpow_zero,mul_one,← Real.sqrt_eq_rpow] at h₄
    exact h.trans (h₄.trans (mul_le_mul_of_nonneg_right c₃ hR))

end Curvature.Aggregation.CompactNormal
