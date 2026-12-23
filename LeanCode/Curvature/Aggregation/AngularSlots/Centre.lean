import Curvature.Aggregation.AngularSlots.Arrays
import Curvature.Aggregation.AngularSlots.ScalarSlots
import Curvature.Aggregation.CapInputs.Norms

/-!
# Shear coefficients at the two centres

Lemma `st:fd144-1:centre`. For the scalar cap `B = A_σ^m[b^r f;v_i]` and a Borel spatial array `T`
the product `T ⊗ B` is bounded in `L²(dμ₄)` by `D_m e γ_σ` times the norm of `T` in
`L^∞(dz_σ; L²(dt))`. For the values of `τ` and `χ` at either centre `ρ` the bound is
`η D_m e γ_σ (1 + |ρ-σ| Λ^(1/3))`. At the other centre `χ` is compared with its value at `σ` through
the split `χ = Y^o + X^o + τ Π/2`, whose last two terms are bounded by `2 K₁ η`.
-/

open Filter Set MeasureTheory Metric
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere σ)
open Background (holder_nonnegative)
open Optical Optical.AngularGeometry
open Optical.NormalData (Event)
open TransportCap (SliceFrame tensorLength chiSlots length_add_le length_sub_le length_smul)

variable {S Kg : ℝ}

/-! ### Norms of products of lengths -/

section Norms

variable {X W W' : Type*} [MeasurableSpace X] {μ : Measure X} [TopologicalSpace W]
    [ContinuousENorm W] [TopologicalSpace W'] [ContinuousENorm W']

theorem norm_scale {c : ℝ} {f : X → W} {g : X → W'}
    (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ENNReal.ofReal c * ‖g x‖ₑ) (p : ℝ≥0∞) :
    eLpNorm f p μ ≤ ENNReal.ofReal c * eLpNorm g p μ :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (c := c.toNNReal) h p

theorem norm_split {F : X → W} {f g : X → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (h : ∀ᵐ x ∂μ, ‖F x‖ₑ ≤ f x + g x) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm F p μ ≤ eLpNorm f p μ + eLpNorm g p μ :=
  (eLpNorm_mono_enorm_ae (g := fun x => f x + g x) h).trans
    (eLpNorm_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable hp)

theorem holder_six_three : (6:ℝ≥0∞)⁻¹ + 3⁻¹ = 2⁻¹ := by
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),ENNReal.toReal_add (by simp) (by simp)]
  norm_num

end Norms

/-! ### The tensor product of an array with a scalar cap -/

section Tensor

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {k : ℕ}

/-- The tensor product `T ⊗ B` of an array with the components of a scalar cap. -/
def capTensor (T : W) (z : PiLp 2 fun _ : Fin k → Fin 3 => ℂ) : PiLp 2 fun _ : Fin k → Fin 3 => W :=
  capMap k (ContinuousLinearMap.toSpanSingleton ℂ T) z

theorem capTensor_apply (T : W) (z : PiLp 2 fun _ : Fin k → Fin 3 => ℂ) (I : Fin k → Fin 3) :
    capTensor T z I = z I • T := rfl

theorem capTensor_norm (T : W) (z : PiLp 2 fun _ : Fin k → Fin 3 => ℂ) :
    ‖capTensor T z‖ = ‖T‖ * ‖z‖ :=
  capMap_norm k (fun x => (norm_smul x T).trans (mul_comm _ _)) (norm_nonneg T) z

theorem capTensor_enorm (T : W) (z : PiLp 2 fun _ : Fin k → Fin 3 => ℂ) :
    ‖capTensor T z‖ₑ = ‖T‖ₑ * ‖z‖ₑ := by
  rw [← ofReal_norm,capTensor_norm,ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm,ofReal_norm]

end Tensor

namespace ScalarPair

variable {κ : PairConstants} {G : ChartedSlab S Kg} (P : ScalarPair κ G) (m : Fin 2)

/-- The first estimate of Lemma `st:fd144-1:centre`, for a Borel array on the slab with values in
any normed space. The norm of the array is taken in the label chart of the centre. -/
theorem centre_tensor {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [MeasurableSpace W]
    [OpensMeasurableSpace W] {T : Event → W} (hT : Measurable ((Icc 0 S ×ˢ univ).restrict T))
    (e : SliceFrame G.slab) {i : ℤ} (hi : i ∈ Icc (0:ℤ) 2) (k : ℕ) {r : ℤ}
    (hr : r ∈ Icc (-3:ℤ) 3) :
    eLpNorm (fun q => capTensor (T q) (P.A m e i k (P.symbol.weighted r) q)) 2 G.dV ≤
      ENNReal.ofReal (√(2 * Kg) * P.W m k) * (G.charts.chart (P.ν m)).Q T := by
  have h₁ := ((G.charts.chart (P.ν m)).products (M := T) (Z := P.A m e i k (P.symbol.weighted r))
    (G.family.regular (P.ν m)) G.one_le G.n_mem (fun _ hp => G.family.b_mem _ hp (P.ν m))
      hT.enorm (P.scalar_borel m e i k r).enorm).2.1
  have h₂ : eLpNorm (fun q => capTensor (T q) (P.A m e i k (P.symbol.weighted r) q)) 2 G.dV =
      eLpNorm (fun q => ‖T q‖ₑ * ‖P.A m e i k (P.symbol.weighted r) q‖ₑ) 2 G.dV :=
    eLpNorm_congr_enorm_ae (.of_forall fun q => (capTensor_enorm _ _).trans (enorm_eq_self _).symm)
  have h₃ : (G.charts.chart (P.ν m)).R (P.A m e i k (P.symbol.weighted r)) ≤
      ENNReal.ofReal (P.W m k) := (P.bounds m).ray e i hi k r hr
  rw [h₂,ENNReal.ofReal_mul (Real.sqrt_nonneg _),mul_assoc,mul_comm (ENNReal.ofReal (P.W m k))]
  exact h₁.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl h₃))

end ScalarPair

namespace GeometryPair

variable {κ : GeometryConstants} {G : ChartedSlab S Kg} (P : GeometryPair κ G)

/-! ### The shear at two angles -/

section Pointwise

variable {P} {m m' : Fin 2} {q : Event} (hq : q.1 ∈ Icc 0 S) {θ θ' : Sphere}
include hq

/-- The bounded part `X^o + τ Π/2` of the null second form. -/
theorem shear_bounded (hθ : θ ∈ P.B m) :
    tensorLength G.slab q (chiSlots G.phase q θ - (P.Y q θ,0)) ≤ 2 * (κ.K₁ * P.symbol.η) := by
  have h₂ := (P.geometry m).small q hq θ hθ
  have h₃ := (P.geometry m).trace q hq θ hθ
  have h₄ : chiSlots G.phase q θ - (P.Y q θ,0) = (P.X q θ,0) +
      (PhaseSlab.tau G.phase q θ / 2) • TransportCap.screenSlots G.phase q θ := by
    rw [TransportCap.chiSlots_split,(P.geometry m).sum q hq θ hθ,add_sub_right_comm]
    refine congrArg (· + _) (Prod.ext ?_ ?_)
    · exact add_sub_cancel_right (P.X q θ) (P.Y q θ)
    · exact sub_zero _
  rw [h₄]
  refine (length_add_le _ _).trans ?_
  rw [length_smul,TransportCap.screenSlots_length G.phase hq (mem_univ θ),abs_div,abs_two]
  have h₅ : √2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h₆ : |PhaseSlab.tau G.phase q θ| / 2 * √2 ≤ κ.K₁ * P.symbol.η :=
    (mul_le_mul_of_nonneg_left h₅ (by positivity)).trans (by linarith)
  linarith

/-- `|χ_ω - χ_ω'| ≤ 4 K₁ η + |Y^o_ω - Y^o_ω'|` for angles of the two caps. -/
theorem shear_increment (hθ : θ ∈ P.B m) (hθ' : θ' ∈ P.B m') : G.increment .chi q θ θ' ≤
    4 * (κ.K₁ * P.symbol.η) + tensorLength G.slab q (P.Y q θ - P.Y q θ',0) := by
  have h₁ : chiSlots G.phase q θ - chiSlots G.phase q θ' =
      ((chiSlots G.phase q θ - (P.Y q θ,0)) - (chiSlots G.phase q θ' - (P.Y q θ',0))) +
        (P.Y q θ - P.Y q θ',0) := by
    have h₂ : ((P.Y q θ - P.Y q θ',0) : Tensor.ComplexTensor Space 0 2) =
        (P.Y q θ,0) - (P.Y q θ',0) := Prod.ext rfl (sub_zero _).symm
    rw [h₂]
    abel
  rw [G.increment_chi hq,h₁]
  have h₃ := length_add_le (D := G.slab) (p := q)
    ((chiSlots G.phase q θ - (P.Y q θ,0)) - (chiSlots G.phase q θ' - (P.Y q θ',0)))
    (P.Y q θ - P.Y q θ',0)
  have h₄ := length_sub_le (D := G.slab) (p := q) (chiSlots G.phase q θ - (P.Y q θ,0))
    (chiSlots G.phase q θ' - (P.Y q θ',0))
  linarith [shear_bounded hq hθ,shear_bounded hq hθ']

end Pointwise

end GeometryPair

namespace ChartedSlab

variable (G : ChartedSlab S Kg)

/-- The increment of a field dominates the change of its length. -/
theorem size_le (e : SliceFrame G.slab) {q : Event} (hq : q.1 ∈ Icc 0 S) (C : CapField)
    (θ θ' : Sphere) : G.size C q θ ≤ G.size C q θ' + G.increment C q θ θ' := by
  rw [← (G.array_norm hq e C θ θ').1,← (G.array_norm hq e C θ' θ).1,← (G.array_norm hq e C θ θ').2]
  exact norm_le_insert' _ _

/-- The norm `L^∞_z L²_t` of a field is the one of its component array. -/
theorem array_Q (e : SliceFrame G.slab) (C : CapField) (θ₀ θ : Sphere) :
    (G.charts.chart θ₀).Q (fun q => G.array e C q θ) =
      (G.charts.chart θ₀).Q (fun q => G.size C q θ) :=
  TransportCap.mixed_congr measurableSet_Icc fun t ht z => by
    rw [Real.enorm_eq_ofReal (G.size_nonneg _ _ _),← ofReal_norm]
    exact congrArg ENNReal.ofReal
      (G.array_norm (q := (G.charts.chart θ₀).point (t,z)) ht e C θ θ).1

end ChartedSlab

namespace GeometryPair

variable {κ : GeometryConstants} {G : ChartedSlab S Kg} (P : GeometryPair κ G)

/-- The centre values of the rough part of the shear in `L⁶`, for all pairs of centres. -/
theorem centre_rough (m' m : Fin 2) :
    eLpNorm (fun q => tensorLength G.slab q (P.Y q (P.ν m') - P.Y q (P.ν m),0)) 6 G.dV ≤
      ENNReal.ofReal (κ.K₁ * P.symbol.η * ‖(P.ν m').val - (P.ν m).val‖) := by
  have h₀ (m : Fin 2) : eLpNorm (fun q =>
      tensorLength G.slab q (P.Y q (P.ν m) - P.Y q (P.ν m),0)) 6 G.dV = 0 := by
    have h (q : Event) : tensorLength G.slab q (P.Y q (P.ν m) - P.Y q (P.ν m),0) = 0 := by
      have h₁ : ((P.Y q (P.ν m) - P.Y q (P.ν m),0) : Tensor.ComplexTensor Space 0 2) =
          (0:ℝ) • (P.Y q (P.ν m),0) := by
        rw [sub_self,zero_smul]
        rfl
      rw [h₁,length_smul,abs_zero,zero_mul]
    simp only [h]
    exact eLpNorm_zero
  have h₁ : eLpNorm (fun q => tensorLength G.slab q (P.Y q (P.ν 1) - P.Y q (P.ν 0),0)) 6 G.dV =
      eLpNorm (fun q => tensorLength G.slab q (P.Y q (P.ν 0) - P.Y q (P.ν 1),0)) 6 G.dV := by
    refine congrArg (fun f => eLpNorm f 6 G.dV) (funext fun q => ?_)
    have h₂ : ((P.Y q (P.ν 1) - P.Y q (P.ν 0),0) : Tensor.ComplexTensor Space 0 2) =
        (-1:ℝ) • (P.Y q (P.ν 0) - P.Y q (P.ν 1),0) := by
      exact Prod.ext ((neg_one_smul ℝ _).trans (neg_sub _ _)).symm (smul_zero _).symm
    rw [h₂,length_smul,abs_neg,abs_one,one_mul]
  fin_cases m' <;> fin_cases m
  · exact (h₀ 0).trans_le zero_le
  · exact P.centres
  · rw [norm_sub_rev]
    exact h₁.trans_le P.centres
  · exact (h₀ 1).trans_le zero_le

/-! ### Products with the shear at a centre -/

variable (κ Kg) in
/-- The constant of Lemma `st:fd144-1:centre`. -/
def _root_.Curvature.Aggregation.CapInputs.GeometryConstants.centre : ℝ :=
  κ.K₁ * (√(2 * Kg) + 4 + 512 * κ.single.C)

/-- The second estimate of Lemma `st:fd144-1:centre`, for the values of `τ` and `χ` at either
centre and the scalar cap at either centre. -/
theorem centre_shear {C : CapField} (hC : C ∈ ({.tau,.chi} : Set CapField)) (m' m : Fin 2)
    (e₀ e : SliceFrame G.slab) {i : ℤ} (hi : i ∈ Icc (0:ℤ) 2) (k : ℕ) {r : ℤ}
    (hr : r ∈ Icc (-3:ℤ) 3) :
    eLpNorm (fun q => capTensor (G.array e₀ C q (P.ν m'))
      (P.A m e i k (P.symbol.weighted r) q)) 2 G.dV ≤
        ENNReal.ofReal (κ.centre Kg * P.symbol.η * P.W m k *
          (1 + ‖(P.ν m').val - (P.ν m).val‖ * P.spectral.Λ ^ (1 / 3 : ℝ))) := by
  set B := P.A m e i k (P.symbol.weighted r) with hB
  set g : ℝ := ‖(P.ν m').val - (P.ν m).val‖ with hg
  have hη : 0 < P.symbol.η := P.symbol.η_mem.1
  have hK₁ : 0 < κ.K₁ := zero_lt_one.trans_le κ.one_le_K₁
  have hC₀ := zero_lt_one.trans_le κ.single.one_le_C
  have hW : 0 ≤ P.W m k := P.W_nonneg m k
  have hΛ := ScalarPair.Λ_pos P.spectral
  have hx : 0 ≤ g * P.spectral.Λ ^ (1 / 3 : ℝ) :=
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hΛ.le _)
  have h₂ : eLpNorm B 2 G.dV ≤ ENNReal.ofReal (P.W m k) := (P.bounds m).bulk e i hi k r hr
  have h₃ : eLpNorm B 3 G.dV ≤
      ENNReal.ofReal (512 * κ.single.C * P.W m k * P.spectral.Λ ^ (1 / 3 : ℝ)) := by
    refine ((P.scalar_slots m e hi k hr).1 3 (by norm_num)).trans_eq ?_
    rw [ENNReal.toReal_ofNat]
    norm_num
  have hBm : AEMeasurable (fun q => ‖B q‖ₑ) G.dV := (P.scalar_strongly m e i k r).enorm
  have hν (m : Fin 2) : P.ν m ∈ P.B m := (P.cap m).center_mem
  rcases hC with rfl | rfl
  · refine (norm_scale (c := κ.K₁ * P.symbol.η) (g := B) (G.dV_mem.mono fun q hq => ?_) 2).trans
      ((mul_le_mul' le_rfl h₂).trans ?_)
    · rw [capTensor_enorm]
      refine mul_le_mul' ?_ le_rfl
      rw [← ofReal_norm,(G.array_norm hq e₀ .tau (P.ν m') (P.ν m')).1,G.size_tau hq]
      exact ENNReal.ofReal_le_ofReal ((P.geometry m').trace q hq _ (hν m'))
    · rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h₄ : κ.K₁ ≤ κ.centre Kg := by
        refine le_mul_of_one_le_right hK₁.le ?_
        linarith [Real.sqrt_nonneg (2 * Kg)]
      calc κ.K₁ * P.symbol.η * P.W m k ≤ κ.centre Kg * P.symbol.η * P.W m k := by gcongr
        _ ≤ _ := le_mul_of_one_le_right
          (mul_nonneg (mul_nonneg (hK₁.le.trans h₄) hη.le) hW) (by linarith)
  · let D (q : Event) : ℝ≥0∞ :=
      ‖tensorLength G.slab q (P.Y q (P.ν m') - P.Y q (P.ν m),0)‖ₑ
    have hY (m : Fin 2) : TransportCap.BorelTensor (Time.Domain.closedInterval G.pos)
        (univ : Set Sphere) fun q (_ : Sphere) => (P.Y q (P.ν m),0) :=
      (P.geometry m).borel_Y.section (hν m)
    have hD : AEMeasurable D G.dV := by
      have h := ((hY m').sub (hY m)).length_at (D := G.slab) (mem_univ (P.ν m))
      have h' : Measurable ((Icc 0 S ×ˢ univ).restrict fun q =>
          tensorLength G.slab q (P.Y q (P.ν m') - P.Y q (P.ν m),0)) := by
        refine (congrArg Measurable (funext fun q => ?_)).mpr h
        exact congrArg (tensorLength G.slab q.val) (Prod.ext rfl (sub_zero _).symm)
      exact (slab_strongly G.dV_mem h').enorm
    have hD₆ : eLpNorm D 6 G.dV ≤ ENNReal.ofReal (κ.K₁ * P.symbol.η * g) :=
      (eLpNorm_enorm _).trans_le (P.centre_rough m' m)
    have h₄ : eLpNorm (fun q => D q * ‖B q‖ₑ) 2 G.dV ≤ ENNReal.ofReal (κ.K₁ * P.symbol.η * g) *
        ENNReal.ofReal (512 * κ.single.C * P.W m k * P.spectral.Λ ^ (1 / 3 : ℝ)) :=
      (holder_nonnegative holder_six_three hD hBm).trans
        (mul_le_mul' hD₆ ((eLpNorm_enorm _).trans_le h₃))
    have h₅ : eLpNorm (fun q => capTensor (G.array e₀ .chi q (P.ν m)) (B q)) 2 G.dV ≤
        ENNReal.ofReal (√(2 * Kg) * P.W m k) * ENNReal.ofReal (κ.K₁ * P.symbol.η) := by
      refine (P.centre_tensor m ((G.array_borel e₀ .chi).at_angle (P.ν m)) e hi k hr).trans
        (mul_le_mul' le_rfl ?_)
      exact (G.array_Q e₀ .chi (P.ν m) (P.ν m)).trans_le ((P.geometry m).centre .chi (by simp))
    have h₆ : eLpNorm (fun q => ENNReal.ofReal (4 * (κ.K₁ * P.symbol.η)) * ‖B q‖ₑ) 2 G.dV ≤
        ENNReal.ofReal (4 * (κ.K₁ * P.symbol.η)) * ENNReal.ofReal (P.W m k) :=
      (norm_scale (g := B) (.of_forall fun q => (enorm_eq_self _).le) 2).trans
        (mul_le_mul' le_rfl h₂)
    have h₇ : ∀ᵐ q ∂G.dV, ‖capTensor (G.array e₀ .chi q (P.ν m')) (B q)‖ₑ ≤
        ‖capTensor (G.array e₀ .chi q (P.ν m)) (B q)‖ₑ +
          (ENNReal.ofReal (4 * (κ.K₁ * P.symbol.η)) * ‖B q‖ₑ + D q * ‖B q‖ₑ) := by
      refine G.dV_mem.mono fun q hq => ?_
      have h₈ : ‖G.array e₀ .chi q (P.ν m')‖ₑ ≤ ‖G.array e₀ .chi q (P.ν m)‖ₑ +
          (ENNReal.ofReal (4 * (κ.K₁ * P.symbol.η)) + D q) := by
        have h₉ := TransportCap.length_nonneg (D := G.slab) (p := q)
          ((P.Y q (P.ν m') - P.Y q (P.ν m),0) : Tensor.ComplexTensor Space 0 2)
        change _ ≤ _ + (_ + ‖tensorLength G.slab q (P.Y q (P.ν m') - P.Y q (P.ν m),0)‖ₑ)
        rw [Real.enorm_eq_ofReal h₉,← ENNReal.ofReal_add (by positivity) h₉,← ofReal_norm,
          ← ofReal_norm,← ENNReal.ofReal_add (norm_nonneg _) (by positivity),
          (G.array_norm hq e₀ .chi (P.ν m') (P.ν m')).1,(G.array_norm hq e₀ .chi (P.ν m) (P.ν m)).1]
        exact ENNReal.ofReal_le_ofReal ((G.size_le e₀ hq .chi _ _).trans
          (add_le_add le_rfl (shear_increment hq (hν m') (hν m))))
      rw [capTensor_enorm,capTensor_enorm,← add_mul,← add_mul]
      exact mul_le_mul' h₈ le_rfl
    have hT : AEMeasurable (fun q => ‖capTensor (G.array e₀ .chi q (P.ν m)) (B q)‖ₑ) G.dV := by
      simp only [capTensor_enorm]
      exact (slab_strongly G.dV_mem ((G.array_borel e₀ .chi).at_angle (P.ν m))).enorm.mul hBm
    refine ((norm_split hT ((hBm.const_mul _).add (hD.mul hBm)) h₇ (by norm_num)).trans
      (add_le_add ((eLpNorm_enorm _).trans_le h₅) ((norm_split (hBm.const_mul _) (hD.mul hBm)
        (.of_forall fun q => (enorm_eq_self _).le) (by norm_num)).trans
          (add_le_add h₆ h₄)))).trans ?_
    have hs := Real.sqrt_nonneg (2 * Kg)
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₈ : 0 ≤ κ.K₁ * P.symbol.η * P.W m k := by positivity
    have h₉ : √(2 * Kg) * P.W m k * (κ.K₁ * P.symbol.η) + (4 * (κ.K₁ * P.symbol.η) * P.W m k +
        κ.K₁ * P.symbol.η * g * (512 * κ.single.C * P.W m k * P.spectral.Λ ^ (1 / 3 : ℝ))) =
        κ.K₁ * P.symbol.η * P.W m k * (√(2 * Kg) + 4 +
          512 * κ.single.C * (g * P.spectral.Λ ^ (1 / 3 : ℝ))) := by ring
    have h₁₀ : κ.centre Kg * P.symbol.η * P.W m k * (1 + g * P.spectral.Λ ^ (1 / 3 : ℝ)) =
        κ.K₁ * P.symbol.η * P.W m k * ((√(2 * Kg) + 4 + 512 * κ.single.C) *
          (1 + g * P.spectral.Λ ^ (1 / 3 : ℝ))) := by
      rw [GeometryConstants.centre]
      ring
    rw [h₉,h₁₀]
    refine mul_le_mul_of_nonneg_left ?_ h₈
    nlinarith [mul_nonneg (add_nonneg hs (by norm_num : (0:ℝ) ≤ 4)) hx]

/-- The parenthesis is one on the same centre and at most `1 + r` otherwise. -/
theorem centre_factor (m' m : Fin 2) :
    (m' = m → 1 + ‖(P.ν m').val - (P.ν m).val‖ * P.spectral.Λ ^ (1 / 3 : ℝ) = 1) ∧
      1 + ‖(P.ν m').val - (P.ν m).val‖ * P.spectral.Λ ^ (1 / 3 : ℝ) ≤ 1 + P.r := by
  have hΛ := ScalarPair.one_le_Λ P.spectral
  have h₁ : P.spectral.Λ ^ (1 / 3 : ℝ) ≤ √P.spectral.Λ := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hΛ (by norm_num)
  have h₂ : ‖(P.ν m').val - (P.ν m).val‖ ≤ P.gap := by
    fin_cases m' <;> fin_cases m
    · exact (norm_sub_eq_zero_iff.mpr rfl).trans_le P.gap_pos.le
    · exact le_rfl
    · exact (norm_sub_rev _ _).le
    · exact (norm_sub_eq_zero_iff.mpr rfl).trans_le P.gap_pos.le
  refine ⟨fun h => by rw [h,sub_self,norm_zero,zero_mul,add_zero],?_⟩
  rw [ScalarPair.r,mul_comm (√P.spectral.Λ)]
  linarith [mul_le_mul h₂ h₁ (Real.rpow_nonneg (zero_le_one.trans hΛ) _) P.gap_pos.le]

end GeometryPair

end Curvature.Aggregation.CapInputs
