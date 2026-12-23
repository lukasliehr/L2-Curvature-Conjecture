import Curvature.Aggregation.AngularSlots.SmoothPair

/-!
# The four terms of two coefficients on one cap

For the first case of `st:fd144-1:sharp-pair`. At almost every point the caps of the four terms of
`C₁ ⊗ C₂ = C₁ ⊗ B₂ + B₁ ⊗ C₂ - B₁ ⊗ B₂ + R₁ ⊗ R₂` converge absolutely, and the centre values factor
out of the angular integrals. Paired with the scalar cap at the other centre, the first three terms
cost `C η² (1 + r)` by the centre lemma and the single slots. The last one costs `C η²`.
-/

open Filter Set MeasureTheory Metric Module
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Aggregation.CapInputs.GeometryPair

open Angular (Space Sphere σ)
open Optical Optical.AngularGeometry
open Optical.NormalData (Event)
open TransportCap (SliceFrame)

theorem enorm_scaled {W W' V : Type*} [NormedAddCommGroup W] [NormedAddCommGroup W']
    [NormedAddCommGroup V] {x : W} {y : W'} {z : V} (h : ‖x‖ = ‖z‖ * ‖y‖) :
    ‖x‖ₑ = ‖z‖ₑ * ‖y‖ₑ := by
  rw [← ofReal_norm,h,ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm,ofReal_norm]

variable {S Kg : ℝ} {κ : GeometryConstants} {G : ChartedSlab S Kg} (P : GeometryPair κ G)
    (m : Fin 2) (e₀ e : SliceFrame G.slab) {i : ℤ} (hi : i ∈ Icc (0:ℤ) 2) (k : ℕ) {r : ℤ}
    (hr : r ∈ Icc (-3:ℤ) 3)
include hi hr

/-- The cap of one coefficient converges at almost every point. -/
theorem coefficient_converges {C : CapField}
    (hC : C ∈ ({.tau,.chi,.d,.zeta,.alpha,.k} : Set CapField)) :
    ∀ᵐ q ∂G.dV, P.Converges m e i k (fun q θ => P.symbol.weighted r q θ • G.array e₀ C q θ) q := by
  have hY : JointBorel S fun q θ => P.symbol.weighted r q θ • G.array e₀ C q θ :=
    (P.joint_weighted r).comp₂ (G.array_borel e₀ C) (Φ := fun c x => c • x)
      (continuous_fst.smul continuous_snd).measurable
  refine (P.lift_face m e k hi (hY.on_cap P.toScalarPair m)
    ((P.weighted_supported m r).smul P.toScalarPair m _) (p := 2) (by norm_num) le_rfl).2.2 ?_
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    ((P.own_weighted m hr _ 2).trans (mul_le_mul' le_rfl ((G.own_array e₀ C).trans_le
      ((P.geometry m).own C hC 2 (by simp)))))

/-- The four terms at almost every point. -/
theorem shared_split {C₁ C₂ : CapField} (h₁ : C₁ ∈ ({.tau,.chi} : Set CapField))
    (h₂ : C₂ ∈ ({.tau,.chi} : Set CapField)) : ∀ᵐ q ∂G.dV,
    ‖P.A m e i k (fun q θ => P.symbol.weighted r q θ •
      tensorProd (G.array e₀ C₁ q θ) (G.array e₀ C₂ q θ)) q‖ₑ ≤
    ‖G.array e₀ C₂ q (P.ν m)‖ₑ *
      ‖P.A m e i k (fun q θ => P.symbol.weighted r q θ • G.array e₀ C₁ q θ) q‖ₑ +
    ‖G.array e₀ C₁ q (P.ν m)‖ₑ *
      ‖P.A m e i k (fun q θ => P.symbol.weighted r q θ • G.array e₀ C₂ q θ) q‖ₑ +
    ‖G.array e₀ C₁ q (P.ν m)‖ₑ * ‖G.array e₀ C₂ q (P.ν m)‖ₑ *
      ‖P.A m e i k (P.symbol.weighted r) q‖ₑ +
    P.total m e i k (fun q θ => P.symbol.weighted r q θ •
      tensorProd (P.residual m e₀ C₁ q θ) (P.residual m e₀ C₂ q θ)) q := by
  have h₃ {C : CapField} (h : C ∈ ({.tau,.chi} : Set CapField)) :
      C ∈ ({.tau,.chi,.d,.zeta,.alpha,.k} : Set CapField) := by rcases h with rfl | rfl <;> simp
  filter_upwards [P.coefficient_converges m e₀ e hi k hr (h₃ h₁),
    P.coefficient_converges m e₀ e hi k hr (h₃ h₂),P.scalar_converges m e hi k hr,G.dV_mem]
      with q hq₁ hq₂ hq₀ hq
  set B₁ := G.array e₀ C₁ q (P.ν m) with hB₁
  set B₂ := G.array e₀ C₂ q (P.ν m) with hB₂
  let w := P.symbol.weighted r
  let L₁ : Slots C₁.rank →L[ℂ] Slots (C₁.rank + C₂.rank) := (tensorL C₁.rank C₂.rank).flip B₂
  let L₂ : Slots C₂.rank →L[ℂ] Slots (C₁.rank + C₂.rank) := tensorL C₁.rank C₂.rank B₁
  let L₀ : ℂ →L[ℂ] Slots (C₁.rank + C₂.rank) :=
    ContinuousLinearMap.toSpanSingleton ℂ (-tensorProd B₁ B₂)
  let Y₁ : Event → Sphere → Slots (C₁.rank + C₂.rank) := fun q θ => L₁ (w q θ • G.array e₀ C₁ q θ)
  let Y₂ : Event → Sphere → Slots (C₁.rank + C₂.rank) := fun q θ => L₂ (w q θ • G.array e₀ C₂ q θ)
  let Y₀ : Event → Sphere → Slots (C₁.rank + C₂.rank) := fun q θ => L₀ (w q θ)
  have hL₁ (x : Slots C₁.rank) : ‖L₁ x‖ = ‖B₂‖ * ‖x‖ := (tensorProd_norm x B₂).trans (mul_comm _ _)
  have hL₂ (x : Slots C₂.rank) : ‖L₂ x‖ = ‖B₁‖ * ‖x‖ := tensorProd_norm B₁ x
  have hL₀ (x : ℂ) : ‖L₀ x‖ = ‖B₁‖ * ‖B₂‖ * ‖x‖ := by
    refine (norm_smul x (-tensorProd B₁ B₂)).trans ?_
    rw [norm_neg,tensorProd_norm,mul_comm]
  have c₁ := ScalarPair.A_map (P := P.toScalarPair) (m := m) e i k (X := Y₁) L₁
    (fun _ _ => rfl) hq₁
  have c₂ := ScalarPair.A_map (P := P.toScalarPair) (m := m) e i k (X := Y₂) L₂
    (fun _ _ => rfl) hq₂
  have c₀ := ScalarPair.A_map (P := P.toScalarPair) (m := m) e i k (X := Y₀) L₀
    (fun _ _ => rfl) hq₀
  have n₁ : ‖P.A m e i k Y₁ q‖ₑ = ‖B₂‖ₑ *
      ‖P.A m e i k (fun q θ => w q θ • G.array e₀ C₁ q θ) q‖ₑ :=
    enorm_scaled (ScalarPair.A_length (P := P.toScalarPair) (m := m) e i k (q := q) (X := Y₁)
      (Y := fun q θ => w q θ • G.array e₀ C₁ q θ) (norm_nonneg B₂) hL₁ fun _ _ => rfl)
  have n₂ : ‖P.A m e i k Y₂ q‖ₑ = ‖B₁‖ₑ *
      ‖P.A m e i k (fun q θ => w q θ • G.array e₀ C₂ q θ) q‖ₑ :=
    enorm_scaled (ScalarPair.A_length (P := P.toScalarPair) (m := m) e i k (q := q) (X := Y₂)
      (Y := fun q θ => w q θ • G.array e₀ C₂ q θ) (norm_nonneg B₁) hL₂ fun _ _ => rfl)
  have n₀ : ‖P.A m e i k Y₀ q‖ₑ = ‖B₁‖ₑ * ‖B₂‖ₑ * ‖P.A m e i k w q‖ₑ := by
    rw [← tensorProd_enorm]
    refine enorm_scaled ((ScalarPair.A_length (P := P.toScalarPair) (m := m) e i k (q := q)
      (X := Y₀) (Y := w) (mul_nonneg (norm_nonneg B₁) (norm_nonneg B₂)) hL₀
        fun _ _ => rfl).trans ?_)
    rw [tensorProd_norm]
  have d₁ := ScalarPair.A_add (P := P.toScalarPair) (m := m) e i k
    (Y := fun q θ => Y₁ q θ + Y₂ q θ) (fun _ _ => rfl) c₁.1 c₂.1
  have d₂ := ScalarPair.A_add (P := P.toScalarPair) (m := m) e i k
    (Y := fun q θ => Y₁ q θ + Y₂ q θ + Y₀ q θ) (fun _ _ => rfl) d₁.1 c₀.1
  have hR : JointBorel S fun q θ => P.symbol.weighted r q θ •
      tensorProd (P.residual m e₀ C₁ q θ) (P.residual m e₀ C₂ q θ) :=
    (P.joint_weighted r).comp₂ ((P.residual_borel m e₀ C₁).comp₂ (P.residual_borel m e₀ C₂)
      (Φ := tensorProd) tensorProd_continuous.measurable) (Φ := fun c x => c • x)
        (continuous_fst.smul continuous_snd).measurable
  refine (ScalarPair.A_split e i k hq d₂.1 (hR.on_cap P.toScalarPair m) fun θ _ => ?_).trans
    (add_le_add ?_ le_rfl)
  · ext I
    let x := G.array e₀ C₁ q θ fun i => I (Fin.castAdd C₂.rank i)
    let y := G.array e₀ C₂ q θ fun j => I (Fin.natAdd C₁.rank j)
    let a := B₁ fun i => I (Fin.castAdd C₂.rank i)
    let b := B₂ fun j => I (Fin.natAdd C₁.rank j)
    change w q θ * (x * y) = w q θ * x * b + a * (w q θ * y) + w q θ * -(a * b) +
      w q θ * ((x - a) * (y - b))
    ring
  · rw [d₂.2,d₁.2,← n₁,← n₂,← n₀]
    exact (enorm_add_le _ _).trans (add_le_add (enorm_add_le _ _) le_rfl)

omit hi hr in
theorem slot_nonneg (_P : GeometryPair κ G) : 0 ≤ κ.slot Kg ∧ 0 ≤ κ.centre Kg := by
  have hC₀ := zero_lt_one.trans_le κ.single.one_le_C
  have hK : 0 ≤ κ.single.K := zero_le_one.trans κ.single.one_le_K
  have hK₁ := zero_lt_one.trans_le κ.one_le_K₁
  rw [GeometryConstants.slot,GeometryConstants.centre]
  exact ⟨by positivity,by positivity⟩

omit hi hr in
/-- The centre lemma with the factor `1 + r`, and with the factor one at the centre of the cap. -/
theorem centre_pair {C : CapField} (hC : C ∈ ({.tau,.chi} : Set CapField)) {i : ℤ}
    (hi : i ∈ Icc (0:ℤ) 2) {r : ℤ} (hr : r ∈ Icc (-3:ℤ) 3) (m' : Fin 2) :
    eLpNorm (fun q => ‖G.array e₀ C q (P.ν m')‖ₑ *
      ‖P.A m e i k (P.symbol.weighted r) q‖ₑ) 2 G.dV ≤
        ENNReal.ofReal (κ.centre Kg * P.symbol.η * P.W m k * (1 + P.r)) ∧
    eLpNorm (fun q => ‖G.array e₀ C q (P.ν m)‖ₑ *
      ‖P.A m e i k (P.symbol.weighted r) q‖ₑ) 2 G.dV ≤
        ENNReal.ofReal (κ.centre Kg * P.symbol.η * P.W m k) := by
  have h (m' : Fin 2) : eLpNorm (fun q => ‖G.array e₀ C q (P.ν m')‖ₑ *
      ‖P.A m e i k (P.symbol.weighted r) q‖ₑ) 2 G.dV = eLpNorm (fun q => capTensor
        (G.array e₀ C q (P.ν m')) (P.A m e i k (P.symbol.weighted r) q)) 2 G.dV :=
    eLpNorm_congr_enorm_ae (.of_forall fun q => (enorm_eq_self _).trans (capTensor_enorm _ _).symm)
  have h₀ : 0 ≤ κ.centre Kg * P.symbol.η * P.W m k :=
    mul_nonneg (mul_nonneg P.slot_nonneg.2 P.symbol.η_mem.1.le) (P.W_nonneg m k)
  rw [h m',h m]
  refine ⟨(P.centre_shear hC m' m e₀ e hi k hr).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (P.centre_factor m' m).2 h₀)),
      (P.centre_shear hC m m e₀ e hi k hr).trans_eq ?_⟩
  rw [(P.centre_factor m m).1 rfl,mul_one]

/-- Two of the coefficients `τ, χ` on one cap against the scalar cap at the other centre. -/
theorem shared_smooth {C₁ C₂ : CapField} (h₁ : C₁ ∈ ({.tau,.chi} : Set CapField))
    (h₂ : C₂ ∈ ({.tau,.chi} : Set CapField)) (n : Fin 2) {i' : ℤ} (hi' : i' ∈ Icc (0:ℤ) 2)
    (k' : ℕ) {r' : ℤ} (hr' : r' ∈ Icc (-3:ℤ) 3) :
    ∫⁻ q, ‖P.A m e i k (fun q θ => P.symbol.weighted r q θ •
      tensorProd (G.array e₀ C₁ q θ) (G.array e₀ C₂ q θ)) q‖ₑ *
        ‖P.A n e i' k' (P.symbol.weighted r') q‖ₑ ∂G.dV ≤
    ENNReal.ofReal (((κ.slot Kg + κ.centre Kg) ^ 2 +
      4608 * √(1 + |κ.ℓ|) * κ.single.C * κ.K₁ ^ 2) *
        (P.symbol.η ^ 2 * (P.W m k * P.W n k') * (1 + P.r))) := by
  have hC₀ := zero_lt_one.trans_le κ.single.one_le_C
  have hη := P.symbol.η_mem.1.le
  have hW := P.W_nonneg m k
  have hW' := P.W_nonneg n k'
  have hr₁ : 0 ≤ P.r := zero_le_one.trans P.one_le_r
  obtain ⟨hs,hc⟩ := P.slot_nonneg
  have h₃ {C : CapField} (h : C ∈ ({.tau,.chi} : Set CapField)) :
      C ∈ ({.tau,.chi,.d} : Set CapField) := by rcases h with rfl | rfl <;> simp
  let a (C : CapField) (q : Event) : ℝ≥0∞ :=
    ‖P.A m e i k (fun q θ => P.symbol.weighted r q θ • G.array e₀ C q θ) q‖ₑ
  let a₀ (q : Event) : ℝ≥0∞ := ‖P.A m e i k (P.symbol.weighted r) q‖ₑ
  let b' (q : Event) : ℝ≥0∞ := ‖P.A n e i' k' (P.symbol.weighted r') q‖ₑ
  let b (C : CapField) (q : Event) : ℝ≥0∞ := ‖G.array e₀ C q (P.ν m)‖ₑ
  let t (q : Event) : ℝ≥0∞ := P.total m e i k (fun q θ => P.symbol.weighted r q θ •
    tensorProd (P.residual m e₀ C₁ q θ) (P.residual m e₀ C₂ q θ)) q
  have hR : JointBorel S fun q θ => P.symbol.weighted r q θ •
      tensorProd (P.residual m e₀ C₁ q θ) (P.residual m e₀ C₂ q θ) :=
    (P.joint_weighted r).comp₂ ((P.residual_borel m e₀ C₁).comp₂ (P.residual_borel m e₀ C₂)
      (Φ := tensorProd) tensorProd_continuous.measurable) (Φ := fun c x => c • x)
        (continuous_fst.smul continuous_snd).measurable
  have ma (C : CapField) : AEMeasurable (a C) G.dV := by
    have hY : JointBorel S fun q θ => P.symbol.weighted r q θ • G.array e₀ C q θ :=
      (P.joint_weighted r).comp₂ (G.array_borel e₀ C) (Φ := fun c x => c • x)
        (continuous_fst.smul continuous_snd).measurable
    exact (slab_strongly G.dV_mem
      ((P.cap m).cap_borel e (-i) k (hY.on_cap P.toScalarPair m)).1).enorm
  have ma₀ : AEMeasurable a₀ G.dV := (P.scalar_strongly m e i k r).enorm
  have mb' : AEMeasurable b' G.dV := (P.scalar_strongly n e i' k' r').enorm
  have mb (C : CapField) : AEMeasurable (b C) G.dV :=
    (slab_strongly G.dV_mem ((G.array_borel e₀ C).at_angle (P.ν m))).enorm
  have mt : AEMeasurable t G.dV := P.total_measurable m e i k (hR.on_cap P.toScalarPair m)
  have na {C : CapField} (h : C ∈ ({.tau,.chi} : Set CapField)) :
      eLpNorm (a C) 2 G.dV ≤ ENNReal.ofReal (κ.slot Kg * (P.symbol.η * P.W m k)) :=
    (eLpNorm_enorm _).trans_le (P.row_smooth m hr e₀ e hi k (h₃ h))
  have nb {C : CapField} (h : C ∈ ({.tau,.chi} : Set CapField)) :
      eLpNorm (fun q => b C q * b' q) 2 G.dV ≤
        ENNReal.ofReal (κ.centre Kg * P.symbol.η * P.W n k' * (1 + P.r)) :=
    (P.centre_pair n e₀ e k' h hi' hr' m).1
  have nb₀ : eLpNorm (fun q => b C₁ q * a₀ q) 2 G.dV ≤
      ENNReal.ofReal (κ.centre Kg * P.symbol.η * P.W m k) :=
    (P.centre_pair m e₀ e k h₁ hi hr m).2
  have nt : eLpNorm t 2 G.dV ≤ ENNReal.ofReal (4608 * √(1 + |κ.ℓ|) * κ.single.C *
      (P.W m k * (κ.K₁ * P.symbol.η) ^ 2)) := P.pair_residual m e₀ hr e hi k h₁ h₂
  have nb' : eLpNorm b' 2 G.dV ≤ ENNReal.ofReal (P.W n k') :=
    (eLpNorm_enorm _).trans_le ((P.bounds n).bulk e i' hi' k' r' hr')
  have h₄ := G.cauchy (ma C₁) ((mb C₂).mul mb')
  have h₅ := G.cauchy (ma C₂) ((mb C₁).mul mb')
  have h₆ := G.cauchy ((mb C₁).mul ma₀) ((mb C₂).mul mb')
  have h₇ := G.cauchy mt mb'
  calc _ ≤ ∫⁻ q, (a C₁ q * (b C₂ q * b' q) + (a C₂ q * (b C₁ q * b' q) +
          (b C₁ q * a₀ q * (b C₂ q * b' q) + t q * b' q))) ∂G.dV := by
        refine lintegral_mono_ae ((P.shared_split m e₀ e hi k hr h₁ h₂).mono fun q hq => ?_)
        refine (mul_le_mul' hq le_rfl).trans_eq ?_
        change (b C₂ q * a C₁ q + b C₁ q * a C₂ q + b C₁ q * b C₂ q * a₀ q + t q) * b' q = _
        ring
    _ = ∫⁻ q, a C₁ q * (b C₂ q * b' q) ∂G.dV + (∫⁻ q, a C₂ q * (b C₁ q * b' q) ∂G.dV +
          (∫⁻ q, b C₁ q * a₀ q * (b C₂ q * b' q) ∂G.dV + ∫⁻ q, t q * b' q ∂G.dV)) := by
        refine (lintegral_add_left' ((ma C₁).mul ((mb C₂).mul mb')) _).trans
          (congrArg (_ + ·) ?_)
        refine (lintegral_add_left' ((ma C₂).mul ((mb C₁).mul mb')) _).trans
          (congrArg (_ + ·) ?_)
        exact lintegral_add_left' (((mb C₁).mul ma₀).mul ((mb C₂).mul mb')) _
    _ ≤ _ := add_le_add (h₄.trans (mul_le_mul' (na h₁) (nb h₂)))
        (add_le_add (h₅.trans (mul_le_mul' (na h₂) (nb h₁)))
          (add_le_add (h₆.trans (mul_le_mul' nb₀ (nb h₂))) (h₇.trans (mul_le_mul' nt nb'))))
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h₈ : 0 ≤ P.symbol.η ^ 2 * (P.W m k * P.W n k') := by positivity
        have h₉ : 0 ≤ 4608 * √(1 + |κ.ℓ|) * κ.single.C * κ.K₁ ^ 2 := by positivity
        have h₁₀ := mul_nonneg h₉ (mul_nonneg h₈ hr₁)
        have h₁₁ := mul_nonneg (sq_nonneg (κ.slot Kg))
          (mul_nonneg h₈ (add_nonneg zero_le_one hr₁))
        linarith

end Curvature.Aggregation.CapInputs.GeometryPair
