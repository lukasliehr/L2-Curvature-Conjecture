import Curvature.Aggregation.AngularSlots.Products

/-!
# Two coefficients on one cap

For `st:fd144-1:sharp-pair`. The own `L²` norm of `f` is at most `C₀ e`. The lengths of
`τ, χ, ζ, α, k` have own `L²` and `L⁴` norms at most `K₁ η`, and `𝔞` has the supremum `K₁ η`. The
product of two of them with `b^r f` has own `L²` norm at most `8 C₀ K₁² η² e` by Hölder's inequality
at `4, 4`, so its cap is bounded by the supported lift. An outside factor does not depend on the
angle and can be moved into the cap.
-/

open Filter Set MeasureTheory Metric Module
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere σ)
open Background (holder_nonnegative)
open Optical Optical.AngularGeometry
open Optical.NormalData (Event)
open TransportCap (SliceFrame square_norm)

variable {S Kg : ℝ}

theorem holder_four_four : (4:ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),ENNReal.toReal_add (by simp) (by simp)]
  norm_num

/-- The inequality of Cauchy and Schwarz for lengths on the slab. -/
theorem ChartedSlab.cauchy (G : ChartedSlab S Kg) {f g : Event → ℝ≥0∞} (hf : AEMeasurable f G.dV)
    (hg : AEMeasurable g G.dV) :
    ∫⁻ q, f q * g q ∂G.dV ≤ eLpNorm f 2 G.dV * eLpNorm g 2 G.dV := by
  have h : (2:ℝ≥0∞)⁻¹ + 2⁻¹ = 1⁻¹ := by rw [ENNReal.inv_two_add_inv_two,inv_one]
  refine Eq.trans_le ?_ (holder_nonnegative h hf hg)
  rw [eLpNorm_one_eq_lintegral_enorm]
  rfl

namespace ScalarPair

variable {κ : PairConstants} {G : ChartedSlab S Kg} (P : ScalarPair κ G) (m : Fin 2)

/-- The own `L²` norm of the scalar, by its norms on the sections and `S ≤ 1`. -/
theorem symbol_own : G.own (P.B m) 2 P.symbol.f ≤ ENNReal.ofReal (κ.single.C * P.symbol.e) := by
  refine G.own_le_of fun θ hθ v => ?_
  set c := ENNReal.ofReal (κ.single.C * P.symbol.e) with hc
  have hA : MeasurableSet (Icc 0 S ×ˢ (univ : Set Space)) := measurableSet_Icc.prod .univ
  have hf : JointBorel S P.symbol.f := TransportCap.joint_borel P.symbol.f_joint
  let g : Event → ℝ≥0∞ := (Icc 0 S ×ˢ univ).indicator fun q => ‖P.symbol.f q θ‖ₑ ^ 2
  have hg : Measurable g := TransportCap.extend_measurable hA ((hf.at_angle θ).enorm.pow_const 2)
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp ?_
  rw [square_norm]
  have h₁ : ∫⁻ q, ‖P.symbol.f q θ‖ₑ ^ 2 ∂G.face v θ = ∫⁻ q, g q ∂G.face v θ :=
    lintegral_congr_ae ((G.face_mem v θ).mono fun q hq =>
      (indicator_of_mem (show q ∈ Icc 0 S ×ˢ (univ : Set Space) from ⟨hq.1,mem_univ _⟩)
        fun q => ‖P.symbol.f q θ‖ₑ ^ 2).symm)
  have h₂ : ∫⁻ q, g q ∂G.face v θ =
      ∫⁻ t in Icc 0 S, ∫⁻ x, g (t,x) ∂G.area t v θ := PhaseSlab.lintegral_face G.phase hg v θ
  rw [h₁,h₂]
  calc ∫⁻ t in Icc 0 S, ∫⁻ x, g (t,x) ∂G.area t v θ ≤ ∫⁻ _ in Icc 0 S, c ^ 2 := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
        have h₃ : ∫⁻ x, g (t,x) ∂G.area t v θ =
            eLpNorm (fun x => P.symbol.f (t,x) θ) 2 (G.area t v θ) ^ 2 := by
          rw [square_norm]
          exact lintegral_congr fun x =>
            indicator_of_mem (show (t,x) ∈ Icc 0 S ×ˢ (univ : Set Space) from ⟨ht,mem_univ _⟩) _
        rw [h₃]
        exact pow_le_pow_left' (le_self_add.trans
          ((P.cap m).estimates.section_le t ht v θ hθ)) 2
    _ = c ^ 2 * ENNReal.ofReal S := by
        rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero]
    _ ≤ c ^ 2 := mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr G.height_le)

/-! ### Slots with the undifferentiated scalar -/

variable (e : SliceFrame G.slab) (s : CapSlot) (hs : s.scalar = .f) (q : Event)
include hs

/-- Without coefficients the cap is the scalar cap. -/
theorem slotCap_nil (hf : s.fields = []) : ‖P.slotCap e m s q‖ =
    ‖P.A m e s.index s.rank (P.symbol.weighted s.power) q‖ := by
  obtain ⟨r,hr,i,hi,k,c,L,hL⟩ := s
  subst hs hf
  let u : Slots 0 := WithLp.toLp 2 fun _ => 1
  have hu : ‖u‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [u]
  refine (A_length e i k zero_le_one (L := ContinuousLinearMap.toSpanSingleton ℂ u)
    (Y := P.symbol.weighted r) (fun x => ?_) fun θ _ => ?_).trans (one_mul _)
  · rw [ContinuousLinearMap.toSpanSingleton_apply,norm_smul,hu,mul_one,one_mul]
  · ext I
    change (G.phase.b q θ ^ r : ℝ) * (P.symbol.f q θ : ℂ) =
      ((G.phase.b q θ ^ r * P.symbol.f q θ : ℝ) : ℂ) * 1
    rw [Complex.ofReal_mul,mul_one]

/-- One coefficient. -/
theorem slotCap_one {C : CapField} (hf : s.fields = [C]) : ‖P.slotCap e m s q‖ =
    ‖P.A m e s.index s.rank
      (fun q θ => P.symbol.weighted s.power q θ • G.array e C q θ) q‖ := by
  obtain ⟨r,hr,i,hi,k,c,L,hL⟩ := s
  subst hs hf
  refine A_isometry (W := Slots C.rank) (W' := Slots (C.rank + 0)) e i k
    (LinearIsometry.id : Slots C.rank →ₗᵢ[ℂ] Slots C.rank) fun θ _ => ?_
  ext I
  change ((G.phase.b q θ ^ r : ℝ) : ℂ) * (G.array e C q θ I * (P.symbol.f q θ : ℂ)) =
    ((G.phase.b q θ ^ r * P.symbol.f q θ : ℝ) : ℂ) * G.array e C q θ I
  rw [Complex.ofReal_mul]
  ring

/-- Two coefficients. -/
theorem slotCap_two {C₁ C₂ : CapField} (hf : s.fields = [C₁,C₂]) : ‖P.slotCap e m s q‖ =
    ‖P.A m e s.index s.rank (fun q θ => P.symbol.weighted s.power q θ •
      tensorProd (G.array e C₁ q θ) (G.array e C₂ q θ)) q‖ := by
  obtain ⟨r,hr,i,hi,k,c,L,hL⟩ := s
  subst hs hf
  refine A_isometry (W := Slots (C₁.rank + C₂.rank)) (W' := Slots (C₁.rank + (C₂.rank + 0))) e i k
    (LinearIsometry.id : Slots (C₁.rank + C₂.rank) →ₗᵢ[ℂ] Slots (C₁.rank + C₂.rank)) fun θ _ => ?_
  ext I
  let x := G.array e C₁ q θ fun i => I (Fin.castAdd C₂.rank i)
  let y := G.array e C₂ q θ fun j => I (Fin.natAdd C₁.rank j)
  change ((G.phase.b q θ ^ r : ℝ) : ℂ) * (x * (y * (P.symbol.f q θ : ℂ))) =
    ((G.phase.b q θ ^ r * P.symbol.f q θ : ℝ) : ℂ) * (x * y)
  rw [Complex.ofReal_mul]
  ring

end ScalarPair

namespace GeometryPair

variable {κ : GeometryConstants} {G : ChartedSlab S Kg} (P : GeometryPair κ G) (m : Fin 2)

/-- The lengths which enter the products of two coefficients. Either the own `L²` and `L⁴` norms or
the supremum is at most `K₁ η`. -/
def Admissible (l : Event → Sphere → ℝ) : Prop :=
  JointBorel S l ∧ ((G.own (P.B m) 2 l ≤ ENNReal.ofReal (κ.K₁ * P.symbol.η) ∧
    G.own (P.B m) 4 l ≤ ENNReal.ofReal (κ.K₁ * P.symbol.η)) ∨
      ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ ∈ P.B m, |l q θ| ≤ κ.K₁ * P.symbol.η)

include P in
theorem size_borel (C : CapField) : JointBorel S (G.size C) :=
  JointBorel.congr (Y := fun q θ => ‖G.array P.frame C q θ‖) (G.array_borel P.frame C).norm
    fun _ hq θ => (G.array_norm hq P.frame C θ θ).1.symm

theorem admissible_size {C : CapField} (hC : C ∈ ({.tau,.chi,.zeta,.alpha,.k} : Set CapField)) :
    P.Admissible m (G.size C) := by
  have h : C ∈ ({.tau,.chi,.d,.zeta,.alpha,.k} : Set CapField) := by
    rcases hC with rfl | rfl | rfl | rfl | rfl <;> simp
  exact ⟨P.size_borel C,.inl ⟨(P.geometry m).own C h 2 (by simp),
    (P.geometry m).own C h 4 (by simp)⟩⟩

/-- The supremum of `𝔞`. -/
theorem lapse_slope_le {q : Event} (hq : q.1 ∈ Icc 0 S) : G.lapseSlope q ≤ κ.K₁ * P.symbol.η := by
  have h₁ : ‖G.lapseSlope q‖ₑ ≤ ENNReal.ofReal (κ.K₁ * P.symbol.η) :=
    (le_iSup₂ (f := fun q (_ : q ∈ {q : Event | q.1 ∈ Icc 0 S}) => ‖G.lapseSlope q‖ₑ) q hq).trans
      (le_add_self.trans (P.geometry 0).bulk)
  rw [Real.enorm_eq_ofReal (show 0 ≤ G.lapseSlope q from Real.sqrt_nonneg _)] at h₁
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg P.K₁_pos.le P.symbol.η_mem.1.le)).mp h₁

theorem admissible_outside (O : OutsideField) :
    P.Admissible m fun q _ => G.outsideSize O q := by
  cases O with
  | k => exact P.admissible_size m (C := .k) (by simp)
  | acc =>
    refine ⟨.of_slab ?_,.inr fun q hq θ _ => ?_⟩
    · refine (congrArg Measurable (funext fun q => ?_)).mpr (G.lapseArray_borel P.frame).norm
      exact (G.lapseArray_norm P.frame q.property.1).symm
    · exact (abs_of_nonneg (Real.sqrt_nonneg _)).trans_le (P.lapse_slope_le hq)

/-- Two admissible lengths with the amplitude. -/
theorem pair_own {l₁ l₂ : Event → Sphere → ℝ} (h₁ : P.Admissible m l₁) (h₂ : P.Admissible m l₂)
    {W : Type*} [NormedAddCommGroup W] {Y : Event → Sphere → W}
    (h : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ ∈ P.B m,
      ‖Y q θ‖ ≤ 8 * |P.symbol.f q θ| * (|l₁ q θ| * |l₂ q θ|)) :
    G.own (P.B m) 2 Y ≤
      ENNReal.ofReal (8 * κ.single.C * P.symbol.e * (κ.K₁ * P.symbol.η) ^ 2) := by
  have hC₀ := zero_lt_one.trans_le κ.single.one_le_C
  have he := P.symbol.e_pos.le
  have hA : 0 ≤ κ.K₁ * P.symbol.η := mul_nonneg P.K₁_pos.le P.symbol.η_mem.1.le
  have hf {q : Event} (hq : q.1 ∈ Icc 0 S) {θ : Sphere} (hθ : θ ∈ P.B m) :
      |P.symbol.f q θ| ≤ κ.single.C * P.symbol.e := (P.cap m).estimates.sup_le q hq θ hθ
  set A := κ.K₁ * P.symbol.η with hA'
  have key {l : Event → Sphere → ℝ} {c x : ℝ} (hc : 0 ≤ c)
      (hl : G.own (P.B m) 2 l ≤ ENNReal.ofReal x) (hY : ∀ q : Event, q.1 ∈ Icc 0 S →
        ∀ θ ∈ P.B m, ‖Y q θ‖ ≤ c * |l q θ|)
      (hcx : c * x = 8 * κ.single.C * P.symbol.e * A ^ 2) :
      G.own (P.B m) 2 Y ≤ ENNReal.ofReal (8 * κ.single.C * P.symbol.e * A ^ 2) := by
    refine (G.own_scale (c := c) fun q hq θ hθ => ?_).trans ((mul_le_mul' le_rfl hl).trans_eq ?_)
    · rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul hc]
      exact ENNReal.ofReal_le_ofReal (hY q hq θ hθ)
    · rw [← ENNReal.ofReal_mul hc,hcx]
  obtain ⟨hb₁,hl₁⟩ := h₁
  obtain ⟨hb₂,hl₂⟩ := h₂
  rcases hl₁ with hl₁ | hl₁ <;> rcases hl₂ with hl₂ | hl₂
  · have h₃ : G.own (P.B m) 2 (fun q θ => l₁ q θ * l₂ q θ) ≤ ENNReal.ofReal (A ^ 2) := by
      refine (G.own_holder holder_four_four hb₁ hb₂ fun q _ θ _ => (enorm_mul _ _).le).trans
        ((mul_le_mul' hl₁.2 hl₂.2).trans_eq ?_)
      rw [← ENNReal.ofReal_mul hA,sq]
    refine key (c := 8 * κ.single.C * P.symbol.e) (by positivity) h₃ (fun q hq θ hθ => ?_) rfl
    refine (h q hq θ hθ).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    linarith [hf hq hθ]
  · refine key (c := 8 * κ.single.C * P.symbol.e * A) (by positivity) hl₁.1 (fun q hq θ hθ => ?_)
      (by ring)
    refine (h q hq θ hθ).trans ?_
    calc _ ≤ 8 * (κ.single.C * P.symbol.e) * (|l₁ q θ| * A) := by
          gcongr
          · exact hf hq hθ
          · exact hl₂ q hq θ hθ
      _ = _ := by ring
  · refine key (c := 8 * κ.single.C * P.symbol.e * A) (by positivity) hl₂.1 (fun q hq θ hθ => ?_)
      (by ring)
    refine (h q hq θ hθ).trans ?_
    calc _ ≤ 8 * (κ.single.C * P.symbol.e) * (A * |l₂ q θ|) := by
          gcongr
          · exact hf hq hθ
          · exact hl₁ q hq θ hθ
      _ = _ := by ring
  · refine key (c := 8 * A ^ 2) (by positivity) (P.symbol_own m) (fun q hq θ hθ => ?_) (by ring)
    refine (h q hq θ hθ).trans ?_
    calc _ ≤ 8 * |P.symbol.f q θ| * (A * A) := by
          gcongr
          · exact hl₁ q hq θ hθ
          · exact hl₂ q hq θ hθ
      _ = _ := by ring

/-- Two coefficients on one cap or outside, without `d`. The outside coefficients are moved into the
cap, and the supported lift is used at the exponent two. -/
theorem shared (e : SliceFrame G.slab) (s : CapSlot) (hs : s.scalar = .f) (L : List OutsideField)
    (hn : s.fields.length + L.length = 2) (hd : CapField.d ∉ s.fields) :
    eLpNorm (fun q => ‖P.slotCap e m s q‖ₑ * ‖G.outsideProduct e q L‖ₑ) 2 G.dV ≤
      ENNReal.ofReal (512 * √(1 + |κ.ℓ|) * κ.single.C * (P.W m s.rank *
        ((κ.K₁ * P.symbol.η) ^ 2 * √P.spectral.Λ))) := by
  have hC₀ := zero_lt_one.trans_le κ.single.one_le_C
  have he := P.symbol.e_pos.le
  set Y : Event → Sphere → Slots s.symbolRank := fun q θ =>
    (‖G.outsideProduct e q L‖ : ℂ) • s.symbol P.symbol e q θ with hY'
  have hO : JointBorel S fun q (_ : Sphere) => (‖G.outsideProduct e q L‖ : ℂ) :=
    .of_slab (Z := fun q => (‖G.outsideProduct e q L‖ : ℂ)) (Complex.measurable_ofReal.comp
      (G.outsideProduct_borel e L).norm)
  have hY : JointBorel S Y := hO.comp₂ (s.symbol_borel P.symbol e) (Φ := fun c x => c • x)
    (continuous_fst.smul continuous_snd).measurable
  have h₁ := P.lift_face m e s.rank s.index_mem (hY.on_cap P.toScalarPair m) (fun q hq θ _ hθ =>
    (congrArg _ (s.symbol_off P.symbol e hq hθ)).trans (smul_zero _)) (p := 2) (by norm_num) le_rfl
  have h₂ (q : Event) : ‖P.slotCap e m s q‖ₑ * ‖G.outsideProduct e q L‖ₑ ≤
      P.total m e s.index s.rank Y q := by
    rw [ScalarPair.total_factor (P := P.toScalarPair) (m := m) e s.index s.rank
      (c := ‖G.outsideProduct e q L‖ₑ) enorm_ne_top (Y₁ := s.symbol P.symbol e)
        fun θ _ => ?_,mul_comm]
    · exact mul_le_mul' le_rfl (P.A_total m e s.index s.rank _ q)
    · refine (enorm_smul _ _).trans (congrArg (· * _) ?_)
      rw [← ofReal_norm,Complex.norm_real,norm_norm,ofReal_norm]
  have h₃ : G.own (P.B m) 2 Y ≤
      ENNReal.ofReal (8 * κ.single.C * P.symbol.e * (κ.K₁ * P.symbol.η) ^ 2) := by
    set M : List (Event → Sphere → ℝ) :=
      s.fields.map G.size ++ L.map (fun O q _ => G.outsideSize O q) with hM
    have hM₁ : ∀ l ∈ M, P.Admissible m l := by
      intro l hl
      rcases List.mem_append.mp hl with hl | hl
      · obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hl
        refine P.admissible_size m ?_
        have h₄ := s.fields_mem C hC
        rcases h₄ with rfl | rfl | rfl | rfl | rfl
        · simp
        · simp
        · exact absurd hC hd
        · simp
        · simp
      · obtain ⟨O,-,rfl⟩ := List.mem_map.mp hl
        exact P.admissible_outside m O
    have hM₂ : M.length = 2 := by
      rw [hM,List.length_append,List.length_map,List.length_map,hn]
    obtain ⟨l₁,l₂,hM₃⟩ := List.length_eq_two.mp hM₂
    have h₅ (q : Event) (θ : Sphere) : (s.fields.map (G.size · q θ)).prod *
        (L.map (G.outsideSize · q)).prod = l₁ q θ * l₂ q θ := by
      have h := congrArg (fun M : List (Event → Sphere → ℝ) => (M.map fun l => l q θ).prod)
        (hM.symm.trans hM₃)
      simpa [List.map_map,Function.comp_def] using h
    refine P.pair_own m (hM₁ l₁ (by rw [hM₃]; simp)) (hM₁ l₂ (by rw [hM₃]; simp))
      fun q hq θ hθ => ?_
    have h₆ := G.lapse_power hq θ s.power_mem
    refine (norm_smul (‖G.outsideProduct e q L‖ : ℂ) (s.symbol P.symbol e q θ)).trans_le ?_
    rw [Complex.norm_real,norm_norm,G.outsideProduct_norm e hq,s.symbol_norm P.symbol e hq,hs,
      P.symbol.scalarSize_f hq,← abs_mul]
    calc _ = G.phase.b q θ ^ s.power * |P.symbol.f q θ| * ((s.fields.map (G.size · q θ)).prod *
          (L.map (G.outsideSize · q)).prod) := by ring
      _ ≤ 8 * |P.symbol.f q θ| * |l₁ q θ * l₂ q θ| := by
        rw [h₅]
        refine mul_le_mul (mul_le_mul_of_nonneg_right h₆.2 (abs_nonneg _)) (le_abs_self _) ?_
          (by positivity)
        rw [← h₅]
        exact mul_nonneg (List.prod_nonneg fun x hx => by
          obtain ⟨C,-,rfl⟩ := List.mem_map.mp hx
          exact G.size_nonneg _ _ _) (List.prod_nonneg fun x hx => by
            obtain ⟨O,-,rfl⟩ := List.mem_map.mp hx
            exact G.outsideSize_nonneg _ _)
  refine ((eLpNorm_mono_enorm fun q => (enorm_eq_self _).trans_le ((h₂ q).trans_eq
    (enorm_eq_self _).symm)).trans (h₁.1.trans (mul_le_mul' le_rfl h₃))).trans ?_
  rw [← ENNReal.ofReal_mul (P.lift_nonneg m _)]
  exact ENNReal.ofReal_le_ofReal (P.residual_real m hC₀.le (mul_comm _ _).le _)

end GeometryPair

end Curvature.Aggregation.CapInputs
