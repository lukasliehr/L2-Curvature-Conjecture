import Curvature.Aggregation.AngularSlots.Symbols
import Curvature.Optical.Buffer.Angular.ShearGradient
import Curvature.Optical.CapProducts.RayTransport.Lengths

/-!
# The split of a slot into its centre and a residual

For `st:fd144-1:single-slots` and `st:fd144-1:sharp-pair`. The cap of `b^r f Z` is the tensor
product of the value of `Z` at the centre with the scalar cap plus the cap of `b^r f (Z - Z_σ)`,
at almost every point. The amplitude satisfies `|b^r f| ≤ 8 C₀ e` and `|f| ≤ K₁ e χ₀`. The
coefficients `ζ` and `α` are controlled through `|(k₁)_ω - (k₁)_σ| ≤ 4 K δ |k|`.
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

/-! ### The second form in the direction of the normals -/

namespace ChartedSlab

variable (G : ChartedSlab S Kg) {q : Event} (hq : q.1 ∈ Icc 0 S)
include hq

theorem second_form_le (θ : Sphere) (v w : Space) : |G.slab.k q v w| ≤
    G.size .k q θ * (G.slab.length q v * G.slab.length q w) := by
  have h := Optical.CapProducts.value_le G.slab hq (two (Buffer.secondForm G.slab q))
    ![((0:ℝ),v),((0:ℝ),w)]
  rw [Fin.prod_univ_two] at h
  change |G.slab.k q v w| ≤ _ * (PhaseSlab.vsize G.slab q ((0:ℝ),v) *
    PhaseSlab.vsize G.slab q ((0:ℝ),w)) at h
  rw [PhaseSlab.vsize_slice G.slab hq,PhaseSlab.vsize_slice G.slab hq] at h
  exact h.trans_eq (congrArg (· * _) (G.ordinary_k hq θ))

/-- The increment of `k₁ = k(N,·) - k(N,N)N` is at most four times the one of the normal. -/
theorem kappa_increment (θ θ' : Sphere) : G.increment .k₁ q θ θ' ≤
    4 * G.slab.length q (PhaseSlab.normal G.phase q θ - PhaseSlab.normal G.phase q θ') *
      G.size .k q θ := by
  set N := PhaseSlab.normal G.phase q θ with hN
  set N' := PhaseSlab.normal G.phase q θ' with hN'
  set g := G.slab.length q (N - N') with hg
  set κ := G.size .k q θ with hκ
  have hκ₀ : 0 ≤ κ := G.size_nonneg _ _ _
  have hg₀ : 0 ≤ g := Real.sqrt_nonneg _
  have h₁ : G.slab.length q N = 1 := Buffer.normal_length_one (P := G.phase) (θ := θ) hq
  have h₂ : G.slab.length q N' = 1 := Buffer.normal_length_one (P := G.phase) (θ := θ') hq
  set a : Space →L[ℝ] ℝ := Canonical.k₁ G.phase q θ - Canonical.k₁ G.phase q θ' with ha
  have h₃ (Y : Space) : |a Y| ≤ 4 * g * κ * G.slab.length q Y := by
    have h₄ : a Y = G.slab.k q (N - N') Y - G.slab.slice q Y (N - N') * G.slab.k q N N -
        G.slab.slice q Y N' * (G.slab.k q (N - N') N + G.slab.k q N' (N - N')) := by
      change G.slab.k q N (PhaseSlab.projN G.phase q θ Y) -
        G.slab.k q N' (PhaseSlab.projN G.phase q θ' Y) = _
      rw [PhaseSlab.projN_apply,PhaseSlab.projN_apply,← hN,← hN']
      simp only [map_sub,map_smul,sub_apply,smul_eq_mul]
      ring
    have h₅ := G.second_form_le hq θ (N - N') Y
    have h₆ := G.second_form_le hq θ N N
    have h₇ := G.second_form_le hq θ (N - N') N
    have h₈ := G.second_form_le hq θ N' (N - N')
    have h₉ := Buffer.slice_abs_le (D := G.slab) hq Y (N - N')
    have h₁₀ := Buffer.slice_abs_le (D := G.slab) hq Y N'
    rw [h₁,mul_one,mul_one] at h₆
    rw [h₁,mul_one] at h₇
    rw [h₂,one_mul] at h₈
    rw [h₂,mul_one] at h₁₀
    have hY : 0 ≤ G.slab.length q Y := Real.sqrt_nonneg _
    rw [h₄]
    refine (abs_sub _ _).trans ?_
    refine (add_le_add (abs_sub _ _) (abs_mul _ _).le).trans ?_
    rw [abs_mul]
    have h₁₁ := mul_le_mul h₉ h₆ (abs_nonneg _) (mul_nonneg hY hg₀)
    have h₁₂ := mul_le_mul h₁₀ ((abs_add_le _ _).trans (add_le_add h₇ h₈)) (abs_nonneg _) hY
    linarith
  have h₄ : G.increment .k₁ q θ θ' = G.slab.length q (Canonical.raise G.slab q a) := by
    rw [increment,tensor,Canonical.raise_length (D := G.slab) hq]
    exact congrArg (Canonical.len G.slab q) (ContinuousMultilinearMap.ext fun _ => rfl)
  rw [h₄]
  set X := Canonical.raise G.slab q a with hX
  have h₅ : G.slab.length q X ^ 2 = a X := by
    rw [Buffer.length_eq_sqrt,Real.sq_sqrt (PhaseSlab.slice_nonneg (D := G.slab) hq _)]
    exact Canonical.raise_pair (D := G.slab) hq a X
  have h₆ := (le_abs_self _).trans (h₃ X)
  rw [← h₅,sq] at h₆
  have hl : 0 ≤ G.slab.length q X := Real.sqrt_nonneg _
  rcases hl.eq_or_lt with h | h
  · rw [← h]
    positivity
  · exact le_of_mul_le_mul_right h₆ h

end ChartedSlab

/-! ### The split at the centre -/

namespace ScalarPair

variable {κ : PairConstants} {G : ChartedSlab S Kg} (P : ScalarPair κ G) (m : Fin 2)

theorem joint_weighted (r : ℤ) : JointBorel S (P.symbol.weighted r) := by
  have h₁ : JointBorel S P.symbol.f := TransportCap.joint_borel P.symbol.f_joint
  have h₂ : JointBorel S G.phase.b :=
    TransportCap.joint_borel (Optical.PhaseSlab.joint_b (P := G.phase))
  exact Complex.measurable_ofReal.comp ((h₂.pow_const r).mul h₁)

theorem _root_.Curvature.Aggregation.CapInputs.JointBorel.on_cap {W : Type*} [MeasurableSpace W]
    {Y : Event → Sphere → W} (hY : JointBorel S Y) : P.Borel m Y :=
  hY.comp (measurable_inclusion (prod_mono le_rfl (subset_univ _)))

theorem weighted_supported (r : ℤ) : P.Supported m (P.symbol.weighted r) := by
  intro q hq θ _ h
  have h₁ : P.symbol.f q θ = 0 := P.symbol.off q hq θ h
  rw [SymbolData.weighted,h₁,mul_zero,Complex.ofReal_zero]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem Supported.smul {f : Event → Sphere → ℂ} (h : P.Supported m f) (Z : Event → Sphere → W) :
    P.Supported m fun q θ => f q θ • Z q θ := fun q hq θ hθ h' =>
  (congrArg (· • Z q θ) (h q hq θ hθ h')).trans (zero_smul _ _)

/-- The scalar cap converges at almost every point. -/
theorem scalar_converges (e : SliceFrame G.slab) {i : ℤ} (hi : i ∈ Icc (0:ℤ) 2) (k : ℕ) {r : ℤ}
    (hr : r ∈ Icc (-3:ℤ) 3) : ∀ᵐ q ∂G.dV, P.Converges m e i k (P.symbol.weighted r) q := by
  refine (P.lift_bulk m e k hi (JointBorel.on_cap P m (P.joint_weighted r)) (p := ⊤)
    (by simp)).2.2 (ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 8 * κ.single.C * P.symbol.e))
      (iSup₂_le fun θ hθ => ?_))
  rw [eLpNorm_exponent_top]
  refine essSup_le_of_ae_le _ (G.dV_mem.mono fun q hq => ?_)
  exact (ofReal_norm _).symm.trans_le (ENNReal.ofReal_le_ofReal (P.weighted_le m hq hθ hr))

variable [MeasurableSpace W] [BorelSpace W]

theorem total_borel (e : SliceFrame G.slab) (i : ℤ) (k : ℕ) {Y : Event → Sphere → W}
    (hY : P.Borel m Y) : Measurable ((Icc 0 S ×ˢ univ).restrict (P.total m e i k Y)) :=
  (congrArg (fun f => Measurable ((Icc 0 S ×ˢ univ).restrict f))
    ((P.cap m).total_eq e (-i) k Y)).mpr
      (TransportCap.Operator.absolute_borel (o := (P.cap m).capData.operator e) (a := -i) (k := k)
        hY)

theorem total_measurable (e : SliceFrame G.slab) (i : ℤ) (k : ℕ) {Y : Event → Sphere → W}
    (hY : P.Borel m Y) : AEMeasurable (P.total m e i k Y) G.dV :=
  (slab_strongly G.dV_mem (P.total_borel m e i k hY)).aemeasurable

theorem centre_measurable [SecondCountableTopology W] {T : Event → W}
    (hT : Measurable ((Icc 0 S ×ˢ univ).restrict T)) (e : SliceFrame G.slab) (i : ℤ) (k : ℕ)
    (r : ℤ) :
    AEMeasurable (fun q => ‖capTensor (T q) (P.A m e i k (P.symbol.weighted r) q)‖ₑ) G.dV := by
  simp only [capTensor_enorm]
  exact (slab_strongly G.dV_mem hT).enorm.mul (P.scalar_strongly m e i k r).enorm

variable [FiniteDimensional ℂ W]

/-- The cap of `b^r f Z` is bounded by the product of the centre value with the scalar cap and
the own `L²` norm of the residual. -/
theorem slot_split {Z : Event → Sphere → W} (hZ : JointBorel S Z) (e : SliceFrame G.slab) {i : ℤ}
    (hi : i ∈ Icc (0:ℤ) 2) (k : ℕ) {r : ℤ} (hr : r ∈ Icc (-3:ℤ) 3) :
    eLpNorm (P.A m e i k fun q θ => P.symbol.weighted r q θ • Z q θ) 2 G.dV ≤
      eLpNorm (fun q => capTensor (Z q (P.ν m)) (P.A m e i k (P.symbol.weighted r) q)) 2 G.dV +
        ENNReal.ofReal (64 * √(1 + |κ.ℓ|) * (P.D k * P.γ m * √P.spectral.Λ)) *
          G.own (P.B m) 2 fun q θ => P.symbol.weighted r q θ • (Z q θ - Z q (P.ν m)) := by
  set R := fun q θ => P.symbol.weighted r q θ • (Z q θ - Z q (P.ν m)) with hR
  have hZ₀ : JointBorel S fun q (_ : Sphere) => Z q (P.ν m) := .of_slab (hZ.at_angle (P.ν m))
  have hR₁ : JointBorel S R := (P.joint_weighted r).comp₂ (hZ.comp₂ hZ₀
    (Φ := fun x y => x - y) (continuous_fst.sub continuous_snd).measurable)
      (Φ := fun c x => c • x) (continuous_fst.smul continuous_snd).measurable
  have h₁ := P.lift_face m e k hi (hR₁.on_cap P m) ((P.weighted_supported m r).smul P m _)
    (p := 2) (by norm_num) le_rfl
  have h₂ : ∀ᵐ q ∂G.dV, ‖P.A m e i k (fun q θ => P.symbol.weighted r q θ • Z q θ) q‖ₑ ≤
      ‖capTensor (Z q (P.ν m)) (P.A m e i k (P.symbol.weighted r) q)‖ₑ + P.total m e i k R q := by
    filter_upwards [P.scalar_converges m e hi k hr,G.dV_mem] with q hq hq'
    have h₃ := A_map (P := P) (m := m) e i k (q := q) (Y := P.symbol.weighted r)
      (X := fun q θ => P.symbol.weighted r q θ • Z q (P.ν m))
      (ContinuousLinearMap.toSpanSingleton ℂ (Z q (P.ν m))) (fun _ _ => rfl) hq
    refine (A_split e i k hq' h₃.1 (hR₁.on_cap P m) fun θ _ => ?_).trans_eq ?_
    · rw [hR,← smul_add,add_sub_cancel]
    · rw [h₃.2]
      rfl
  have : ProperSpace W := FiniteDimensional.proper_rclike ℂ W
  refine (norm_split (P.centre_measurable m (hZ.at_angle (P.ν m)) e i k r)
    (P.total_measurable m e i k (hR₁.on_cap P m)) h₂ (by norm_num)).trans ?_
  exact add_le_add (eLpNorm_enorm _).le h₁.1

end ScalarPair

end Curvature.Aggregation.CapInputs
