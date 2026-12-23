import Curvature.Aggregation.CoefficientBounds.TermPairing
import Curvature.Aggregation.CompactNormal.Adjoint

/-!
# The pairing of two scalars over `q`

For Lemma `st:fm144-3:compact-normal`. The rows `(Lf)G/q` and `fL'G/q` and the endpoint row `fG/q`
are quotients `X X'/q` of one scalar at each of the two angles. Both scalars are jointly smooth and
vanish off the cylinder of the cutoff, so all products are bounded and the symbol can be separated
on the slab and on every slice. The factor `1/q` is a normal monomial of the inverse degree two. If
the caps of the two scalars have the norms `W₀(k)c₀` and `W₁(k)c₁` in dual Lebesgue spaces, then the
pairing is at most `C E Λ⁻² θ₀⁻² c₀c₁`.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology
noncomputable section

namespace Curvature.Aggregation.CompactNormal

open Angular (Space Sphere)
open CapInputs
open CapTransfer (monomial separatedSymbol)
open Dispersive.Rays (joint_diff joint_L joint_N)
open GeometricRows (Term rowSymbol)
open Initial.Differentiate (unit)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open OrientedGram (derivative_off)

variable {S Kg : ℝ} {G : ChartedSlab S Kg} {κ : GeometryConstants}

/-! ### Scalars as arrays -/

/-- The array of rank zero with one real entry. -/
def single (x : ℝ) : Slots 0 := WithLp.toLp 2 fun _ => (x : ℂ)

theorem single_enorm (x : ℝ) : ‖single x‖ₑ = ‖x‖ₑ := by
  have h : ‖single x‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq]
    simp [single,Real.sqrt_sq_eq_abs]
  rw [← ofReal_norm,h,ofReal_norm]

theorem single_continuous : Continuous single :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => Complex.continuous_ofReal)

theorem single_cap {κ : PairConstants} (P : ScalarPair κ G) (m : Fin 2)
    (e : TransportCap.SliceFrame G.slab) (k : ℕ) (X : Event → Sphere → ℝ) (p : ℝ≥0∞)
    (μ : Measure Event) : eLpNorm (P.A m e 1 k fun q θ => single (X q θ)) p μ =
      eLpNorm (P.A m e 1 k fun q θ => (X q θ : ℂ)) p μ := by
  refine eLpNorm_congr_norm_ae (.of_forall fun q => ?_)
  let u : Slots 0 := WithLp.toLp 2 fun _ => 1
  have hu : ‖u‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [u]
  refine (ScalarPair.A_length e 1 k zero_le_one (L := ContinuousLinearMap.toSpanSingleton ℂ u)
    (Y := fun q θ => (X q θ : ℂ)) (fun x => ?_) fun θ _ => ?_).trans (one_mul _)
  · rw [ContinuousLinearMap.toSpanSingleton_apply,norm_smul,hu,mul_one,one_mul]
  · ext I
    exact (mul_one _).symm

/-! ### Scalars on the cylinder of the cutoff -/

/-- A jointly smooth scalar which vanishes off the cylinder of the cutoff. -/
structure CylinderScalar (P : GeometryPair κ G) (X : Event → Sphere → ℝ) : Prop where
  joint : G.phase.JointFunction X
  off : ∀ q : Event, q.1 ∈ Icc 0 S → q.2 ∉ P.ball → ∀ θ, X q θ = 0

section Scalars

variable {P : GeometryPair κ G} {X : Event → Sphere → ℝ}

theorem symbol_cylinder (P : GeometryPair κ G) : CylinderScalar P P.symbol.f where
  joint := P.symbol.f_joint
  off _ _ hq θ := P.scalar_off hq θ

variable (h : CylinderScalar P X)
include h

theorem cylinder_bounded : ∃ M : ℝ≥0, ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ,
    ‖X q θ‖ₑ ≤ P.ball.indicator (fun _ => (M : ℝ≥0∞)) q.2 := by
  have h₁ : ContinuousOn (Function.uncurry X) ((Icc 0 S ×ˢ P.ball) ×ˢ univ) :=
    (PhaseSlab.joint_continuousOn h.joint).mono
      (prod_mono (prod_mono subset_rfl (subset_univ _)) subset_rfl)
  obtain ⟨M,hM⟩ := ((isCompact_Icc.prod P.ball_compact).prod
    isCompact_univ).exists_bound_of_continuousOn h₁
  refine ⟨⟨|M|,abs_nonneg M⟩,fun q hq θ => ?_⟩
  by_cases hq' : q.2 ∈ P.ball
  · rw [indicator_of_mem hq',← ofReal_norm,← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((hM (q,θ) ⟨⟨hq,hq'⟩,mem_univ θ⟩).trans (le_abs_self M))
  · rw [h.off q hq hq' θ,enorm_zero]
    exact zero_le

theorem cylinder_diff {q : Event} (hq : q.1 ∈ Icc 0 S) (hq' : q.2 ∉ P.ball) (θ : Sphere)
    (v : ℝ × Space) :
    diff (E := Space) (Time.Domain.closedInterval G.pos) (fun q => X q θ) q v = 0 := by
  have h₁ : (diff (E := Space) (Time.Domain.closedInterval G.pos) (fun q => X q θ) q :
      ℝ × Space →L[ℝ] ℝ) = 0 :=
    derivative_off P.ball_compact.isClosed (fun r hr hr' => h.off r hr.1 hr' θ) ⟨hq,mem_univ _⟩ hq'
  exact DFunLike.congr_fun h₁ v

theorem cylinder_null : CylinderScalar P fun q θ => G.nullD θ (fun q => X q θ) q where
  joint := joint_diff h.joint joint_L
  off _ hq hq' θ := cylinder_diff h hq hq' θ _

theorem cylinder_normal : CylinderScalar P fun q θ => G.normalD θ (fun q => X q θ) q where
  joint := slope_joint G.phase h.joint
  off _ hq hq' θ := cylinder_diff h hq hq' θ _

end Scalars

/-! ### The measures of the pairings -/

/-- The measures of the two pairings, for which bounded products on the cylinder of the cutoff are
integrable with the spectral weights. -/
structure PairMeasure (P : GeometryPair κ G) (μ : Measure Event) : Prop where
  finite : SFinite μ
  mem : ∀ᵐ q ∂μ, q.1 ∈ Icc 0 S
  product : ∀ (C : ℝ≥0) (M : Event → Space × Space → ℝ≥0∞), (∀ q : Event, q.1 ∈ Icc 0 S →
    ∀ z ∈ P.annularCap 0 ×ˢ P.annularCap 1,
      M q z ≤ P.ball.indicator (fun _ => (C : ℝ≥0∞)) q.2) →
    ∫⁻ p : Event × (Space × Space), ‖pairWeight (P.η 0) (P.η 1) P.spectral.v p.2‖ₑ *
      M p.1 p.2 ∂μ.prod volume < ⊤

variable (P : GeometryPair κ G)

theorem volume_measure : PairMeasure P G.dV where
  finite := G.physical_measures.1
  mem := G.physical_measures.2.1
  product _ _ hM := (P.compact_product hM).1

theorem slice_measure {t : ℝ} (ht : t ∈ Icc 0 S) :
    PairMeasure P ((PhaseSlab.sliceVolume G.slab t).map (Prod.mk t)) where
  finite := (G.physical_measures.2.2 t ht).1
  mem := (G.physical_measures.2.2 t ht).2
  product _ M hM := by
    rw [GeometricRows.slice_lintegral t fun p =>
      ‖pairWeight (P.η 0) (P.η 1) P.spectral.v p.2‖ₑ * M p.1 p.2]
    exact (P.compact_product hM).2 t ht

/-! ### The pairing -/

/-- The factor `1/q`. -/
def quotientTerm : Term Empty := ⟨1,[],[],1,0,[]⟩

theorem quotientTerm_degree : quotientTerm.degree = 2 := rfl

theorem quotient_monomial (e : TransportCap.SliceFrame G.slab) (q : Event) (θ θ' : Sphere)
    (J : Fin quotientTerm.vectors.length → Fin 3) :
    monomial e quotientTerm.monomial q θ θ' J = (Canonical.q G.phase q θ θ')⁻¹ := by
  haveI : IsEmpty (Fin quotientTerm.vectors.length) := inferInstanceAs (IsEmpty (Fin 0))
  change (1:ℝ) * 1 * (∏ i, _) / ((G.slab.slice q (G.N q θ) (G.N q θ') - 1) ^ 1 * _ ^ 0) = _
  rw [Finset.univ_eq_empty,Finset.prod_empty,pow_one,pow_zero,mul_one,mul_one,mul_one,one_div]
  rfl

/-- Two scalars on the cylinder of the cutoff, whose caps are bounded in dual Lebesgue spaces. The
constant depends only on the constants of the datum. -/
theorem quotient_pairing {μ : Measure Event} (hμ : PairMeasure P μ) {X X' : Event → Sphere → ℝ}
    (hX : CylinderScalar P X) (hX' : CylinderScalar P X') {a b : ℝ≥0∞} (hab : a⁻¹ + b⁻¹ = 1⁻¹)
    {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (h₀ : ∀ k, eLpNorm (P.A 0 P.frame 1 k fun q θ => (X q θ : ℂ)) a μ ≤
      ENNReal.ofReal (P.W 0 k * c₀))
    (h₁ : ∀ k, eLpNorm (P.A 1 P.frame 1 k fun q θ => (X' q θ : ℂ)) b μ ≤
      ENNReal.ofReal (P.W 1 k * c₁)) :
    ‖P.pairing μ (rowSymbol fun q θ θ' => X q θ * X' q θ' / Canonical.q G.phase q θ θ')‖ ≤
      termConstant κ quotientTerm *
        (P.E * (P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-2:ℤ) * (c₀ * c₁))) := by
  haveI := hμ.finite
  obtain ⟨M₀,b₀⟩ := cylinder_bounded hX
  obtain ⟨M₁,b₁⟩ := cylinder_bounded hX'
  have hi : (1:ℤ) ∈ Icc (0:ℤ) 2 := ⟨by norm_num,by norm_num⟩
  have h1 : ‖single 1‖ₑ = 1 := by rw [single_enorm,enorm_one]
  let I : Fin 0 → Fin 3 := fun n => n.elim0
  let J (n : Fin quotientTerm.vectors.length) : Fin 3 := (quotientTerm.vectors.get n).2
  let Y (q : Event) (θ : Sphere) : Slots 0 := single (X q θ)
  let Y' (q : Event) (θ : Sphere) : Slots 0 := single (X' q θ)
  have hY : JointBorel S Y :=
    single_continuous.measurable.comp (TransportCap.joint_borel hX.joint)
  have hY' : JointBorel S Y' :=
    single_continuous.measurable.comp (TransportCap.joint_borel hX'.joint)
  have hr (q : Event) (θ : Sphere) (n : Fin 0 → Fin 3) : (Y' q θ n).im = 0 := Complex.ofReal_im _
  have hraw := hμ.product (M₀ * M₁)
    (fun q z => ‖Y q (unit z.1)‖ₑ * ‖Y' q (unit z.2)‖ₑ * ‖single 1‖ₑ) fun q hq z _ => by
      rw [h1,mul_one,single_enorm,single_enorm]
      have a₁ := b₀ q hq (unit z.1)
      have a₂ := b₁ q hq (unit z.2)
      by_cases hq' : q.2 ∈ P.ball
      · rw [indicator_of_mem hq'] at a₁ a₂ ⊢
        rw [ENNReal.coe_mul]
        exact mul_le_mul' a₁ a₂
      · rw [indicator_of_notMem hq'] at a₁ ⊢
        rw [le_zero_iff.mp a₁,zero_mul]
  have hcap (m n : ℕ) : ∫⁻ q, ‖P.A 0 P.frame 1 m Y q‖ₑ * ‖P.A 1 P.frame 1 n Y' q‖ₑ *
      ‖single 1‖ₑ ∂μ ≤ ENNReal.ofReal (P.D m * P.D n * P.E * (c₀ * c₁)) := by
    have a₁ := CapTransfer.cap_length_measurable P P.frame hμ.mem 0 1 m
      (hY.on_cap P.toScalarPair 0)
    have a₂ := CapTransfer.cap_length_measurable P P.frame hμ.mem 1 1 n
      (hY'.on_cap P.toScalarPair 1)
    calc _ = eLpNorm (fun q => ‖P.A 0 P.frame 1 m Y q‖ₑ * ‖P.A 1 P.frame 1 n Y' q‖ₑ) 1 μ := by
          rw [eLpNorm_one_eq_lintegral_enorm]
          refine lintegral_congr fun q => ?_
          rw [h1,mul_one]
          rfl
      _ ≤ eLpNorm (fun q => ‖P.A 0 P.frame 1 m Y q‖ₑ) a μ *
          eLpNorm (fun q => ‖P.A 1 P.frame 1 n Y' q‖ₑ) b μ :=
        Background.holder_nonnegative hab a₁ a₂
      _ ≤ ENNReal.ofReal (P.W 0 m * c₀) * ENNReal.ofReal (P.W 1 n * c₁) := by
          rw [eLpNorm_enorm,eLpNorm_enorm]
          exact mul_le_mul' ((single_cap P.toScalarPair 0 P.frame m X a μ).trans_le (h₀ m))
            ((single_cap P.toScalarPair 1 P.frame n X' b μ).trans_le (h₁ n))
      _ = _ := by
          rw [← ENNReal.ofReal_mul (mul_nonneg (P.W_nonneg 0 m) hc₀)]
          congr 1
          rw [ScalarPair.W,ScalarPair.W,GeometryPair.E]
          ring
  have h := (CapTransfer.separate_measure P P.frame quotientTerm.monomial
    (componentProduct (quotientTerm.coeff : ℂ) J I I I) (O := fun _ => single 1) hμ.mem hi hi
    (hY.on_cap P.toScalarPair 0) (hY'.on_cap P.toScalarPair 1) measurable_const hraw.ne
    (mul_nonneg hc₀ hc₁) fun m n => by
      rw [CapTransfer.conj_real hr]
      exact hcap m n).2
  have hs : P.pairing μ (separatedSymbol P.frame quotientTerm.monomial
      (componentProduct (quotientTerm.coeff : ℂ) J I I I) 1 1 Y Y' fun _ => single 1) =
        P.pairing μ (rowSymbol fun q θ θ' => X q θ * X' q θ' / Canonical.q G.phase q θ θ') := by
    refine pairing_congr (hμ.mem.mono fun q hq z hz => ?_)
    have h₂ : (componentProduct (quotientTerm.coeff : ℂ) J I I I).value
        (monomial P.frame quotientTerm.monomial q (unit z.1) (unit z.2)) (Y q (unit z.1))
          (Y' q (unit z.2)) (single 1) =
        ((X q (unit z.1) * X' q (unit z.2) / Canonical.q G.phase q (unit z.1) (unit z.2) : ℝ) :
          ℂ) := by
      rw [componentProduct_value,quotient_monomial]
      change ((1:ℝ) : ℂ) * _ * ((X q (unit z.1) : ℂ) * (X' q (unit z.2) : ℂ) * ((1:ℝ) : ℂ)) = _
      push_cast
      ring
    rw [separatedSymbol,h₂,rowSymbol,← Complex.ofReal_mul,zpow_neg_one,zpow_neg_one,← mul_inv,
      div_eq_inv_mul (X q (unit z.1) * X' q (unit z.2) / _)]
  rw [hs,transfer_component,Term.monomial_power,quotientTerm_degree] at h
  refine h.trans_eq ?_
  rw [show (-1 - 1 : ℤ) = -2 by norm_num]
  ring

end Curvature.Aggregation.CompactNormal
