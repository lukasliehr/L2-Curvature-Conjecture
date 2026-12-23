import Curvature.Aggregation.AngularSlots.DerivativeSlots
import Curvature.Aggregation.CapTransfer.SliceSymbols
import Curvature.Aggregation.CompactNormal.Commutator
import Curvature.Aggregation.OrientedGram.JointRows

/-!
# The own norm of the derivative of the normal slope

For Lemma `st:fm144-3:compact-normal`. The commutator bounds `|L(Nf)|` by `|∇(Lf)|`,
`|∇ log n| |Lf|`, `|d| |Nf|` and `(2|ζ| + |α| + |∇ log n|) |∇f|`, since `k₁ = ζ + α^♭`. By Hölder's
inequality at `6, 2` on every face, the face measure of the support of the cutoff and the bounds on
the sections, `‖L(Nf)‖_{own,3/2}` is at most a constant times `e`.
-/

open Filter Set MeasureTheory Metric Module
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Aggregation.CompactNormal

open Angular (Space Sphere)
open CapInputs CapTransfer
open Dispersive.Rays (joint_const joint_diff joint_L joint_N)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Canonical (alpha k₁ logGrad logGrad_pair raise raise_pair screenD zeta)
open Optical.NormalData (Event)
open Optical.PhaseSlab (projN)
open OrientedGram (derivative_off joint_smooth)
open Slab (side)
open TransportCap (SliceFrame joint_borel)

variable {S Kg : ℝ} {G : ChartedSlab S Kg}

/-! ### The pointwise estimate -/

section Pointwise

variable {f : Event → ℝ} (hf : ContDiffOn ℝ ∞ f (side (Icc 0 S) Space)) {q : Event}
    (hq : q.1 ∈ Icc 0 S) (θ : Sphere)
include hf hq

theorem spatial_le (X : Space) :
    |diff (E := Space) (Time.Domain.closedInterval G.pos) f q ((0:ℝ),X)| ≤
      G.gradient f q * G.slab.length q X := by
  rw [← gradient_pair hq (Buffer.function_of_contDiff hf)]
  exact Buffer.slice_abs_le (D := G.slab) hq _ _

/-- The derivative along `(ζ + k₁ - d_P log n)^♯`. -/
theorem commutator_le : |diff (E := Space) (Time.Domain.closedInterval G.pos) f q
      ((0:ℝ),raise G.slab q (commutatorForm G.phase q θ))| ≤
    (2 * G.size .zeta q θ + G.size .alpha q θ + G.lapseSlope q) * G.gradient f q := by
  have hs := Buffer.function_of_contDiff (J := Time.Domain.closedInterval G.pos) hf
  set g := G.slab.grad q f with hg
  have h₁ : diff (E := Space) (Time.Domain.closedInterval G.pos) f q
      ((0:ℝ),raise G.slab q (commutatorForm G.phase q θ)) =
        2 * G.slab.slice q (raise G.slab q (zeta G.phase q θ)) g +
          G.slab.slice q (alpha G.phase q θ) g -
            G.slab.slice q (logGrad G.slab q) (projN G.phase q θ g) := by
    rw [← gradient_pair hq hs,PhaseSlab.slice_symm G.slab hq,raise_pair (D := G.slab) hq,
      raise_pair (D := G.slab) hq,Canonical.alpha_pair G.phase θ hq,logGrad_pair (D := G.slab) hq]
    change zeta G.phase q θ g + k₁ G.phase q θ g - screenD G.phase q θ (logLapse G.slab) g = _
    rw [show screenD G.phase q θ (logLapse G.slab) g = diff (Time.Domain.closedInterval G.pos)
      (fun q => Real.log (G.slab.n q)) q ((0:ℝ),projN G.phase q θ g) from rfl]
    ring
  have h₂ := Buffer.slice_abs_le (D := G.slab) hq (raise G.slab q (zeta G.phase q θ)) g
  have h₃ := Buffer.slice_abs_le (D := G.slab) hq (alpha G.phase q θ) g
  have h₄ := (Buffer.slice_abs_le (D := G.slab) hq (logGrad G.slab q)
    (projN G.phase q θ g)).trans (mul_le_mul_of_nonneg_left (projection_length hq θ g)
      (Real.sqrt_nonneg _))
  rw [← G.size_zeta hq] at h₂
  rw [← G.size_alpha hq] at h₃
  change _ ≤ G.lapseSlope q * G.gradient f q at h₄
  change _ ≤ _ * G.gradient f q at h₂
  change _ ≤ _ * G.gradient f q at h₃
  rw [h₁]
  rw [abs_le] at h₂ h₃ h₄ ⊢
  constructor <;> linarith [h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2]

/-- `|L(Nf)| ≤ |∇(Lf)| + |∇ log n| |Lf| + |d| |Nf| + (2|ζ| + |α| + |∇ log n|) |∇f|`. -/
theorem second_le : |G.nullD θ (G.normalD θ f) q| ≤ G.gradient (G.nullD θ f) q +
    (G.lapseSlope q * |G.nullD θ f q| + (G.size .d q θ * |G.normalD θ f q| +
      (2 * G.size .zeta q θ + G.size .alpha q θ + G.lapseSlope q) * G.gradient f q)) := by
  have hl : ContDiffOn ℝ ∞ (G.nullD θ f) (side (Icc 0 S) Space) :=
    (hf.fderivWithin (NormalSlab.side_unique (Time.Domain.closedInterval G.pos) Space)
      (by simp)).clm_apply (Buffer.vector_contDiff (G.phase.smooth_L (mem_univ θ)))
  have hn : ContDiffOn ℝ ∞ (logLapse G.slab) (side (Icc 0 S) Space) := by
    refine ContDiffOn.log (fun p hp => ?_) fun p hp => (G.slab.positive p.1 hp.1 p.2).ne'
    exact G.slab.lapse_smoothWithin hp.1
  have h₁ := normal_commutator G.phase θ hf (p := q) ⟨hq,mem_univ _⟩
  change G.nullD θ (G.normalD θ f) q = G.normalD θ (G.nullD θ f) q +
    (G.normalD θ (logLapse G.slab) q * G.nullD θ f q + (G.phase.jet q θ).d * G.normalD θ f q +
      _) at h₁
  have h₂ := normal_le (G := G) hq θ (Buffer.function_of_contDiff
    (J := Time.Domain.closedInterval G.pos) hl)
  have h₃ : |G.normalD θ (logLapse G.slab) q * G.nullD θ f q| ≤
      G.lapseSlope q * |G.nullD θ f q| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (normal_le (G := G) hq θ (Buffer.function_of_contDiff
      (J := Time.Domain.closedInterval G.pos) hn)) (abs_nonneg _)
  have h₄ : |(G.phase.jet q θ).d * G.normalD θ f q| = G.size .d q θ * |G.normalD θ f q| := by
    rw [abs_mul,G.size_d hq]
  have h₅ := commutator_le (G := G) hf hq θ
  rw [h₁]
  refine (abs_add_le _ _).trans (add_le_add h₂ ((abs_add_le _ _).trans ?_))
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add h₃ h₄.le)) h₅).trans_eq ?_
  ring

end Pointwise

/-! ### Norms on the faces -/

section Borel

variable {X Y : Event → Sphere → ℝ} (hX : JointBorel S X) (hY : JointBorel S Y)
include hX

theorem borel_abs : JointBorel S fun q θ => |X q θ| := continuous_abs.measurable.comp hX

include hY

theorem borel_mul : JointBorel S fun q θ => X q θ * Y q θ :=
  hX.comp₂ hY (Φ := fun x y => x * y) measurable_mul

theorem borel_add : JointBorel S fun q θ => X q θ + Y q θ :=
  hX.comp₂ hY (Φ := fun x y => x + y) measurable_add

end Borel

/-- The length of the gradient of a jointly smooth function is jointly Borel. -/
theorem gradient_borel (e : SliceFrame G.slab) {f : Event → Sphere → ℝ}
    (hf : G.phase.JointFunction f) : JointBorel S fun q θ => G.gradient (fun q => f q θ) q := by
  have h₁ : JointBorel S fun q θ => ‖(WithLp.toLp 2 fun I => ((one (diff (E := Space)
      (Time.Domain.closedInterval G.pos) (fun q => f q θ) q) fun i =>
        ((0:ℝ),e.basis q (I i)) : ℝ) : ℂ) : Slots 1)‖ :=
    (G.components_borel e (T := fun q θ => one (diff (E := Space)
      (Time.Domain.closedInterval G.pos) (fun q => f q θ) q)) fun v =>
        joint_borel (joint_diff hf (joint_const (v 0)))).norm
  refine h₁.congr fun q hq θ => ?_
  refine (Canonical.len_lower (D := G.slab) hq _).symm.trans ?_
  rw [Canonical.len_frame (D := G.slab) hq (e.ortho q hq),EuclideanSpace.norm_eq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun I _ => congrArg (· ^ 2) ?_)
  refine Eq.trans ?_ (Complex.norm_real _).symm
  exact congrArg norm (gradient_pair hq (Buffer.function_of_contDiff (joint_smooth hf θ)) _)

/-- The own `L²` norm is bounded by the norms on the sections, since `S ≤ 1`. -/
theorem section_own {B : Set Sphere} {Y : Event → Sphere → ℝ} (hY : JointBorel S Y) {c : ℝ≥0∞}
    (h : ∀ t ∈ Icc 0 S, ∀ v, ∀ θ ∈ B, eLpNorm (fun x => Y (t,x) θ) 2 (G.area t v θ) ≤ c) :
    G.own B 2 Y ≤ c := by
  refine G.own_le_of fun θ hθ v => ?_
  have hA : MeasurableSet (Icc 0 S ×ˢ (univ : Set Space)) := measurableSet_Icc.prod .univ
  let g : Event → ℝ≥0∞ := (Icc 0 S ×ˢ univ).indicator fun q => ‖Y q θ‖ₑ ^ 2
  have hg : Measurable g := TransportCap.extend_measurable hA ((hY.at_angle θ).enorm.pow_const 2)
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp ?_
  rw [TransportCap.square_norm]
  have h₁ : ∫⁻ q, ‖Y q θ‖ₑ ^ 2 ∂G.face v θ = ∫⁻ q, g q ∂G.face v θ :=
    lintegral_congr_ae ((G.face_mem v θ).mono fun q hq =>
      (indicator_of_mem (show q ∈ Icc 0 S ×ˢ (univ : Set Space) from ⟨hq.1,mem_univ _⟩)
        fun q => ‖Y q θ‖ₑ ^ 2).symm)
  have h₂ : ∫⁻ q, g q ∂G.face v θ =
      ∫⁻ t in Icc 0 S, ∫⁻ x, g (t,x) ∂G.area t v θ := PhaseSlab.lintegral_face G.phase hg v θ
  rw [h₁,h₂]
  calc ∫⁻ t in Icc 0 S, ∫⁻ x, g (t,x) ∂G.area t v θ ≤ ∫⁻ _ in Icc 0 S, c ^ 2 := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
        have h₃ : ∫⁻ x, g (t,x) ∂G.area t v θ =
            eLpNorm (fun x => Y (t,x) θ) 2 (G.area t v θ) ^ 2 := by
          rw [TransportCap.square_norm]
          exact lintegral_congr fun x =>
            indicator_of_mem (show (t,x) ∈ Icc 0 S ×ˢ (univ : Set Space) from ⟨ht,mem_univ _⟩) _
        rw [h₃]
        exact pow_le_pow_left' (h t ht v θ hθ) 2
    _ = c ^ 2 * ENNReal.ofReal S := by
        rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero]
    _ ≤ c ^ 2 := mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr G.height_le)

/-! ### The own norm of `L(Nf)` -/

/-- The constant of the own norm of `L(Nf)`. -/
def ownConstant (κ : NormalConstants) : ℝ :=
  κ.Kb + κ.K₁ ^ 2 + 3 * (κ.K₁ * κ.Kb) + 2 * (κ.K₁ * κ.Kb ^ 2)

section Own

variable {κ : NormalConstants} (P : NormalPair κ G) (m : Fin 2)

/-- The factor `K₁ η` on the support of the cutoff. -/
def cutoffRate (q : Event) : ℝ :=
  {q : Event | q.2 ∈ tsupport P.symbol.χ₀}.indicator (fun _ => κ.K₁ * P.symbol.η) q

theorem support_measurable : MeasurableSet {q : Event | q.2 ∈ tsupport P.symbol.χ₀} :=
  (isClosed_tsupport _).measurableSet.preimage measurable_snd

theorem cutoff_own : G.own (P.B m) 6 (fun q _ => cutoffRate P q) ≤
    ENNReal.ofReal (κ.K₁ * P.symbol.η * κ.Kb) := by
  have hK : 0 ≤ κ.K₁ * P.symbol.η := mul_nonneg P.K₁_pos.le P.symbol.η_mem.1.le
  refine G.own_le_of fun θ hθ v => ?_
  refine (eLpNorm_indicator_const (support_measurable P) (by norm_num) (by norm_num)).trans_le ?_
  rw [ENNReal.ofReal_mul hK,Real.enorm_eq_ofReal hK]
  refine mul_le_mul' le_rfl ?_
  have h₁ := (P.normal m).cutoff v θ hθ
  rw [lintegral_indicator_one (support_measurable P)] at h₁
  have h₂ : (1:ℝ≥0∞) ≤ ENNReal.ofReal κ.Kb := ENNReal.one_le_ofReal.mpr κ.one_le_Kb
  refine (ENNReal.rpow_le_rpow h₁ (by positivity)).trans ?_
  refine (ENNReal.rpow_le_rpow_of_exponent_le h₂ ?_).trans_eq (ENNReal.rpow_one _)
  norm_num

/-- The derivatives of the symbol vanish off the support of the cutoff. -/
theorem symbol_derivative_off {q : Event} (hq : q.1 ∈ Icc 0 S)
    (h : q.2 ∉ tsupport P.symbol.χ₀) (θ : Sphere) :
    G.nullD θ (fun q => P.symbol.f q θ) q = 0 ∧ G.gradient (fun q => P.symbol.f q θ) q = 0 := by
  have h₁ : (diff (E := Space) (Time.Domain.closedInterval G.pos) (fun q => P.symbol.f q θ) q :
      ℝ × Space →L[ℝ] ℝ) = 0 := by
    refine derivative_off (isClosed_tsupport P.symbol.χ₀) (fun p _ hp => ?_) ⟨hq,mem_univ _⟩ h
    change Aggregation.CapInputs.traceAmplitude _ _ _ _ _ = 0
    rw [traceAmplitude,image_eq_zero_of_notMem_tsupport hp,zero_mul,zero_mul]
  refine ⟨DFunLike.congr_fun h₁ _,?_⟩
  have h₂ := gradient_pair (G := G) hq (Buffer.function_of_contDiff
    (joint_smooth P.symbol.f_joint θ)) (G.slab.grad q fun q => P.symbol.f q θ)
  rw [h₁,zero_apply] at h₂
  change √(G.slab.slice q _ _) = 0
  rw [h₂,Real.sqrt_zero]

theorem cutoffRate_nonneg (q : Event) : 0 ≤ cutoffRate P q :=
  indicator_nonneg (fun _ _ => mul_nonneg P.K₁_pos.le P.symbol.η_mem.1.le) q

theorem slope_cutoff {q : Event} (hq : q.1 ∈ Icc 0 S) {y : ℝ} (hy : 0 ≤ y)
    (h : q.2 ∉ tsupport P.symbol.χ₀ → y = 0) : G.lapseSlope q * y ≤ cutoffRate P q * y := by
  by_cases hs : q.2 ∈ tsupport P.symbol.χ₀
  · refine mul_le_mul_of_nonneg_right ?_ hy
    rw [cutoffRate,indicator_of_mem (show q ∈ {q : Event | q.2 ∈ tsupport P.symbol.χ₀} from hs)]
    exact P.lapse_slope_le hq
  · rw [h hs,mul_zero,mul_zero]

/-- The own `L²` norm of `∇f`. -/
theorem gradient_own : G.own (P.B m) 2 (fun q θ => G.gradient (fun q => P.symbol.f q θ) q) ≤
    ENNReal.ofReal (κ.Kb * P.symbol.e) :=
  section_own (gradient_borel P.frame P.symbol.f_joint) (P.normal m).gradient_section

/-- `‖2|ζ| + |α| + |∇ log n|‖_{own,6}` on the support of the cutoff. -/
theorem weight_own : G.own (P.B m) 6 (fun q θ => 2 * G.size .zeta q θ +
    (G.size .alpha q θ + cutoffRate P q)) ≤
      ENNReal.ofReal (κ.K₁ * P.symbol.η * (3 + κ.Kb)) := by
  have hK : 0 ≤ κ.K₁ * P.symbol.η := mul_nonneg P.K₁_pos.le P.symbol.η_mem.1.le
  have hKb : 0 ≤ κ.Kb := zero_le_one.trans κ.one_le_Kb
  have hc : JointBorel S fun q _ => cutoffRate P q :=
    .of_slab ((measurable_const.indicator (support_measurable P)).comp measurable_subtype_coe)
  have hz : JointBorel S fun q θ => 2 * G.size .zeta q θ :=
    (P.size_borel .zeta).const_mul 2
  have ha := P.size_borel .alpha
  have h₁ : G.own (P.B m) 6 (fun q θ => 2 * G.size .zeta q θ) ≤
      ENNReal.ofReal (2 * (κ.K₁ * P.symbol.η)) := by
    refine (G.own_scale (c := 2) (X₁ := G.size .zeta) fun q _ θ _ => ?_).trans ?_
    · rw [enorm_mul,Real.enorm_eq_ofReal zero_le_two]
    · rw [ENNReal.ofReal_mul zero_le_two]
      exact mul_le_mul' le_rfl ((P.geometry m).own .zeta (by simp) 6 (by simp))
  have h₂ : G.own (P.B m) 6 (fun q θ => G.size .alpha q θ + cutoffRate P q) ≤
      ENNReal.ofReal (κ.K₁ * P.symbol.η) + ENNReal.ofReal (κ.K₁ * P.symbol.η * κ.Kb) :=
    (G.own_split ha hc (by norm_num) fun q _ θ _ => enorm_add_le _ _).trans
      (add_le_add ((P.geometry m).own .alpha (by simp) 6 (by simp)) (cutoff_own P m))
  refine (G.own_split hz (borel_add ha hc) (by norm_num)
    fun q _ θ _ => enorm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  rw [← ENNReal.ofReal_add hK (mul_nonneg hK hKb),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- `‖L(Nf)‖_{own,3/2} ≤ C e`. -/
theorem second_own : G.own (P.B m) (3 / 2) (fun q θ =>
    G.nullD θ (G.normalD θ fun q => P.symbol.f q θ) q) ≤
      ENNReal.ofReal (ownConstant κ * P.symbol.e) := by
  have hη := P.symbol.η_mem
  have hK₁ := P.K₁_pos.le
  have hK : 0 ≤ κ.K₁ * P.symbol.η := mul_nonneg hK₁ hη.1.le
  have hKb : 0 ≤ κ.Kb := zero_le_one.trans κ.one_le_Kb
  have he := P.symbol.e_pos.le
  have h1 : (1:ℝ≥0∞) ≤ 3 / 2 := three_halves.1
  have hc : JointBorel S fun q _ => cutoffRate P q :=
    .of_slab ((measurable_const.indicator (support_measurable P)).comp measurable_subtype_coe)
  have jL := joint_diff P.symbol.f_joint (joint_L (P := G.phase))
  have jN := joint_diff P.symbol.f_joint (joint_N (P := G.phase))
  have b₁ : JointBorel S fun q θ => G.gradient (G.nullD θ fun q => P.symbol.f q θ) q :=
    gradient_borel P.frame jL
  have b₂ : JointBorel S fun q θ => |G.nullD θ (fun q => P.symbol.f q θ) q| :=
    borel_abs (joint_borel jL)
  have b₃ : JointBorel S fun q θ => |G.normalD θ (fun q => P.symbol.f q θ) q| :=
    borel_abs (joint_borel jN)
  have b₄ : JointBorel S fun q θ => G.gradient (fun q => P.symbol.f q θ) q :=
    gradient_borel P.frame P.symbol.f_joint
  have b₅ := P.size_borel .d
  have b₆ : JointBorel S fun q θ => 2 * G.size .zeta q θ +
      (G.size .alpha q θ + cutoffRate P q) :=
    borel_add ((P.size_borel .zeta).const_mul 2) (borel_add (P.size_borel .alpha) hc)
  have hn := (P.normal m).null
  have n₁ : G.own (P.B m) (3 / 2)
      (fun q θ => G.gradient (G.nullD θ fun q => P.symbol.f q θ) q) ≤
        ENNReal.ofReal (κ.Kb * P.symbol.e) := le_add_self.trans hn
  have n₂ : G.own (P.B m) (3 / 2)
      (fun q θ => cutoffRate P q * |G.nullD θ (fun q => P.symbol.f q θ) q|) ≤
        ENNReal.ofReal (κ.K₁ * P.symbol.η * κ.Kb * (κ.Kb * P.symbol.e)) := by
    rw [ENNReal.ofReal_mul (mul_nonneg hK hKb)]
    refine (G.own_holder holder_six_two hc b₂ fun q _ θ _ => (enorm_mul _ _).le).trans
      (mul_le_mul' (cutoff_own P m) ((G.own_mono fun q _ θ _ => ?_).trans
        (le_self_add.trans hn)))
    exact (Real.enorm_abs _).le
  have n₃ : G.own (P.B m) (3 / 2)
      (fun q θ => G.size .d q θ * |G.normalD θ (fun q => P.symbol.f q θ) q|) ≤
        ENNReal.ofReal (κ.K₁ * P.symbol.η * (κ.K₁ * P.symbol.e)) := by
    rw [ENNReal.ofReal_mul hK]
    refine (G.own_holder holder_six_two b₅ b₃ fun q _ θ _ => (enorm_mul _ _).le).trans
      (mul_le_mul' ((P.geometry m).own .d (by simp) 6 (by simp))
        ((G.own_mono fun q _ θ _ => ?_).trans (P.geometry m).symbol_normal))
    exact (Real.enorm_abs _).le
  have n₄ : G.own (P.B m) (3 / 2) (fun q θ => (2 * G.size .zeta q θ +
      (G.size .alpha q θ + cutoffRate P q)) * G.gradient (fun q => P.symbol.f q θ) q) ≤
        ENNReal.ofReal (κ.K₁ * P.symbol.η * (3 + κ.Kb) * (κ.Kb * P.symbol.e)) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact (G.own_holder holder_six_two b₆ b₄ fun q _ θ _ => (enorm_mul _ _).le).trans
      (mul_le_mul' (weight_own P m) (gradient_own P m))
  have n₅ := G.own_split (B := P.B m) (d := 3 / 2) (borel_mul b₅ b₃) (borel_mul b₆ b₄) h1
    (X := fun q θ => G.size .d q θ * |G.normalD θ (fun q => P.symbol.f q θ) q| +
      (2 * G.size .zeta q θ + (G.size .alpha q θ + cutoffRate P q)) *
        G.gradient (fun q => P.symbol.f q θ) q) fun q _ θ _ => enorm_add_le _ _
  have b₇ := borel_add (borel_mul b₅ b₃) (borel_mul b₆ b₄)
  have n₆ := G.own_split (B := P.B m) (d := 3 / 2) (borel_mul hc b₂) b₇ h1
    (X := fun q θ => cutoffRate P q * |G.nullD θ (fun q => P.symbol.f q θ) q| +
      (G.size .d q θ * |G.normalD θ (fun q => P.symbol.f q θ) q| +
        (2 * G.size .zeta q θ + (G.size .alpha q θ + cutoffRate P q)) *
          G.gradient (fun q => P.symbol.f q θ) q)) fun q _ θ _ => enorm_add_le _ _
  refine (G.own_split b₁ (borel_add (borel_mul hc b₂) b₇) h1
    fun q hq θ _ => ?_).trans ((add_le_add n₁ (n₆.trans (add_le_add n₂
      (n₅.trans (add_le_add n₃ n₄))))).trans ?_)
  · have h₁ := second_le (G := G) (joint_smooth P.symbol.f_joint θ) hq θ
    have h₂ := slope_cutoff P hq (abs_nonneg _) fun hs =>
      abs_eq_zero.mpr (symbol_derivative_off P hq hs θ).1
    have hg : 0 ≤ G.gradient (fun q => P.symbol.f q θ) q := Real.sqrt_nonneg _
    have h₃ := slope_cutoff P hq hg fun hs => (symbol_derivative_off P hq hs θ).2
    have h₄ : 0 ≤ G.gradient (G.nullD θ fun q => P.symbol.f q θ) q := Real.sqrt_nonneg _
    have h₅ := cutoffRate_nonneg P q
    have h₆ := G.size_nonneg .d q θ
    have h₇ := G.size_nonneg .zeta q θ
    have h₈ := G.size_nonneg .alpha q θ
    have h₉ : 0 ≤ cutoffRate P q * |G.nullD θ (fun q => P.symbol.f q θ) q| +
      (G.size .d q θ * |G.normalD θ (fun q => P.symbol.f q θ) q| +
        (2 * G.size .zeta q θ + (G.size .alpha q θ + cutoffRate P q)) *
          G.gradient (fun q => P.symbol.f q θ) q) := by positivity
    rw [Real.enorm_eq_ofReal h₄,Real.enorm_eq_ofReal h₉,← ENNReal.ofReal_add h₄ h₉,
      Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal (h₁.trans ?_)
    linarith
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hη' : P.symbol.η ≤ 1 := hη.2.trans (by norm_num)
    have k₁ : κ.K₁ * P.symbol.η ≤ κ.K₁ := mul_le_of_le_one_right hK₁ hη'
    calc _ = (κ.Kb + κ.K₁ * P.symbol.η * (κ.K₁ + 3 * κ.Kb + 2 * κ.Kb ^ 2)) *
          P.symbol.e := by ring
      _ ≤ (κ.Kb + κ.K₁ * (κ.K₁ + 3 * κ.Kb + 2 * κ.Kb ^ 2)) * P.symbol.e := by gcongr
      _ = ownConstant κ * P.symbol.e := by
        rw [ownConstant]
        ring

end Own

end Curvature.Aggregation.CompactNormal
