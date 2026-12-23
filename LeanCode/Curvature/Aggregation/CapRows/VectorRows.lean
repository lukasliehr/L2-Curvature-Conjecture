import Curvature.Aggregation.CompactEstimates.MeasurePairing

/-!
# Rows with the screen vector of the second angle

For Lemma `st:fd137-2:basic-rows` and Theorem `st:p1-source:tests`. For the unit normals of a pair
the vector `U = N - sN'` divided by `q^a` is a normal monomial with one vector slot. This slot is
contracted with the covector `d_{P'}g` at the second angle, which gives the rows `X U(g)/q^a`, or
with the outside covector `g(∇log n,·)`, which gives the rows `X g(∇log n,U) X'/q^a`. For the volume
`dV` and for the volumes of the slices such a row over `λλ'` is absolutely integrable, and its
pairing is at most `C Λ⁻² θ₀^(1-2a) E L` if the products of the caps of the two symbols are at most
`D_m D_n E L` in `L¹`. By the Hölder inequality this follows from bounds of the two caps in dual
Lebesgue spaces.
-/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section

namespace Curvature.Aggregation.CapRows

open Angular (Space Sphere σ)
open Angular.Assembled (NormalMonomial PairVector)
open CapInputs
open CapInputs.ChartedSlab (covArray)
open CapTransfer (Contraction monomial transferConstant)
open CompactEstimates (RowPairing measure_contraction)
open CompactNormal
open Dispersive.Rays (joint_const joint_eval joint_gradP)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open TransportCap (SliceFrame joint_borel)

variable {S Kg : ℝ} {G : ChartedSlab S Kg}

/-! ### The monomials `U/q^a` and their contractions -/

/-- The vector `U/q^a`. -/
def screenMonomial (a : ℕ) : NormalMonomial 1 := ⟨[],[],fun _ => .U,a,0⟩

theorem screenMonomial_power (a : ℕ) : (screenMonomial a).power = 1 - 2 * a := by
  have h : (screenMonomial a).small = 1 := by
    simp [screenMonomial,NormalMonomial.small,PairVector.small]
  rw [NormalMonomial.power,h]
  change ((1:ℕ) : ℤ) - 2 * a - 2 * ((0:ℕ) : ℤ) = _
  push_cast
  ring

theorem screen_components (e : SliceFrame G.slab) (a : ℕ) (q : Event) (θ θ' : Sphere)
    (J : Fin 1 → Fin 3) : monomial e (screenMonomial a) q θ θ' J =
      (e.basis q).equivFun (Canonical.U G.phase q θ θ') (J 0) /
        Canonical.q G.phase q θ θ' ^ a := by
  change (1:ℝ) * 1 * (∏ i : Fin 1, (e.basis q).equivFun (Canonical.U G.phase q θ θ') (J i)) /
    (Canonical.q G.phase q θ θ' ^ a * _ ^ 0) = _
  simp only [Fin.prod_univ_one,pow_zero,mul_one,one_mul]

/-- The vector slot of the monomial is contracted with the array at the second angle. -/
def slotContraction : Contraction 1 (Fin 0 → Fin 3) (Fin 1 → Fin 3) (Fin 0 → Fin 3) where
  terms := Fin 3
  coeff _ := 1
  slot n _ := n
  first _ i := i.elim0
  second n _ := n
  third _ i := i.elim0

/-- The vector slot of the monomial is contracted with the outside array. -/
def outerContraction : Contraction 1 (Fin 0 → Fin 3) (Fin 0 → Fin 3) (Fin 1 → Fin 3) where
  terms := Fin 3
  coeff _ := 1
  slot n _ := n
  first _ i := i.elim0
  second _ i := i.elim0
  third n _ := n

theorem covector_sum (b : Module.Basis (Fin 3) ℝ Space) (B : Space →L[ℝ] ℝ) (v : Space) :
    B v = ∑ i, b.equivFun v i * B (b i) := by
  conv_lhs => rw [← b.sum_equivFun v]
  simp only [map_sum,map_smul,smul_eq_mul]

section Values

variable (e : SliceFrame G.slab) (a : ℕ) (q : Event) (θ θ' : Sphere)

theorem slot_value (x : ℝ) (B : Space →L[ℝ] ℝ) :
    slotContraction.value (monomial e (screenMonomial a) q θ θ') (single x) (covArray e q B)
      (single 1) = ((x * B (Canonical.U G.phase q θ θ') /
        Canonical.q G.phase q θ θ' ^ a : ℝ) : ℂ) := by
  rw [covector_sum (e.basis q) B]
  change ∑ n : Fin 3, (1:ℂ) * (monomial e (screenMonomial a) q θ θ' (fun _ => n) : ℂ) *
    ((x : ℂ) * (B (e.basis q n) : ℂ) * ((1:ℝ) : ℂ)) = _
  simp only [screen_components]
  push_cast
  rw [Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun n _ => by ring

theorem outer_value (x y : ℝ) (B : Space →L[ℝ] ℝ) :
    outerContraction.value (monomial e (screenMonomial a) q θ θ') (single x) (single y)
      (covArray e q B) = ((x * (B (Canonical.U G.phase q θ θ') * y) /
        Canonical.q G.phase q θ θ' ^ a : ℝ) : ℂ) := by
  rw [covector_sum (e.basis q) B]
  change ∑ n : Fin 3, (1:ℂ) * (monomial e (screenMonomial a) q θ θ' (fun _ => n) : ℂ) *
    ((x : ℂ) * (y : ℂ) * (B (e.basis q n) : ℂ)) = _
  simp only [screen_components]
  push_cast
  rw [Finset.sum_mul,Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun n _ => by ring

end Values

/-! ### The gradient of a scalar in the screens -/

section Slope

variable (e : SliceFrame G.slab) {g : Event → Sphere → ℝ}

/-- The components of the covector `d_P g`. -/
def slopeArray (g : Event → Sphere → ℝ) (q : Event) (θ : Sphere) : Slots 1 :=
  covArray e q (Canonical.screenD G.phase q θ fun q => g q θ)

theorem covArray_length {q : Event} (hq : q.1 ∈ Icc 0 S) (B : Space →L[ℝ] ℝ) :
    ‖covArray e q B‖ = Canonical.len G.slab q (one B) := by
  rw [Canonical.len_frame (D := G.slab) hq (e.ortho q hq),EuclideanSpace.norm_eq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun I _ => ?_)
  exact congrArg (· ^ 2) (Complex.norm_real _)

theorem slopeArray_borel (hg : G.phase.JointFunction g) : JointBorel S (slopeArray e g) := by
  refine (G.tensor_borel e (joint_gradP hg)).congr fun q hq θ => ?_
  ext I
  refine congrArg Complex.ofReal ?_
  change _ = diff (E := Space) (Time.Domain.closedInterval G.pos) (fun q => g q θ) q
    (G.phase.proj q θ (0,e.basis q (I (0 : Fin 1))))
  rw [PhaseSlab.proj_slice]
  rfl

theorem slopeArray_bounded {κ : GeometryConstants} {P : GeometryPair κ G}
    (hg : CylinderScalar P g) : ∃ M : ℝ≥0, ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ,
      ‖slopeArray e g q θ‖ₑ ≤ P.ball.indicator (fun _ => (M : ℝ≥0∞)) q.2 := by
  obtain ⟨M,hM⟩ := G.length_bounded P.ball_compact
    (T := fun q θ => one (Canonical.screenD G.phase q θ fun q => g q θ)) fun v => by
      refine (PhaseSlab.joint_continuousOn (joint_eval (joint_gradP hg.joint)
        fun _ : Fin 1 => joint_const (v (0 : Fin 1)))).congr fun z hz => ?_
      change _ = diff (E := Space) (Time.Domain.closedInterval G.pos) (fun q => g q z.2) z.1
        (G.phase.proj z.1 z.2 (0,v (0 : Fin 1)))
      rw [PhaseSlab.proj_slice]
      rfl
  refine ⟨M,fun q hq θ => ?_⟩
  by_cases hq' : q.2 ∈ P.ball
  · rw [indicator_of_mem hq',← ofReal_norm,slopeArray,covArray_length e hq,
      ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hM q hq hq' θ)
  · have h : slopeArray e g q θ = 0 := by
      ext I
      exact Complex.ofReal_eq_zero.mpr (cylinder_diff hg hq hq' θ _)
    rw [h,enorm_zero]
    exact zero_le

end Slope

/-! ### The rows -/

theorem single_one : ‖single 1‖ₑ = 1 := by rw [single_enorm,enorm_one]

section Rows

variable {κ : GeometryConstants} (P : GeometryPair κ G) {μ : Measure Event}
    (hμ : PairMeasure P μ) (e : SliceFrame G.slab) {X X' : Event → Sphere → ℝ}
    (hX : CylinderScalar P X) (hX' : CylinderScalar P X') (a : ℕ) {L : ℝ} (hL : 0 ≤ L)
include hμ hX hX' hL

/-- The row `X U(X')/q^a`. -/
theorem slot_row (hcap : ∀ m n : ℕ, ∫⁻ q, ‖P.A 0 e 1 m (fun q θ => single (X q θ)) q‖ₑ *
      ‖P.A 1 e 1 n (slopeArray e X') q‖ₑ ∂μ ≤ ENNReal.ofReal (P.D m * P.D n * P.E * L)) :
    RowPairing P μ (fun q θ θ' => X q θ * Canonical.screenD G.phase q θ' (fun q => X' q θ')
        (Canonical.U G.phase q θ θ') / Canonical.q G.phase q θ θ' ^ a)
      (transferConstant κ (screenMonomial a) slotContraction *
        (P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (1 - 2 * a : ℤ) * (P.E * L))) := by
  obtain ⟨M₀,b₀⟩ := cylinder_bounded hX
  obtain ⟨M₁,b₁⟩ := slopeArray_bounded e hX'
  have h := measure_contraction P hμ e (screenMonomial a) slotContraction
    (Y := fun q θ => single (X q θ)) (Y' := slopeArray e X') (O := fun _ => single 1)
    (B := fun q θ θ' => X q θ * Canonical.screenD G.phase q θ' (fun q => X' q θ')
      (Canonical.U G.phase q θ θ') / Canonical.q G.phase q θ θ' ^ a)
    (fun q _ θ _ θ' _ => (slot_value e a q θ θ' (X q θ) _).symm)
    (single_continuous.measurable.comp (joint_borel hX.joint)) (slopeArray_borel e hX'.joint)
    measurable_const (fun _ _ _ => Complex.ofReal_im _) (M := M₀ * M₁ * 1)
    (fun q hq θ _ θ' _ => P.product_bounded
      (fun q hq θ => (single_enorm (X q θ)).trans_le (b₀ q hq θ)) b₁
        (fun q _ _ => single_one.trans_le (by rw [ENNReal.coe_one])) hq θ θ') hL fun m n => by
      refine le_of_eq_of_le (lintegral_congr fun q => ?_) (hcap m n)
      rw [single_one,mul_one]
  rwa [screenMonomial_power] at h

/-- The row `X g(∇log n,U) X'/q^a`. -/
theorem outer_row (hcap : ∀ m n : ℕ, ∫⁻ q, ‖P.A 0 e 1 m (fun q θ => single (X q θ)) q‖ₑ *
      ‖P.A 1 e 1 n (fun q θ => single (X' q θ)) q‖ₑ * ‖G.lapseArray e q‖ₑ ∂μ ≤
        ENNReal.ofReal (P.D m * P.D n * P.E * L)) :
    RowPairing P μ (fun q θ θ' => X q θ * (G.slab.slice q (Canonical.logGrad G.slab q)
        (Canonical.U G.phase q θ θ') * X' q θ') / Canonical.q G.phase q θ θ' ^ a)
      (transferConstant κ (screenMonomial a) outerContraction *
        (P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (1 - 2 * a : ℤ) * (P.E * L))) := by
  obtain ⟨M₀,b₀⟩ := cylinder_bounded hX
  obtain ⟨M₁,b₁⟩ := cylinder_bounded hX'
  obtain ⟨M₂,b₂⟩ := G.outsideSize_bounded P.ball_compact .acc
  have h := measure_contraction P hμ e (screenMonomial a) outerContraction
    (Y := fun q θ => single (X q θ)) (Y' := fun q θ => single (X' q θ)) (O := G.lapseArray e)
    (B := fun q θ θ' => X q θ * (G.slab.slice q (Canonical.logGrad G.slab q)
        (Canonical.U G.phase q θ θ') * X' q θ') / Canonical.q G.phase q θ θ' ^ a)
    (fun q _ θ _ θ' _ => (outer_value e a q θ θ' (X q θ) (X' q θ') _).symm)
    (single_continuous.measurable.comp (joint_borel hX.joint))
    (single_continuous.measurable.comp (joint_borel hX'.joint))
    (G.lapseArray_borel e) (fun _ _ _ => Complex.ofReal_im _) (M := M₀ * M₁ * M₂)
    (fun q hq θ _ θ' _ => P.product_bounded
      (fun q hq θ => (single_enorm (X q θ)).trans_le (b₀ q hq θ))
      (fun q hq θ => (single_enorm (X' q θ)).trans_le (b₁ q hq θ))
        (fun q hq hq' => by
          rw [← ofReal_norm,G.lapseArray_norm e hq,← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (b₂ q hq hq')) hq θ θ') hL hcap
  rwa [screenMonomial_power] at h

end Rows

/-! ### The Hölder inequality for two caps -/

section Caps

variable {κ : GeometryConstants} (P : GeometryPair κ G) (e : SliceFrame G.slab)

/-- The value of a cap depends only on the symbol at the point. -/
theorem cap_point {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] (m : Fin 2) (i : ℤ) (k : ℕ)
    {Y Y' : Event → Sphere → W} {q : Event} (h : ∀ θ ∈ P.B m, Y q θ = Y' q θ) :
    P.A m e i k Y q = P.A m e i k Y' q := by
  rw [P.A_apply,P.A_apply]
  refine setIntegral_congr_fun (P.cap m).cap_measurable fun θ hθ => ?_
  exact congrArg (fun y => ((((P.cap m).η θ : ℂ) * (P.cap m).datum.F (-i) θ
    (G.phase.phase θ q)) • TransportCap.power k (e.vector q ((P.cap m).w q θ)) y)) (h θ hθ)

variable {μ : Measure Event} (hμ : PairMeasure P μ) {r₀ r₁ : ℕ}
    {Y : Event → Sphere → Slots r₀} {Y' : Event → Sphere → Slots r₁}
include hμ

/-- The product of two caps which are bounded in dual Lebesgue spaces. -/
theorem cap_holder (hY : JointBorel S Y) (hY' : JointBorel S Y') {a b : ℝ≥0∞}
    (hab : a⁻¹ + b⁻¹ = 1⁻¹) {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀)
    (h₀ : ∀ k, eLpNorm (P.A 0 e 1 k Y) a μ ≤ ENNReal.ofReal (P.W 0 k * c₀))
    (h₁ : ∀ k, eLpNorm (P.A 1 e 1 k Y') b μ ≤ ENNReal.ofReal (P.W 1 k * c₁)) (m n : ℕ) :
    ∫⁻ q, ‖P.A 0 e 1 m Y q‖ₑ * ‖P.A 1 e 1 n Y' q‖ₑ ∂μ ≤
      ENNReal.ofReal (P.D m * P.D n * P.E * (c₀ * c₁)) := by
  have a₁ := CapTransfer.cap_length_measurable P e hμ.mem 0 1 m (hY.on_cap P.toScalarPair 0)
  have a₂ := CapTransfer.cap_length_measurable P e hμ.mem 1 1 n (hY'.on_cap P.toScalarPair 1)
  calc _ = eLpNorm (fun q => ‖P.A 0 e 1 m Y q‖ₑ * ‖P.A 1 e 1 n Y' q‖ₑ) 1 μ := by
        rw [eLpNorm_one_eq_lintegral_enorm]
        rfl
    _ ≤ eLpNorm (fun q => ‖P.A 0 e 1 m Y q‖ₑ) a μ * eLpNorm (fun q => ‖P.A 1 e 1 n Y' q‖ₑ) b μ :=
      Background.holder_nonnegative hab a₁ a₂
    _ ≤ ENNReal.ofReal (P.W 0 m * c₀) * ENNReal.ofReal (P.W 1 n * c₁) := by
        rw [eLpNorm_enorm,eLpNorm_enorm]
        exact mul_le_mul' (h₀ m) (h₁ n)
    _ = _ := by
        rw [← ENNReal.ofReal_mul (mul_nonneg (P.W_nonneg 0 m) hc₀)]
        congr 1
        rw [ScalarPair.W,ScalarPair.W,GeometryPair.E]
        ring

end Caps

end Curvature.Aggregation.CapRows
