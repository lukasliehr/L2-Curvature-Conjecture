import Curvature.Aggregation.AngularSlots.Products
import Curvature.Aggregation.GeometricRows.Compact

/-!
# Bounded lengths on the cutoff cylinder

For the absolute convergence in Lemmas `st:fd144-1:scalar-rows`, `st:fd144-1:tensor-rows` and
`st:fd144-1:geometry-rows`. The coefficients, the compact scalars and their first derivatives are
jointly continuous on the closed slab times the sphere, so their lengths are bounded over a compact
set of points and all angles. The scalars and their derivatives vanish off the cylinder of the
cutoff. Hence the symbols of the slots are bounded and supported on this cylinder.
-/

open Filter Set MeasureTheory Metric Module
open scoped ContDiff ENNReal NNReal Topology
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere)
open Dispersive.Rays (joint_eval joint_const joint_diff joint_N joint_gradP joint_chi joint_zeta)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open Slab (side)
open TransportCap (SliceFrame)

variable {S Kg : ℝ}

namespace ChartedSlab

variable (G : ChartedSlab S Kg) {K : Set Space}

/-- A tensor of the slices, whose values on constant vectors are jointly continuous, has bounded
length over a compact set of points and all angles. -/
theorem length_bounded (hK : IsCompact K) {r : ℕ} {T : Event → Sphere → Space [×r]→L[ℝ] ℝ}
    (hT : ∀ v : Fin r → Space, ContinuousOn (fun z : Event × Sphere => T z.1 z.2 v)
      ((Icc 0 S ×ˢ univ) ×ˢ univ)) :
    ∃ C : ℝ≥0, ∀ q : Event, q.1 ∈ Icc 0 S → q.2 ∈ K → ∀ θ, Canonical.len G.slab q (T q θ) ≤ C := by
  obtain ⟨e,he⟩ := exists_smooth_frame G.slab
  let E (l : Fin 3) : Space := EuclideanSpace.single l 1
  have h₁ (q : Event) (θ : Sphere) (I : Fin r → Fin 3) : (T q θ fun i => e.basis q (I i)) =
      ∑ L : Fin r → Fin 3, (∏ i, (e.basis q (I i)) (L i)) * T q θ fun i => E (L i) := by
    have h₂ (v : Space) : v = ∑ l, v l • E l := by
      refine ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v).symm.trans
        (Finset.sum_congr rfl fun l _ => ?_)
      rw [EuclideanSpace.basisFun_apply]
      rfl
    calc (T q θ fun i => e.basis q (I i)) = T q θ fun i => ∑ l, (e.basis q (I i)) l • E l :=
          congrArg (T q θ) (funext fun i => h₂ _)
      _ = ∑ L : Fin r → Fin 3, T q θ fun i => (e.basis q (I i)) (L i) • E (L i) :=
          (T q θ).toMultilinearMap.map_sum fun i l => (e.basis q (I i)) l • E l
      _ = _ := Finset.sum_congr rfl fun L _ =>
          (T q θ).toMultilinearMap.map_smul_univ (fun i => (e.basis q (I i)) (L i)) _
  have h₃ (I : Fin r → Fin 3) : ContinuousOn
      (fun z : Event × Sphere => T z.1 z.2 fun i => e.basis z.1 (I i))
        ((Icc 0 S ×ˢ univ) ×ˢ univ) := by
    refine ContinuousOn.congr (f := fun z : Event × Sphere => ∑ L : Fin r → Fin 3,
      (∏ i, (e.basis z.1 (I i)) (L i)) * T z.1 z.2 fun i => E (L i)) ?_ fun z _ => h₁ z.1 z.2 I
    refine continuousOn_finsetSum _ fun L _ => (continuousOn_finsetProd _ fun i _ => ?_).mul (hT _)
    exact (EuclideanSpace.proj (𝕜 := ℝ) (L i)).continuous.comp_continuousOn
      ((he (I i)).2.continuousOn.comp continuousOn_fst fun z hz => hz.1)
  have h₄ : ContinuousOn (fun z : Event × Sphere =>
      √(∑ I : Fin r → Fin 3, ‖T z.1 z.2 fun i => e.basis z.1 (I i)‖ ^ 2))
        ((Icc 0 S ×ˢ K) ×ˢ univ) :=
    (Real.continuous_sqrt.comp_continuousOn (continuousOn_finsetSum _ fun I _ =>
      (h₃ I).norm.pow 2)).mono (prod_mono (prod_mono subset_rfl (subset_univ _)) subset_rfl)
  obtain ⟨M,hM⟩ := ((isCompact_Icc.prod hK).prod isCompact_univ).exists_bound_of_continuousOn h₄
  refine ⟨⟨|M|,abs_nonneg M⟩,fun q hq hq' θ => ?_⟩
  rw [Canonical.len_frame (D := G.slab) hq (e.ortho q hq)]
  exact ((le_abs_self _).trans (hM (q,θ) ⟨⟨hq,hq'⟩,mem_univ θ⟩)).trans (le_abs_self M)

/-- The values of the coefficients on constant vectors are jointly continuous. -/
theorem tensor_continuous (C : CapField) (v : Fin C.rank → Space) :
    ContinuousOn (fun z : Event × Sphere => G.tensor C z.1 z.2 v) ((Icc 0 S ×ˢ univ) ×ˢ univ) := by
  have hk (w : Space) : ContinuousOn
      (fun z : Event × Sphere => Canonical.k₁ G.phase z.1 z.2 w) ((Icc 0 S ×ˢ univ) ×ˢ univ) := by
    refine (PhaseSlab.joint_continuousOn (joint_eval (P := G.phase)
      (T := fun q θ => one (G.phase.jet q θ).kappa) (.of fun _ hψ => ⟨_,fun _ hθ =>
        PositivePhase.comp_kappa hψ hθ⟩) fun _ : Fin 1 => joint_const w)).congr fun z hz => ?_
    change _ = (G.phase.jet z.1 z.2).k (G.phase.N z.1 z.2) (G.phase.proj z.1 z.2 (0,w))
    rw [PhaseSlab.proj_slice]
    rfl
  have hz (w : Space) : ContinuousOn
      (fun z : Event × Sphere => Canonical.zeta G.phase z.1 z.2 w) ((Icc 0 S ×ˢ univ) ×ˢ univ) :=
    PhaseSlab.joint_continuousOn (joint_eval (P := G.phase) joint_zeta fun _ : Fin 1 =>
      joint_const w)
  cases C with
  | tau => exact PhaseSlab.joint_continuousOn (TransportCap.joint_tau G.phase)
  | chi => exact PhaseSlab.joint_continuousOn (joint_eval joint_chi fun i => joint_const (v i))
  | d => exact PhaseSlab.joint_continuousOn (TransportCap.joint_d G.phase)
  | zeta => exact hz (v (0 : Fin 1))
  | alpha =>
    refine ((hk (v (0 : Fin 1))).sub (hz (v (0 : Fin 1)))).congr fun z hz => ?_
    exact Canonical.alpha_pair G.phase z.2 hz.1.1 _
  | k => exact PhaseSlab.joint_continuousOn (G.joint_second (v (0 : Fin 2)) (v (1 : Fin 2)))
  | k₁ => exact hk (v (0 : Fin 1))

theorem size_bounded (hK : IsCompact K) (C : CapField) :
    ∃ M : ℝ≥0, ∀ q : Event, q.1 ∈ Icc 0 S → q.2 ∈ K → ∀ θ, G.size C q θ ≤ M :=
  G.length_bounded hK (G.tensor_continuous C)

theorem outsideSize_bounded (hK : IsCompact K) (O : OutsideField) :
    ∃ M : ℝ≥0, ∀ q : Event, q.1 ∈ Icc 0 S → q.2 ∈ K → G.outsideSize O q ≤ M := by
  let θ : Sphere := ⟨EuclideanSpace.single 0 1,by simp⟩
  cases O with
  | k =>
    obtain ⟨M,hM⟩ := G.size_bounded hK .k
    exact ⟨M,fun q hq hq' => hM q hq hq' θ⟩
  | acc =>
    have h₁ : G.phase.JointFunction fun q _ => Real.log (G.slab.n q) := fun χ hχ ψ hψ =>
      (PhaseTransport.joint_lapse (P := G.phase) χ hχ ψ hψ).log fun z hz => by
        obtain ⟨p,θ,hp,hx,hθ,rfl⟩ := G.phase.of_chart hz
        exact (G.slab.positive p.1 hp _).ne'
    obtain ⟨M,hM⟩ := G.length_bounded hK
      (T := fun q _ => one (G.slab.slice q (Canonical.logGrad G.slab q))) fun v => by
        refine (PhaseSlab.joint_continuousOn (joint_diff h₁ (joint_const
          (v (0 : Fin 1))))).congr fun z hz => ?_
        exact Canonical.logGrad_pair (D := G.slab) hz.1.1 (v (0 : Fin 1))
    refine ⟨M,fun q hq hq' => ?_⟩
    exact (Canonical.len_lower (D := G.slab) hq _).symm.trans_le (hM q hq hq' θ)

end ChartedSlab

/-! ### The compact scalars -/

namespace SymbolData

variable {G : ChartedSlab S Kg} (F : SymbolData G)

/-- The values of the scalars and of their derivatives on constant vectors are jointly
continuous. -/
theorem scalarTensor_continuous (s : ScalarSlot) (v : Fin s.rank → Space) :
    ContinuousOn (fun z : Event × Sphere => F.scalarTensor s z.1 z.2 v)
      ((Icc 0 S ×ˢ univ) ×ˢ univ) := by
  cases s with
  | f => exact PhaseSlab.joint_continuousOn F.f_joint
  | dP =>
    refine (PhaseSlab.joint_continuousOn (joint_eval (joint_gradP F.f_joint)
      fun _ : Fin 1 => joint_const (v (0 : Fin 1)))).congr fun z hz => ?_
    change _ = diff (E := Space) (Time.Domain.closedInterval G.pos) (fun q => F.f q z.2) z.1
      (G.phase.proj z.1 z.2 (0,v (0 : Fin 1)))
    rw [PhaseSlab.proj_slice]
    rfl
  | N => exact PhaseSlab.joint_continuousOn (joint_diff F.f_joint joint_N)

/-- The scalars and their derivatives vanish off the cylinder of the cutoff. -/
theorem scalarArray_ball (e : SliceFrame G.slab) (s : ScalarSlot) {q : Event} (hq : q.1 ∈ Icc 0 S)
    (hq' : q.2 ∉ closedBall (0 : Space) (2 * F.R)) (θ : Sphere) : F.scalarArray e s q θ = 0 := by
  have h₁ (p : Event) (hp : p.2 ∉ closedBall (0 : Space) (2 * F.R)) : F.f p θ = 0 := by
    rw [mem_closedBall_zero_iff,not_le] at hp
    exact F.f_zero hp.le θ
  have h₂ : diff (E := Space) (Time.Domain.closedInterval G.pos) (fun q => F.f q θ) q = 0 :=
    OrientedGram.derivative_off isClosed_closedBall (fun p _ hp => h₁ p hp) ⟨hq,mem_univ _⟩ hq'
  ext I
  change ((F.scalarTensor s q θ fun i => e.basis q (I i) : ℝ) : ℂ) = 0
  refine Complex.ofReal_eq_zero.mpr ?_
  cases s with
  | f => exact h₁ q hq'
  | dP =>
    change diff (E := Space) (Time.Domain.closedInterval G.pos) (fun q => F.f q θ) q _ = 0
    rw [h₂]
    rfl
  | N =>
    change diff (E := Space) (Time.Domain.closedInterval G.pos) (fun q => F.f q θ) q _ = 0
    rw [h₂]
    rfl

end SymbolData

/-! ### The symbols of the slots -/

namespace GeometryPair

variable {κ : GeometryConstants} {G : ChartedSlab S Kg} (P : GeometryPair κ G)

/-- The scalars and their derivatives are bounded and supported on the cylinder of the cutoff. -/
theorem scalarArray_bounded (s : ScalarSlot) : ∃ M : ℝ≥0, ∀ (e : SliceFrame G.slab) (q : Event),
    q.1 ∈ Icc 0 S → ∀ θ, ‖P.symbol.scalarArray e s q θ‖ₑ ≤
      P.ball.indicator (fun _ => (M : ℝ≥0∞)) q.2 := by
  obtain ⟨M,hM⟩ := G.length_bounded P.ball_compact (P.symbol.scalarTensor_continuous s)
  refine ⟨M,fun e q hq θ => ?_⟩
  by_cases hq' : q.2 ∈ P.ball
  · rw [indicator_of_mem hq',← ofReal_norm,P.symbol.scalarArray_norm hq,
      ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hM q hq hq' θ)
  · rw [P.symbol.scalarArray_ball e s hq hq' θ,enorm_zero]
    exact zero_le

/-- The symbol of a slot is bounded and supported on the cylinder of the cutoff. -/
theorem symbol_bounded (s : CapSlot) : ∃ M : ℝ≥0, ∀ (e : SliceFrame G.slab) (q : Event),
    q.1 ∈ Icc 0 S → ∀ θ, ‖s.symbol P.symbol e q θ‖ₑ ≤
      P.ball.indicator (fun _ => (M : ℝ≥0∞)) q.2 := by
  obtain ⟨M,hM⟩ := P.scalarArray_bounded s.scalar
  have h (L : List CapField) : ∃ M' : ℝ≥0, ∀ q : Event, q.1 ∈ Icc 0 S → q.2 ∈ P.ball → ∀ θ,
      (L.map (G.size · q θ)).prod ≤ M' := by
    induction L with
    | nil => exact ⟨1,fun q _ _ θ => by simp⟩
    | cons C L ih =>
      obtain ⟨M₁,h₁⟩ := ih
      obtain ⟨M₂,h₂⟩ := G.size_bounded P.ball_compact C
      refine ⟨M₂ * M₁,fun q hq hq' θ => ?_⟩
      rw [List.map_cons,List.prod_cons,NNReal.coe_mul]
      refine mul_le_mul (h₂ q hq hq' θ) (h₁ q hq hq' θ) (List.prod_nonneg fun x hx => ?_) M₂.2
      obtain ⟨C',-,rfl⟩ := List.mem_map.mp hx
      exact G.size_nonneg _ _ _
  obtain ⟨M',hM'⟩ := h s.fields
  refine ⟨8 * M' * M,fun e q hq θ => ?_⟩
  have h₁ : ‖s.symbol P.symbol e q θ‖ₑ = ‖G.lapseFactor s.power q θ‖ₑ *
      (ENNReal.ofReal (s.fields.map (G.size · q θ)).prod *
        ‖P.symbol.scalarArray e s.scalar q θ‖ₑ) := by
    refine (enorm_smul (G.lapseFactor s.power q θ)
      (G.attach e q θ (P.symbol.scalarArray e s.scalar q θ) s.fields)).trans (congrArg _ ?_)
    rw [← ofReal_norm,G.attach_norm e hq,ENNReal.ofReal_mul' (norm_nonneg _),ofReal_norm]
  rw [h₁]
  by_cases hq' : q.2 ∈ P.ball
  · have h₂ := hM e q hq θ
    rw [indicator_of_mem hq'] at h₂ ⊢
    have h₃ : ENNReal.ofReal (8:ℝ) = ((8 : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.ofReal,Real.toNNReal_ofNat]
    have h₄ : ENNReal.ofReal (s.fields.map (G.size · q θ)).prod ≤ (M' : ℝ≥0∞) :=
      (ENNReal.ofReal_le_ofReal (hM' q hq hq' θ)).trans_eq (ENNReal.ofReal_coe_nnreal)
    refine (mul_le_mul' ((G.lapseFactor_le hq θ s.power_mem).trans_eq h₃)
      (mul_le_mul' h₄ h₂)).trans_eq ?_
    push_cast
    ring
  · rw [P.symbol.scalarArray_ball e s.scalar hq hq' θ,enorm_zero,mul_zero,mul_zero]
    exact zero_le

theorem outside_bounded (L : List OutsideField) : ∃ M : ℝ≥0, ∀ (e : SliceFrame G.slab) (q : Event),
    q.1 ∈ Icc 0 S → q.2 ∈ P.ball → ‖G.outsideProduct e q L‖ₑ ≤ M := by
  have h : ∃ M : ℝ≥0, ∀ q : Event, q.1 ∈ Icc 0 S → q.2 ∈ P.ball →
      (L.map (G.outsideSize · q)).prod ≤ M := by
    induction L with
    | nil => exact ⟨1,fun q _ _ => by simp⟩
    | cons O L ih =>
      obtain ⟨M₁,h₁⟩ := ih
      obtain ⟨M₂,h₂⟩ := G.outsideSize_bounded P.ball_compact O
      refine ⟨M₂ * M₁,fun q hq hq' => ?_⟩
      rw [List.map_cons,List.prod_cons,NNReal.coe_mul]
      refine mul_le_mul (h₂ q hq hq') (h₁ q hq hq') (List.prod_nonneg fun x hx => ?_) M₂.2
      obtain ⟨O',-,rfl⟩ := List.mem_map.mp hx
      exact G.outsideSize_nonneg _ _
  obtain ⟨M,hM⟩ := h
  refine ⟨M,fun e q hq hq' => ?_⟩
  rw [← ofReal_norm,G.outsideProduct_norm e hq,← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (hM q hq hq')

/-- A product of two symbols and an outside array is bounded and supported on the cylinder. -/
theorem product_bounded {W₀ W₁ W₂ : Type*} [NormedAddCommGroup W₀] [NormedAddCommGroup W₁]
    [NormedAddCommGroup W₂] {Y : Event → Sphere → W₀} {Y' : Event → Sphere → W₁} {O : Event → W₂}
    {M₀ M₁ M₂ : ℝ≥0}
    (h₀ : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ, ‖Y q θ‖ₑ ≤
      P.ball.indicator (fun _ => (M₀ : ℝ≥0∞)) q.2)
    (h₁ : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ, ‖Y' q θ‖ₑ ≤
      P.ball.indicator (fun _ => (M₁ : ℝ≥0∞)) q.2)
    (h₂ : ∀ q : Event, q.1 ∈ Icc 0 S → q.2 ∈ P.ball → ‖O q‖ₑ ≤ M₂) {q : Event}
    (hq : q.1 ∈ Icc 0 S) (θ θ' : Sphere) : ‖Y q θ‖ₑ * ‖Y' q θ'‖ₑ * ‖O q‖ₑ ≤
      P.ball.indicator (fun _ => ((M₀ * M₁ * M₂ : ℝ≥0) : ℝ≥0∞)) q.2 := by
  have a₀ := h₀ q hq θ
  have a₁ := h₁ q hq θ'
  by_cases hq' : q.2 ∈ P.ball
  · rw [indicator_of_mem hq'] at a₀ a₁ ⊢
    rw [ENNReal.coe_mul,ENNReal.coe_mul]
    exact mul_le_mul' (mul_le_mul' a₀ a₁) (h₂ q hq hq')
  · rw [indicator_of_notMem hq'] at a₀ ⊢
    rw [le_zero_iff.mp a₀,zero_mul,zero_mul]

end GeometryPair

end Curvature.Aggregation.CapInputs
