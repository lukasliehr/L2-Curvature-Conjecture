import Curvature.Aggregation.CoefficientBounds.EntrySlots
import Curvature.Aggregation.CoefficientBounds.SlopeArrays

/-!
# One array at each of the two angles

For Lemma `st:fd144-1:tensor-rows`. An array is placed at the angle of a cap, if it is jointly
Borel, real, bounded with support in the cylinder of the cutoff, and if the `L²` norms of its caps
of all ranks are at most a constant times the weights `W_σ(k)`. For the scalar `f` this constant is
one, for `f` times a differentiated coefficient of the own `L²` norm `aη` it is `C a η √Λ` by the
supported lift. For two placed arrays the pairing of a term is bounded by Cauchy's inequality on the
slab and Lemma `st:fd144-1:separate`.
-/

open Filter Set MeasureTheory
open scoped ENNReal NNReal
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere)
open CapTransfer (monomial)
open GeometricRows
open Optical Optical.AngularGeometry
open Optical.NormalData (Event)
open TransportCap (SliceFrame)

variable {S Kg : ℝ} {G : ChartedSlab S Kg} {κ : GeometryConstants}

/-- An array at the angle of the cap `m`, whose caps have the norms `c W_m(k)` in `L²(dμ₄)`. -/
structure PlacedArray (P : GeometryPair κ G) (e : SliceFrame G.slab) (m : Fin 2) {r : ℕ}
    (Y : Event → Sphere → Slots r) (c : ℝ) : Prop where
  borel : JointBorel S Y
  real : ∀ q θ I, (Y q θ I).im = 0
  bounded : ∃ M : ℝ≥0, ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ,
    ‖Y q θ‖ₑ ≤ P.ball.indicator (fun _ => (M : ℝ≥0∞)) q.2
  cap : ∀ k : ℕ, eLpNorm (P.A m e 1 k Y) 2 G.dV ≤ ENNReal.ofReal (P.W m k * c)

/-- The constant of the supported lift for a coefficient of the own `L²` norm `aη`. -/
def GeometryConstants.lift (κ : GeometryConstants) (a : ℝ) : ℝ :=
  512 * √(1 + |κ.ℓ|) * κ.single.C * a

theorem GeometryConstants.lift_nonneg (κ : GeometryConstants) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ κ.lift a := by
  have := zero_le_one.trans κ.single.one_le_C
  unfold GeometryConstants.lift
  positivity

namespace GeometryPair

variable (P : GeometryPair κ G) (e : SliceFrame G.slab)

/-- The slot which contains only the scalar. -/
def plainSlot (k : ℕ) : CapSlot where
  power := 0
  power_mem := ⟨by norm_num,by norm_num⟩
  index := 1
  index_mem := ⟨by norm_num,by norm_num⟩
  rank := k
  scalar := .f
  fields := []
  fields_mem := by simp

/-- The scalar at the angle of a cap. -/
def scalarPlaced (q : Event) (θ : Sphere) : Slots 0 := (plainSlot 0).symbol P.symbol e q θ

theorem scalarPlaced_apply (q : Event) (θ : Sphere) (I : Fin 0 → Fin 3) :
    P.scalarPlaced e q θ I = (P.symbol.f q θ : ℂ) := by
  change ((G.phase.b q θ ^ (0:ℤ) : ℝ) : ℂ) * (P.symbol.f q θ : ℂ) = _
  rw [zpow_zero,Complex.ofReal_one,one_mul]

theorem scalar_placed (m : Fin 2) : PlacedArray P e m (P.scalarPlaced e) 1 where
  borel := (plainSlot 0).symbol_borel P.symbol e
  real := slot_real P.symbol e (plainSlot 0)
  bounded := by
    obtain ⟨M,hM⟩ := P.symbol_bounded (plainSlot 0)
    exact ⟨M,hM e⟩
  cap k := by
    rw [mul_one]
    exact P.slotCap_scalar e m (plainSlot k) rfl rfl

/-- The scalar times a differentiated coefficient at the angle of a cap. -/
def slopePlaced (Z : SlopeArray) (q : Event) (θ : Sphere) : Slots Z.rank :=
  P.symbol.weighted 0 q θ • G.slopeArray e Z q θ

theorem slopePlaced_apply (Z : SlopeArray) (q : Event) (θ : Sphere) (I : Fin Z.rank → Fin 3) :
    P.slopePlaced e Z q θ I =
      ((P.symbol.f q θ * G.slopeTensor Z q θ fun i => e.basis q (I i) : ℝ) : ℂ) := by
  rw [slopePlaced,P.symbol.weighted_zero]
  exact (Complex.ofReal_mul _ _).symm

theorem slope_placed (m : Fin 2) (Z : SlopeArray) {a : ℝ}
    (h : G.own (P.B m) 2 (G.slopeSize Z) ≤ ENNReal.ofReal (a * P.symbol.η)) :
    PlacedArray P e m (P.slopePlaced e Z) (κ.lift a * (P.symbol.η * √P.spectral.Λ)) := by
  have hb : JointBorel S (P.slopePlaced e Z) := by
    have hf : JointBorel S P.symbol.f := TransportCap.joint_borel P.symbol.f_joint
    refine JointBorel.congr (hf.comp₂ (G.slopeArray_borel e Z)
      (Φ := fun (x : ℝ) (y : Slots Z.rank) => (x : ℂ) • y)
        ((Complex.measurable_ofReal.comp measurable_fst).smul measurable_snd))
          fun q _ θ => ?_
    rw [slopePlaced,P.symbol.weighted_zero]
    rfl
  refine ⟨hb,fun q θ I => ?_,?_,fun k => ?_⟩
  · rw [slopePlaced_apply]
    exact Complex.ofReal_im _
  · obtain ⟨M₁,h₁⟩ := P.scalarArray_bounded .f
    obtain ⟨M₂,h₂⟩ := G.length_bounded P.ball_compact (G.slopeTensor_continuous Z)
    refine ⟨M₁ * M₂,fun q hq θ => ?_⟩
    have a₁ := h₁ e q hq θ
    have a₂ : ‖P.slopePlaced e Z q θ‖ₑ =
        ‖P.symbol.scalarArray e .f q θ‖ₑ * ‖G.slopeArray e Z q θ‖ₑ := by
      rw [slopePlaced,P.symbol.weighted_zero,enorm_smul,← ofReal_norm,← ofReal_norm,
        ← ofReal_norm (P.symbol.scalarArray e .f q θ),P.symbol.scalarArray_norm hq,
        P.symbol.scalarSize_f hq]
      exact congrArg (ENNReal.ofReal · * _) (Complex.norm_real _)
    rw [a₂]
    by_cases hq' : q.2 ∈ P.ball
    · rw [indicator_of_mem hq'] at a₁ ⊢
      rw [ENNReal.coe_mul]
      refine mul_le_mul' a₁ ?_
      rw [← ofReal_norm,G.slopeArray_norm hq,← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (h₂ q hq hq' θ)
    · rw [indicator_of_notMem hq'] at a₁ ⊢
      rw [le_zero_iff.mp a₁,zero_mul]
  · have hs : P.Supported m (P.slopePlaced e Z) := fun q hq θ _ hθ => by
      have a₁ : P.symbol.f q θ = 0 := P.symbol.off q hq θ hθ
      rw [slopePlaced,P.symbol.weighted_zero]
      change (P.symbol.f q θ : ℂ) • _ = _
      rw [a₁,Complex.ofReal_zero,zero_smul]
    have h₁ := P.lift_face m e k (i := 1) ⟨by norm_num,by norm_num⟩
      (hb.on_cap P.toScalarPair m) hs (p := 2) (by norm_num) le_rfl
    have h₂ := P.own_weighted m (r := 0) ⟨by norm_num,by norm_num⟩ (G.slopeArray e Z) 2
    have h₃ : G.own (P.B m) 2 (G.slopeArray e Z) ≤ G.own (P.B m) 2 (G.slopeSize Z) :=
      G.own_mono fun q hq θ _ => by
        have a₁ : 0 ≤ G.slopeSize Z q θ := Canonical.len_nonneg _
        rw [Real.enorm_eq_ofReal a₁,← ofReal_norm,G.slopeArray_norm hq]
    have hC : 0 ≤ 8 * κ.single.C * P.symbol.e := by
      have := zero_le_one.trans κ.single.one_le_C
      have := P.symbol.e_pos.le
      positivity
    refine (h₁.2.1.trans (h₁.1.trans (mul_le_mul' le_rfl (h₂.trans
      (mul_le_mul' le_rfl (h₃.trans h)))))).trans_eq ?_
    rw [← ENNReal.ofReal_mul hC,← ENNReal.ofReal_mul (P.lift_nonneg m k)]
    congr 1
    rw [ScalarPair.W,GeometryConstants.lift]
    ring

/-- The pairing of a normal monomial with one component of each of two placed arrays. -/
theorem placed_pairing {ℓ : Type*} (t : Term ℓ) {r₀ r₁ : ℕ} {Y : Event → Sphere → Slots r₀}
    {Y' : Event → Sphere → Slots r₁} {c₀ c₁ : ℝ} (h₀ : PlacedArray P e 0 Y c₀)
    (h₁ : PlacedArray P e 1 Y' c₁) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) {i : Fin r₀ → Fin 3}
    {j : Fin r₁ → Fin 3} {B : Event → Sphere → Sphere → ℝ}
    (hB : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ ∈ P.B 0, ∀ θ' ∈ P.B 1, (B q θ θ' : ℂ) =
      t.coeff * (monomial e t.monomial q θ θ' (fun n => (t.vectors.get n).2) : ℂ) *
        (Y q θ i * Y' q θ' j)) :
    Integrable (fun p : Event × (Space × Space) =>
      pairWeight (P.η 0) (P.η 1) P.spectral.v p.2 * rowSymbol B p.1 p.2) (G.dV.prod volume) ∧
    ‖P.pairing G.dV (rowSymbol B)‖ ≤ termConstant κ t *
      (P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-t.degree) * (P.E * (c₀ * c₁))) := by
  obtain ⟨M₀,b₀⟩ := h₀.bounded
  obtain ⟨M₁,b₁⟩ := h₁.bounded
  have hn (q : Event) (hq : q.1 ∈ Icc 0 S) : ‖G.outsideProduct e q []‖ₑ = 1 := by
    rw [← ofReal_norm,G.outsideProduct_norm e hq,List.map_nil,List.prod_nil,ENNReal.ofReal_one]
  refine P.term_pairing e t (O := fun q => G.outsideProduct e q []) (i := i) (j := j)
    (k := fun n => n.elim0) (M := M₀ * M₁ * 1) (fun q hq θ hθ θ' hθ' => ?_) h₀.borel h₁.borel
    (G.outsideProduct_borel e []) h₁.real (fun q hq θ _ θ' _ => P.product_bounded b₀ b₁
      (fun q hq _ => (hn q hq).le) hq θ θ') (mul_nonneg hc₀ hc₁) fun k l => ?_
  · refine (hB q hq θ hθ θ' hθ').trans ?_
    change _ = _ * (_ * 1)
    rw [mul_one]
  · have a₁ := CapTransfer.cap_length_measurable P e (μ := G.dV) G.dV_mem 0 1 k
      (h₀.borel.on_cap P.toScalarPair 0)
    have a₂ := CapTransfer.cap_length_measurable P e (μ := G.dV) G.dV_mem 1 1 l
      (h₁.borel.on_cap P.toScalarPair 1)
    calc _ = ∫⁻ q, ‖P.A 0 e 1 k Y q‖ₑ * ‖P.A 1 e 1 l Y' q‖ₑ ∂G.dV := by
          refine lintegral_congr_ae (G.dV_mem.mono fun q hq => ?_)
          exact (congrArg (_ * ·) (hn q hq)).trans (mul_one _)
      _ ≤ eLpNorm (P.A 0 e 1 k Y) 2 G.dV * eLpNorm (P.A 1 e 1 l Y') 2 G.dV :=
          (G.cauchy a₁ a₂).trans_eq (congrArg₂ (· * ·) (eLpNorm_enorm _) (eLpNorm_enorm _))
      _ ≤ ENNReal.ofReal (P.W 0 k * c₀) * ENNReal.ofReal (P.W 1 l * c₁) :=
          mul_le_mul' (h₀.cap k) (h₁.cap l)
      _ = _ := by
          rw [← ENNReal.ofReal_mul (mul_nonneg (P.W_nonneg 0 k) hc₀)]
          congr 1
          rw [ScalarPair.W,ScalarPair.W,GeometryPair.E]
          ring

end GeometryPair

end Curvature.Aggregation.CapInputs
