import Curvature.Aggregation.CapTransfer.TestPairs
import Curvature.Aggregation.CompactEstimates.Halves
import Curvature.Aggregation.CompactSpatial.Adjoint

/-!
# The caps of the bulk slots

For the bulk part of Lemma `st:fd140-2:compact-estimates`. The supported lift costs `√Λ` for a
tensor of the slices whose lengths have a bounded own norm in `L^p` with `1 ≤ p ≤ 2`. The caps of
the scalar `f` cost `Λ^(1-2/p)` in `L^p` with `p ≥ 2`. The scalar `Y = Lf+d f` of a prepared pair is
the source `G₁` of the transport lemma `st:fd139-1:test-transport`. This lemma bounds `Y` in the own
norm of `L³`, `∇Y` in the own norm of `L^(3/2)`, the caps of `Y` in `L²` by `Λ^(5/12)`, and the
products of the caps of `Θf` and `αf` with the caps of `Y'`. By Hölder's inequality with the
exponents `6, 3` and `|Θ| ≤ |χ|+|k|` the own `L²` norms of `ΘY` and `αY` are at most `C η e`.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open CapInputs
open CompactNormal (CylinderScalar PairMeasure borel_add cylinder_diff label_diff one_index single
  single_cap single_continuous symbol_cylinder)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Canonical (len len_nonneg)
open Optical.NormalData (Event)
open PreparedPair (nullSlope)
open TransportCap (SliceFrame joint_borel)

/-! ### Caps with a known cost -/

namespace CompactEstimates

section General

variable {S Kg : ℝ} {G : ChartedSlab S Kg} {κ : GeometryConstants} (P : GeometryPair κ G)
    (e : SliceFrame G.slab)

/-- Hölder's inequality for two caps with the bounds `W(k)M` and `W(l)M'` in dual spaces. -/
theorem holder_product {μ : Measure Event} (hμ : PairMeasure P μ) {a b : ℕ}
    {Y : Event → Sphere → Slots a} {Y' : Event → Sphere → Slots b} (hY : JointBorel S Y)
    (hY' : JointBorel S Y') {s t : ℝ≥0∞} (hs : s⁻¹ + t⁻¹ = 1⁻¹) {M M' L : ℝ} (hM : 0 ≤ M)
    (h : ∀ k, eLpNorm (P.A 0 e 1 k Y) s μ ≤ ENNReal.ofReal (P.W 0 k * M))
    (h' : ∀ l, eLpNorm (P.A 1 e 1 l Y') t μ ≤ ENNReal.ofReal (P.W 1 l * M'))
    (hL : M * M' ≤ L) : CapProduct P μ e Y Y' L := fun k l => by
  have a₁ := CapTransfer.cap_length_measurable P e hμ.mem 0 1 k (hY.on_cap P.toScalarPair 0)
  have a₂ := CapTransfer.cap_length_measurable P e hμ.mem 1 1 l (hY'.on_cap P.toScalarPair 1)
  have h₀ : 0 ≤ P.D k * P.D l * P.E :=
    mul_nonneg (mul_nonneg (P.D_pos k).le (P.D_pos l).le) P.E_nonneg
  calc _ = eLpNorm (fun q => ‖P.A 0 e 1 k Y q‖ₑ * ‖P.A 1 e 1 l Y' q‖ₑ) 1 μ := by
        rw [eLpNorm_one_eq_lintegral_enorm]
        rfl
    _ ≤ _ := Background.holder_nonnegative hs a₁ a₂
    _ ≤ ENNReal.ofReal (P.W 0 k * M) * ENNReal.ofReal (P.W 1 l * M') := by
        rw [eLpNorm_enorm,eLpNorm_enorm]
        exact mul_le_mul' (h k) (h' l)
    _ = ENNReal.ofReal (P.D k * P.D l * P.E * (M * M')) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg (P.W_nonneg 0 k) hM)]
        congr 1
        rw [ScalarPair.W,ScalarPair.W,GeometryPair.E]
        ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hL h₀)

theorem single_borel {X : Event → Sphere → ℝ} (h : CylinderScalar P X) :
    JointBorel S fun q θ => single (X q θ) :=
  single_continuous.measurable.comp (joint_borel h.joint)

variable (m : Fin 2) (k : ℕ)

/-- The supported lift of a tensor of the slices whose lengths have the own norm at most `e M`. -/
theorem tensor_lift {r : ℕ} {T : Event → Sphere → Space [×r]→L[ℝ] ℝ} (hT : CylinderTensor P T)
    (hs : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ,
      G.phase.phase θ q ∉ Icc P.symbol.lo P.symbol.hi → T q θ = 0) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≤ 2) {M : ℝ} (h : G.own (P.B m) p (fun q θ => len G.slab q (T q θ)) ≤
      ENNReal.ofReal (P.symbol.e * M)) :
    eLpNorm (P.A m e 1 k (realArray e T)) p G.dV ≤
      ENNReal.ofReal (P.W m k * (64 * √(1 + |κ.ℓ|) * M * √P.spectral.Λ)) := by
  have h₀ : P.Supported m (realArray e T) := fun q hq θ _ hθ => by
    ext I
    rw [realArray_apply,hs q hq θ hθ]
    exact Complex.ofReal_zero
  obtain ⟨h₁,h₂,-⟩ := P.lift_face m e k one_index.2.1
    ((realArray_borel e hT).on_cap P.toScalarPair m) h₀ hp hp'
  have h₃ : G.own (P.B m) p (realArray e T) ≤ ENNReal.ofReal (P.symbol.e * M) := by
    refine (G.own_mono fun q hq θ _ => ?_).trans h
    rw [← ofReal_norm,realArray_norm e hq,Real.enorm_eq_ofReal (len_nonneg _)]
  refine h₂.trans (h₁.trans ((mul_le_mul' le_rfl h₃).trans_eq ?_))
  rw [← ENNReal.ofReal_mul (P.lift_nonneg m k)]
  congr 1
  rw [ScalarPair.W]
  ring

/-- The caps of `f` in `L^p` for `p ≥ 2`. -/
theorem scalar_lift {p : ℝ≥0∞} (hp : 2 ≤ p) :
    eLpNorm (P.A m e 1 k fun q θ => single (P.symbol.f q θ)) p G.dV ≤
      ENNReal.ofReal (P.W m k * (κ.slot Kg * P.spectral.Λ ^ (1 - 2 / p.toReal))) := by
  refine (single_cap P.toScalarPair m e k P.symbol.f p G.dV).trans_le ?_
  have h := (P.single_slots m one_index.2.2 e e one_index.2.1 k).1 p hp
  rw [P.symbol.weighted_zero] at h
  exact h.trans_eq (congrArg _ (by ring))

end General

end CompactEstimates

open CompactEstimates

/-! ### The source of a prepared pair -/

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {κ : ProductConstants}

namespace PairDatum

variable (d : PairDatum C κ)

/-- `Y = Lf+d f` is the source of the transport lemma with the shift one. -/
theorem source_eq : nullSlope d.phase d.f = FIO.Face.prefixSource d.X d.pair.r 1 := by
  funext q θ
  rw [nullSlope,FIO.Face.prefixSource,one_mul]
  rfl

/-- `Y` is jointly smooth and vanishes off the cylinder of the cutoff. -/
theorem source_cylinder : CylinderScalar d.record.toGeometryPair (nullSlope d.phase d.f) where
  joint := CompactSpatial.joint_nullSlope d.row_scalars.1
  off q hq hq' θ := by
    have h₁ : d.f q θ = 0 := d.record.toGeometryPair.scalar_off hq' θ
    have h₂ := cylinder_diff (symbol_cylinder d.record.toGeometryPair) hq hq' θ (d.phase.L q θ)
    rw [nullSlope,h₁,mul_zero,add_zero]
    exact h₂

/-- `f` and `Y` vanish off the interval of the labels. -/
theorem source_label (θ : Sphere) :
    (∀ q : Event, q.1 ∈ Icc 0 d.S → d.phase.phase θ q ∉ Icc d.lo d.hi → d.f q θ = 0) ∧
    ∀ q : Event, q.1 ∈ Icc 0 d.S → d.phase.phase θ q ∉ Icc d.lo d.hi →
      nullSlope d.phase d.f q θ = 0 := by
  have h₀ : ∀ q : Event, q.1 ∈ Icc 0 d.S → d.phase.phase θ q ∉ Icc d.lo d.hi → d.f q θ = 0 :=
    fun q hq hθ => d.record.symbol.off q hq θ hθ
  refine ⟨h₀,fun q hq hθ => ?_⟩
  have h₁ := label_diff (G := d.X.charted) h₀ hq hθ (d.phase.L q θ)
  rw [nullSlope,h₀ q hq hθ,mul_zero,add_zero]
  exact h₁

/-- The bounds of the transport lemma for `Y` and for its products with the caps of `Θf` and `αf`,
with the constant `Ct`. -/
structure SourceBounds (Ct : ℝ) : Prop where
  /-- `‖Y‖_{own,3}` and `‖∇Y‖_{own,3/2}`. -/
  own : ∀ m, d.X.charted.own (d.record.B m) 3 (nullSlope d.phase d.f) ≤
    ENNReal.ofReal (d.record.symbol.e * Ct)
  slope : ∀ m, d.X.charted.own (d.record.B m) (3 / 2) (fun q θ => d.X.charted.gradient
    (fun p => nullSlope d.phase d.f p θ) q) ≤ ENNReal.ofReal (d.record.symbol.e * Ct)
  /-- The caps of `Y` in `L²(dV)`. -/
  cap : ∀ (m : Fin 2) (e : SliceFrame d.X.charted.slab) (k : ℕ),
    eLpNorm (d.record.A m e 1 k fun q θ => single (nullSlope d.phase d.f q θ)) 2 d.X.charted.dV ≤
      ENNReal.ofReal (d.record.W m k * (Ct * d.record.spectral.Λ ^ (5 / 12 : ℝ)))
  /-- The products of the caps of `Θf` and `αf` with those of `Y'`. -/
  shear : ∀ e : SliceFrame d.X.charted.slab, CapProduct d.record.toGeometryPair d.X.charted.dV e
    (realArray e (shearTensor d.X.charted d.f)) (fun q θ => single (nullSlope d.phase d.f q θ))
      (Ct * (d.η * (√d.record.spectral.Λ *
        (1 + d.record.gap * d.record.spectral.Λ ^ (5 / 12 : ℝ)))))
  turn : ∀ e : SliceFrame d.X.charted.slab, CapProduct d.record.toGeometryPair d.X.charted.dV e
    (realArray e (turnTensor d.X.charted d.f)) (fun q θ => single (nullSlope d.phase d.f q θ))
      (Ct * (d.η * (√d.record.spectral.Λ *
        (1 + d.record.gap * d.record.spectral.Λ ^ (5 / 12 : ℝ)))))

/-- The source satisfies these bounds with one constant, which is fixed after the choices of the
prefix and the numerical bounds and before the datum. -/
theorem exists_source (C : PrefixChoices p) (κ : ProductConstants) : ∃ Ct : ℝ, 0 ≤ Ct ∧
    ∀ d : PairDatum C κ, d.SourceBounds Ct := by
  by_cases hχ : ∀ x, ‖fderiv ℝ C.χ₀ x‖ ≤ κ.Ksh
  swap
  · exact ⟨0,le_rfl,fun d => absurd d.field.cutoff hχ⟩
  obtain ⟨Ct,hCt,H⟩ := pair_products C κ hχ
  refine ⟨Ct,zero_le_one.trans hCt,fun d => ?_⟩
  obtain ⟨h₁,h₂⟩ := H d.field d.pair 1 (.inr rfl)
  have a₁ (m : Fin 2) (θ : Sphere) (hθ : θ ∈ d.record.B m) (v : ℝ) := h₁ m θ hθ v
  have e₁ : d.X.e d.pair.r = d.record.symbol.e := rfl
  have key (s : CapTransfer.TestRow) (T : Event → Sphere → Space [×s.slots]→L[ℝ] ℝ)
      (hs : s.first d.X d.pair.r 1 = FIO.Face.prefixSource d.X d.pair.r 1)
      (hT : ∀ q θ, T q θ = s.tensor d.X d.pair.r q θ) (e : SliceFrame d.X.charted.slab) :
      CapProduct d.record.toGeometryPair d.X.charted.dV e (realArray e T)
        (fun q θ => single (nullSlope d.phase d.f q θ)) (Ct * (s.factor d.η *
          (√d.record.spectral.Λ * (1 + d.record.gap * d.record.spectral.Λ ^ s.exponent)))) := by
    intro m n
    have h := (h₂ 1 e n m).2 s (T := realArray e T) fun q hq θ _ => by
      rw [realArray_norm e hq,hT]
      exact le_rfl
    rw [hs] at h
    rw [d.source_eq]
    refine (lintegral_congr fun q => mul_comm _ _).trans_le (h.trans_eq (congrArg _ ?_))
    change d.record.D n * d.record.D m * d.record.E * (Ct * (s.factor d.η *
      (√d.record.spectral.Λ * (1 + d.record.gap * d.record.spectral.Λ ^ s.exponent)))) = _
    ring
  refine ⟨fun m => ?_,fun m => ?_,fun m e k => ?_,?_,?_⟩
  · rw [d.source_eq,mul_comm,← e₁]
    exact d.X.charted.own_le_of fun θ hθ v => le_self_add.trans (a₁ m θ hθ v)
  · rw [d.source_eq,mul_comm,← e₁]
    exact d.X.charted.own_le_of fun θ hθ v => le_add_self.trans (a₁ m θ hθ v)
  · rw [d.source_eq]
    refine ((h₂ m e k k).1).trans_eq (congrArg _ ?_)
    change Ct * (d.record.W m k * d.record.spectral.Λ ^ (5 / 12 : ℝ)) = _
    ring
  · exact key .shear (shearTensor d.X.charted d.f) rfl fun _ _ => rfl
  · exact key .turn (turnTensor d.X.charted d.f) rfl fun _ _ => rfl

/-- `‖ΘY‖_{own,2}` and `‖αY‖_{own,2}` are at most `2K₁C η e`. -/
theorem coefficient_own {Ct : ℝ} (h : d.SourceBounds Ct) (m : Fin 2) :
    d.X.charted.own (d.record.B m) 2 (fun q θ => len d.X.charted.slab q
        (shearTensor d.X.charted (nullSlope d.phase d.f) q θ)) ≤
      ENNReal.ofReal (d.record.symbol.e * (2 * κ.K₁ * Ct * d.η)) ∧
    d.X.charted.own (d.record.B m) 2 (fun q θ => len d.X.charted.slab q
        (turnTensor d.X.charted (nullSlope d.phase d.f) q θ)) ≤
      ENNReal.ofReal (d.record.symbol.e * (2 * κ.K₁ * Ct * d.η)) := by
  let G := d.X.charted
  let P := d.record.toGeometryPair
  have hη : 0 ≤ κ.K₁ * d.η :=
    mul_nonneg (zero_le_one.trans κ.one_le_K₁) d.spec.1.2.2.1.le
  have hY : JointBorel d.S (nullSlope d.phase d.f) := joint_borel d.source_cylinder.joint
  have b (Z : CapField) (hZ : Z ∈ ({.tau,.chi,.d,.zeta,.alpha,.k} : Set CapField)) :
      G.own (P.B m) 6 (G.size Z) ≤ ENNReal.ofReal (κ.K₁ * d.η) :=
    (P.geometry m).own Z hZ 6 (by simp)
  have he : (6:ℝ≥0∞)⁻¹ + 3⁻¹ = 2⁻¹ := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),ENNReal.toReal_add (by simp)
      (by simp),ENNReal.toReal_inv,ENNReal.toReal_inv,ENNReal.toReal_inv]
    norm_num
  have key {F l : Event → Sphere → ℝ} (hl : JointBorel d.S l)
      (h₁ : G.own (P.B m) 6 l ≤ ENNReal.ofReal (2 * (κ.K₁ * d.η)))
      (h₂ : ∀ q : Event, q.1 ∈ Icc 0 d.S → ∀ θ ∈ P.B m,
        ‖F q θ‖ₑ ≤ ‖l q θ‖ₑ * ‖nullSlope d.phase d.f q θ‖ₑ) :
      G.own (P.B m) 2 F ≤ ENNReal.ofReal (d.record.symbol.e * (2 * κ.K₁ * Ct * d.η)) := by
    refine (G.own_holder he hl hY h₂).trans ((mul_le_mul' h₁ (h.own m)).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (mul_nonneg zero_le_two hη)]
    congr 1
    ring
  constructor
  · refine key (l := fun q θ => G.size .chi q θ + G.size .k q θ)
      (borel_add (P.size_borel .chi) (P.size_borel .k)) ?_ fun q hq θ _ => ?_
    · refine (G.own_split (P.size_borel .chi) (P.size_borel .k) (by norm_num)
        fun q _ θ _ => enorm_add_le _ _).trans ?_
      refine (add_le_add (b .chi (by simp)) (b .k (by simp))).trans_eq ?_
      rw [← ENNReal.ofReal_add hη hη,two_mul]
    · have h₃ : len G.slab q (two (Canonical.Theta G.phase q θ)) ≤
          G.size .chi q θ + G.size .k q θ := by
        have h₄ : FIO.Face.thetaLength G.phase θ q ≤ Buffer.ordinaryLength G.phase θ .chi q +
          Buffer.ordinaryLength G.phase θ .k q := FIO.Face.thetaLength_le G.phase θ hq
        rw [G.ordinary_chi hq θ,G.ordinary_k hq θ] at h₄
        exact (d.X.theta_length hq θ).1.trans_le h₄
      rw [shear_length (G := G) hq,enorm_mul,mul_comm,Real.enorm_abs]
      refine mul_le_mul' ?_ le_rfl
      rw [Real.enorm_eq_ofReal (len_nonneg _),Real.enorm_eq_ofReal ((len_nonneg _).trans h₃)]
      exact ENNReal.ofReal_le_ofReal h₃
  · refine key (l := G.size .alpha) (P.size_borel .alpha) ((b .alpha (by simp)).trans
      (ENNReal.ofReal_le_ofReal (by linarith))) fun q hq θ _ => ?_
    rw [turn_length (G := G) hq,enorm_mul,mul_comm,Real.enorm_abs]

end PairDatum
end Curvature.Aggregation
