import Curvature.Aggregation.PrefixData.Angular.FirstOrder
import Curvature.Aggregation.PrefixDomain.Supply

/-!
# The estimates of the phase on a signed prefix

For Lemma `st:fd147-3:domain`. A signed prefix formed from a datum of `D₀` has the slab, the faces
and the coefficients of the phase `u_-` of the datum. The own norms of `τ,χ,d,ζ,∇_NN,k,k₁` are those
of the nine coefficients, and the lapse row is the sum of the five lapse and coefficient norms. The
four norms on the rays give those of `χ,d,ζ`, and `k₁ = κ̄ + d_P log n` with
`|d_P log n| ≤ |∇log n| ≤ Hη` gives the one of `k₁`, since `S ≤ 1`. Hence the bounds of the
prefix with the number `H`, the cut source estimates, the gradients of the symbols and the area
of the support of `χ₀` form the record `Supplied` with the sum of the constants.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

universe u

namespace Curvature.Aggregation

open Angular (Space Sphere)
open CapInputs (CapField ChartedSlab)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (ordinaryLength)
open Optical.NormalData (Event Sign minus)
open Strategy.Provisional
open TransportCap (Plane)

/-- `|k₁| ≤ |κ̄| + |∇log n|`. -/
theorem CapInputs.ChartedSlab.size_turn {S Kg : ℝ} (G : ChartedSlab S Kg) {q : Event}
    (hq : q.1 ∈ Icc 0 S) (θ : Sphere) :
    G.size .k₁ q θ ≤ ordinaryLength G.phase θ .kappaBar q + G.lapseSlope q := by
  have h₁ : one (G.phase.jet q θ).kappa = one (G.phase.jet q θ).U +
      one (G.phase.gradP θ G.phase.logn q) := by
    ext m
    change (G.phase.jet q θ).kappa (m 0) = (G.phase.jet q θ).U (m 0) +
      (G.phase.gradP θ G.phase.logn q) (m 0)
    rw [Jet.U,_root_.sub_apply]
    exact (sub_add_cancel _ _).symm
  have h₂ : G.phase.size q θ (one (G.phase.gradP θ G.phase.logn q)) ≤ G.lapseSlope q := by
    refine (le_of_eq (G.size_gradP hq θ G.phase.logn)).trans ((le_abs_self _).trans ?_)
    refine (G.slope_le hq θ G.phase.smooth_logn).1.trans (le_of_eq ?_)
    exact abs_of_nonneg (Real.sqrt_nonneg _)
  rw [← G.ordinary_k₁ hq θ]
  change G.phase.size q θ (one (G.phase.jet q θ).kappa) ≤ _
  rw [h₁]
  exact (G.phase.size_add _ _).trans (add_le_add le_rfl h₂)

namespace PrefixData.Base.IsSigned

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

section Fields

variable {C : BaseChoices p} {μ : Multipliers C.low} {ε : ℝ} {X : Base.{u} C μ ε}
    {Λ : ℝ} {h : UniformDatum X.T Λ} {L : LabelCharts h} {K : ℝ} {hK : 1 ≤ K} {κ : CapConstants}
    {s : ∀ j, CapSystem κ j} {σ : Sign}
    {Z : SignedPrefix (C.signedChoices hK κ) X.S X.record.q.η} (hZ : X.IsSigned L hK s σ Z)
include hZ

/-- The index of a field in the list of the nine coefficients. -/
def coefficientIndex : CapField → Fin 9
  | .tau => 2
  | .chi => 3
  | .d => 4
  | .zeta => 7
  | .alpha => 1
  | .k => 8
  | .k₁ => 6

/-- The seven fields of the caps have the lengths of the coefficients of `u_-`. -/
theorem capField_size (F : CapField) {q : Event} (hq : q.1 ∈ Icc 0 X.S) (θ : Sphere) :
    Z.charted.size F q θ = coefficientLength X.phase θ (coefficientIndex F) q := by
  cases F with
  | tau => exact (Z.charted.size_tau hq θ).trans (congrArg abs (hZ.symbols hq θ).2.1)
  | chi => exact (Z.charted.ordinary_chi hq θ).symm.trans (hZ.length_eq hq θ .chi)
  | d => exact (Z.charted.ordinary_d hq θ).symm.trans (hZ.length_eq hq θ .d)
  | zeta => exact (Z.charted.ordinary_zeta hq θ).symm.trans (hZ.length_eq hq θ .zeta)
  | alpha => exact (Z.charted.size_alpha hq θ).trans (hZ.turn_eq hq θ)
  | k => exact (Z.charted.ordinary_k hq θ).symm.trans (hZ.length_eq hq θ .k)
  | k₁ => exact (Z.charted.ordinary_k₁ hq θ).symm.trans (hZ.length_eq hq θ .kappa)

/-- The own norms of the seven fields. -/
theorem capField_own {H : ℝ} (hH : ∀ (i : Fin 9) (q : ℝ≥0∞), 2 ≤ q → q ≤ 6 →
      ownNorm X.T univ q (fun p θ => coefficientLength X.phase θ i p) ≤
        ENNReal.ofReal (H * X.record.q.η)) (F : CapField) (d : ℝ≥0∞)
    (hd : d ∈ ({2,4,6} : Set ℝ≥0∞)) :
    Z.charted.own univ d (Z.charted.size F) ≤ ENNReal.ofReal (H * X.record.q.η) := by
  have h₂ : 2 ≤ d ∧ d ≤ 6 := by
    rcases hd with rfl | rfl | rfl <;> constructor <;> norm_num
  refine iSup₂_le fun θ _ => iSup_le fun v => ?_
  refine (hZ.norm_eq (fun q hq => hZ.capField_size F hq θ) d v θ).le.trans ?_
  exact ownNorm_le_iff.mp (hH _ d h₂.1 h₂.2) θ (mem_univ θ) v

/-- The full gradient of a symbol is the one on the product. -/
theorem gradient_eq (r : ℕ) (θ : Sphere) {q : Event} (hq : q.1 ∈ Icc 0 X.S) :
    Z.charted.gradient (fun q => Z.f r q θ) q =
      gradientLength X.T.slab (fun q => X.f r q θ) q := by
  have h₁ : Z.datum.slab.grad q (fun q => Z.f r q θ) = X.T.slab.grad q fun q => X.f r q θ :=
    hZ.same.slab.grad hq fun q hq => (hZ.symbols hq θ).2.2 r
  exact (congrArg (Z.datum.slab.length q) h₁).trans (hZ.same.slab.length hq _)

/-- The length of `∇log n` is the one of the product. -/
theorem lapse_eq {q : Event} (hq : q.1 ∈ Icc 0 X.S) : Z.charted.lapseSlope q =
    gradientLength X.T.slab (fun p => Real.log (X.T.slab.n p)) q := by
  have h₁ : Z.datum.slab.grad q (fun p => Real.log (Z.datum.slab.n p)) =
      X.T.slab.grad q fun p => Real.log (X.T.slab.n p) :=
    hZ.same.slab.grad hq fun q hq => congrArg Real.log (hZ.same.slab.lapse q hq)
  exact (congrArg (Z.datum.slab.length q) h₁).trans (hZ.same.slab.length hq _)

/-- One of the four norms on a ray. -/
theorem ray_single {H : ℝ} (hH : ∀ {θ : Sphere} {v : ℝ} {γ : ℝ → Space}, IsRay X.T minus θ v γ →
      raySum X.T minus θ X.S γ ≤ ENNReal.ofReal (H * X.record.q.η)) (i : Fin 4) (θ : Sphere)
    (z : ℝ × Plane) : eLpNorm (fun t => rayLengths X.T minus θ i (t,(Z.charts.chart θ).x t z)) 2
      (volume.restrict (Icc 0 X.S)) ≤ ENNReal.ofReal (H * X.record.q.η) :=
  (Finset.single_le_sum (f := fun i => eLpNorm (fun t => rayLengths X.T minus θ i
    (t,(Z.charts.chart θ).x t z)) 2 (volume.restrict (Icc 0 X.S))) (fun _ _ => bot_le)
      (Finset.mem_univ i)).trans (hH (hZ.ray θ z))

/-- The norm of `k₁` on a ray, by `k₁ = κ̄ + d_P log n` and `S ≤ 1`. -/
theorem ray_turn {H : ℝ} (h₀ : 0 ≤ H) (hH : ∀ {θ : Sphere} {v : ℝ} {γ : ℝ → Space},
      IsRay X.T minus θ v γ → raySum X.T minus θ X.S γ ≤ ENNReal.ofReal (H * X.record.q.η))
    (hl : (⨆ q ∈ Icc 0 X.S ×ˢ (univ : Set Space),
      ‖gradientLength X.T.slab (fun p => Real.log (X.T.slab.n p)) q‖ₑ) ≤
        ENNReal.ofReal (H * X.record.q.η)) (θ : Sphere) (z : ℝ × Plane) :
    eLpNorm (fun t => Z.charted.size .k₁ (t,(Z.charts.chart θ).x t z) θ) 2
      (volume.restrict (Icc 0 X.S)) ≤ ENNReal.ofReal (2 * H * X.record.q.η) := by
  have hη : 0 ≤ X.record.q.η := Z.size.1.le
  have hN : 0 ≤ H * X.record.q.η := mul_nonneg h₀ hη
  set γ : ℝ → Space := fun t => (Z.charts.chart θ).x t z with eγ
  set N := H * X.record.q.η with eN
  have hγ : ContinuousOn γ (Icc 0 X.S) := fun t ht =>
    ((hZ.ray θ z).velocity t ht).continuousWithinAt
  set f : ℝ → ℝ := fun t => sixLength X.T minus θ 2 (t,γ t) with ef
  have hf : ContinuousOn f (Icc 0 X.S) := (sixLength_continuousOn X.T minus θ 2).comp
    (continuousOn_id.prodMk hγ) fun t ht => ⟨ht,mem_univ _⟩
  have h₁ {t : ℝ} (ht : t ∈ Icc 0 X.S) : Z.charted.size .k₁ (t,γ t) θ = f t :=
    hZ.capField_size .k₁ (q := (t,γ t)) ht θ
  have h₂ {t : ℝ} (ht : t ∈ Icc 0 X.S) : f t ≤ rayLengths X.T minus θ 2 (t,γ t) + N := by
    rw [← h₁ ht]
    refine (Z.charted.size_turn (q := (t,γ t)) ht θ).trans (add_le_add ?_ ?_)
    · exact (hZ.length_eq (q := (t,γ t)) ht θ .kappaBar).le
    · rw [hZ.lapse_eq (q := (t,γ t)) ht]
      have h₃ := (le_iSup₂ (f := fun q (_ : q ∈ Icc 0 X.S ×ˢ (univ : Set Space)) =>
        ‖gradientLength X.T.slab (fun p => Real.log (X.T.slab.n p)) q‖ₑ) (t,γ t)
          ⟨ht,mem_univ _⟩).trans hl
      rw [← ofReal_norm] at h₃
      exact (Real.le_norm_self _).trans ((ENNReal.ofReal_le_ofReal_iff hN).mp h₃)
  have h₃ : eLpNorm (fun t => max (f t - N) 0) 2 (volume.restrict (Icc 0 X.S)) ≤
      ENNReal.ofReal N := by
    refine le_trans (eLpNorm_mono_ae ?_) (hZ.ray_single hH 2 θ z)
    refine (ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_
    have h₄ : 0 ≤ rayLengths X.T minus θ 2 (t,γ t) := (X.T.phase minus).size_nonneg _
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    refine (max_le ?_ h₄).trans (Real.le_norm_self _)
    linarith [h₂ ht]
  have h₄ : eLpNorm (fun _ : ℝ => N) 2 (volume.restrict (Icc 0 X.S)) ≤ ENNReal.ofReal N := by
    refine (eLpNorm_le_of_ae_bound (C := N) (.of_forall fun t => ?_)).trans ?_
    · exact (Real.norm_of_nonneg hN).le
    refine mul_le_of_le_one_left zero_le (ENNReal.rpow_le_one ?_ (by positivity))
    rw [Measure.restrict_apply_univ,Real.volume_Icc,sub_zero]
    exact ENNReal.ofReal_le_one.mpr X.T.le_one
  have h₅ : eLpNorm (fun t => Z.charted.size .k₁ (t,γ t) θ) 2 (volume.restrict (Icc 0 X.S)) ≤
      eLpNorm ((fun t => max (f t - N) 0) + fun _ => N) 2 (volume.restrict (Icc 0 X.S)) := by
    refine eLpNorm_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_)
    rw [h₁ ht]
    have h₆ : 0 ≤ f t := sixLength_nonneg _ _ _ _ _
    have h₇ : f t - N ≤ max (f t - N) 0 := le_max_left _ _
    rw [Real.norm_of_nonneg h₆]
    refine le_trans ?_ (Real.le_norm_self _)
    change f t ≤ max (f t - N) 0 + N
    linarith
  refine h₅.trans ((eLpNorm_add_le ?_ aestronglyMeasurable_const one_le_two).trans ?_)
  · exact ((hf.sub continuousOn_const).sup continuousOn_const).aestronglyMeasurable
      measurableSet_Icc
  · refine (add_le_add h₃ h₄).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add hN hN]
    exact congrArg ENNReal.ofReal (by rw [eN]; ring)

end Fields

section Rows

variable {C : IndividualChoices p} {μ : Multipliers C.low} {ε : ℝ}
    {X : Base.{u} C.toBaseChoices μ ε} {D : Domain C.toDomainChoices X} {κ : IndividualCaps C}
    {K : ℝ} {hK : 1 ≤ K} {σ : Sign}
    {Z : SignedPrefix (C.signedChoices hK κ.caps) X.S X.record.q.η}
    (hZ : X.IsSigned D.labels.toLabelCharts hK κ.system σ Z)
include hZ

/-- The estimates of the caps with one constant. It is at least the sum of twice the number `H` of
the prefix, the number `K₀` of the individual estimates, the constant `b` of the cut source and the
area bound `a₀`. -/
theorem supplied {H K₀ b a₀ a : ℝ} (hH : 1 ≤ H) (hK₀ : 0 ≤ K₀) (hb : 0 ≤ b) (h₀ : 0 ≤ a₀)
    (ha : 2 * H + K₀ + b + a₀ ≤ a) (R : PrefixRows H X D) (hF : Z.FaceInput K₀ (3/2))
    (hE : Z.CutEstimates b) (hS : Z.slopeSum ≤ ENNReal.ofReal (K₀ * X.record.q.η))
    (hw : ∀ (r : ℕ) (θ : Sphere) (v : ℝ), ∀ t ∈ Icc 0 X.S,
      eLpNorm (fun x => gradientLength X.T.slab (fun q => X.f r q θ) (t,x)) 2
        (PhaseSlab.sectionArea X.phase t v θ) ≤ ENNReal.ofReal (K₀ * X.e r))
    (hA : ∀ t ∈ Icc 0 X.S, ∀ (θ : Sphere) (v : ℝ),
      Z.area t v θ (tsupport C.χ₀) ≤ ENNReal.ofReal a₀) : Z.Supplied a := by
  have hη : 0 ≤ X.record.q.η := Z.size.1.le
  have hm {x : ℝ} (hx : x ≤ a) : ENNReal.ofReal (x * X.record.q.η) ≤
      ENNReal.ofReal (a * X.record.q.η) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hx hη)
  have hr (F : Fin 4) (θ : Sphere) (z : ℝ × Plane) := (hZ.ray_single R.rays F θ z).trans
    (hm (show H ≤ a by linarith))
  have hc {F : CapField} (i : Fin 4) (θ : Sphere) (z : ℝ × Plane)
      (hi : ∀ q : Event, coefficientLength X.phase θ (coefficientIndex F) q =
        rayLengths X.T minus θ i q) :
      eLpNorm (fun t => Z.charted.size F (t,(Z.charts.chart θ).x t z) θ) 2
        (volume.restrict (Icc 0 X.S)) ≤ ENNReal.ofReal (a * X.record.q.η) := by
    refine le_trans (eLpNorm_congr_ae ?_).le (hr i θ z)
    refine (ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_
    exact (hZ.capField_size F (q := (t,(Z.charts.chart θ).x t z)) ht θ).trans (hi _)
  refine ⟨hE.mono (by linarith),hF.mono (by linarith) le_rfl,fun q hq θ => ?_,fun r θ v t ht => ?_,
    fun F d hd => (hZ.capField_own R.own F d hd).trans (hm (by linarith)),
    hS.trans (hm (by linarith)),fun F hF θ z => ?_,
    fun t ht θ v => (hA t ht θ v).trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
  · rw [(hZ.symbols hq θ).2.1]
    have h₁ := R.scalars q hq θ
    have h₂ := abs_nonneg (X.defect q θ)
    have h₃ : H * X.record.q.η ≤ a * X.record.q.η := mul_le_mul_of_nonneg_right (by linarith) hη
    linarith
  · rw [hZ.area_eq ht v θ]
    refine le_trans (le_of_eq ?_) ((hw r θ v t ht).trans (ENNReal.ofReal_le_ofReal ?_))
    · exact congrArg (eLpNorm · 2 _) (funext fun x => hZ.gradient_eq r θ (q := (t,x)) ht)
    · exact mul_le_mul_of_nonneg_right (by linarith) (Z.e_pos r).le
  · rcases hF with rfl | rfl | rfl | rfl
    · exact hc 0 θ z fun q => rfl
    · exact hc 1 θ z fun q => (size_scalar _).symm
    · exact hc 3 θ z fun q => rfl
    · exact (hZ.ray_turn (by linarith) R.rays (le_add_self.trans R.coefficients) θ z).trans
        (hm (by linarith))

end Rows
end PrefixData.Base.IsSigned
end Curvature.Aggregation
