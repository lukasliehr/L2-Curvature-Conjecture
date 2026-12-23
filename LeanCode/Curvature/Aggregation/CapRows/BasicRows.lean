import Curvature.Aggregation.CapRows.Symbols
import Curvature.Aggregation.CapRows.VectorRows
import Curvature.Aggregation.CompactNormal.RoughRows
import Curvature.Aggregation.OrientedGram.CompactRemainder

/-!
# Normal, endpoint and temporal commutator terms

Lemma `st:fd137-2:basic-rows`. On every prepared pair and in both of its orders the rows
`Cq(NF)U(G)`, `C F U(G)` and `C F g_t(∇log n,U) L'G` converge absolutely, and

* `|I[Cq(NF)U(G)]| ≤ K E Λ^(-1/2) r⁻¹`,
* `|I_t[C F U(G)]| ≤ K E r⁻³` for `t = 0, S`,
* `|I[C F g_t(∇log n,U) L'G]| ≤ K E η Λ^(-1/12) r⁻³`.

The vector `U/q` or `U/q²` is separated from the two caps. The caps of `Nf` and `d_P f` are bounded
in `L²(dV)` by `√Λ`, those of `f` in `L²(dV)` and in `L²(dμ_t)` by a constant, those of `d_P f` in
`L²(dμ_t)` by `√Λ`, those of `Lf` in `L²(dV)` by `Λ^(5/12)`, and `|∇log n| ≤ K₁η`. The constant is
fixed before the datum.
-/

open MeasureTheory Set
open scoped ENNReal NNReal Real
noncomputable section

namespace Curvature.Aggregation.CapRows

open Angular (Space Sphere)
open CapInputs CompactNormal
open CapTransfer (transferConstant transferConstant_nonneg)
open CompactEstimates (RowPairing)
open Initial.Differentiate (unit)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open OrientedGram (PairSymbol capPairs secondRow secondTrace)
open Slab (side)

/-! ### The caps of the symbols -/

section Slots

variable {S Kg : ℝ} {G : ChartedSlab S Kg} {κ : NormalConstants} (P : NormalPair κ G) (m : Fin 2)
    (k : ℕ)

/-- The caps of `d_P f` in `L²(dV)`. -/
theorem gradient_slot : eLpNorm (P.A m P.frame 1 k (slopeArray P.frame P.symbol.f)) 2 G.dV ≤
    ENNReal.ofReal (P.W m k * (κ.slot Kg * P.spectral.Λ ^ (1/2 : ℝ))) := by
  have h := P.row_gradient m one_index.2.2 P.frame P.frame one_index.2.1 k (s := .dP) (.inl rfl)
  have h₁ : (fun (q : Event) (θ : Sphere) =>
      G.lapseFactor 0 q θ • P.symbol.scalarArray P.frame .dP q θ) =
        slopeArray P.frame P.symbol.f := by
    funext q θ
    rw [ChartedSlab.lapseFactor,zpow_zero,Complex.ofReal_one,one_smul]
    rfl
  refine (congrArg (fun Y : Event → Sphere → Slots 1 => eLpNorm (P.A m P.frame 1 k Y) 2 G.dV)
    h₁).symm.trans_le (h.trans_eq (congrArg _ ?_))
  rw [Real.sqrt_eq_rpow]
  ring

/-- The caps of `d_P f` in `L²(dμ_t)`. -/
theorem gradient_slice {t : ℝ} (ht : t ∈ Icc 0 S) :
    eLpNorm (P.A m P.frame 1 k (slopeArray P.frame P.symbol.f)) 2
      ((PhaseSlab.sliceVolume G.slab t).map (Prod.mk t)) ≤
        ENNReal.ofReal (P.W m k * (2 * π * κ.Kb * P.spectral.Λ ^ (1/2 : ℝ))) := by
  rw [slice_norm]
  obtain ⟨-,h₁,-,h₂⟩ := CapTransfer.record_caps m P.frame k ht P
  refine le_of_eq_of_le (congrArg (eLpNorm · 2 _) (funext fun x => ?_))
    (h₁.trans (ENNReal.ofReal_le_ofReal (h₂.trans_eq ?_)))
  · exact cap_point P.toGeometryPair P.frame m 1 k fun θ _ =>
      (CapTransfer.components_raise (G := G) (e := P.frame) (q := (t,x)) ht
        (Canonical.screenD G.phase (t,x) θ fun q => P.symbol.f q θ)).symm
  · rw [ScalarPair.W,Real.sqrt_eq_rpow]
    ring

/-- The caps of `f` in `L²(dV)`. -/
theorem scalar_square : eLpNorm (P.A m P.frame 1 k fun q θ => (P.symbol.f q θ : ℂ)) 2 G.dV ≤
    ENNReal.ofReal (P.W m k * (κ.slot Kg * P.spectral.Λ ^ (0:ℝ))) := by
  have h := (P.single_slots m one_index.2.2 P.frame P.frame one_index.2.1 k).1 2 le_rfl
  rw [P.symbol.weighted_zero] at h
  refine h.trans_eq (congrArg _ ?_)
  have h₁ : (1 - 2 / (2:ℝ≥0∞).toReal : ℝ) = 0 := by norm_num
  rw [h₁]
  ring

end Slots

/-! ### The three rows on a pair of caps -/

section Pair

variable {S Kg : ℝ} {G : ChartedSlab S Kg}

/-- The powers of a row of the inverse degree `d` with caps of the sizes `xΛ^s` and `yΛ^t`. -/
theorem row_cost {κ : PairConstants} (P : ScalarPair κ G) {E x y s t w : ℝ} (d : ℤ)
    (h : s + t - 2 + d / 2 = w) : P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-d) *
      (E * ((x * P.spectral.Λ ^ s) * (y * P.spectral.Λ ^ t))) =
        x * y * (E * (P.spectral.Λ ^ w * P.r ^ (-d))) := by
  rw [← h,← P.degree_cost d (s + t),Real.rpow_add (ScalarPair.Λ_pos P.spectral)]
  ring

/-- The constants of the normal row, of the trace and of the temporal commutator. -/
def basicConstant (κ : NormalConstants) (Kg : ℝ) : Fin 3 → ℝ :=
  ![transferConstant κ.toGeometryConstants (screenMonomial 1) slotContraction *
      (κ.slot Kg * κ.slot Kg),
    transferConstant κ.toGeometryConstants (screenMonomial 2) slotContraction *
      (κ.Kb * (2 * π * κ.Kb)),
    transferConstant κ.toGeometryConstants (screenMonomial 2) outerContraction *
      (κ.slot Kg * κ.Kb * κ.K₁)]

theorem basicConstant_nonneg (κ : NormalConstants) (Kg : ℝ) (i : Fin 3) :
    0 ≤ basicConstant κ Kg i := by
  have h₁ := slot_constant κ.toGeometryConstants Kg
  have h₂ := zero_le_one.trans κ.one_le_Kb
  have h₃ := zero_le_one.trans κ.one_le_K₁
  fin_cases i
  · exact mul_nonneg (transferConstant_nonneg _ _ _) (mul_nonneg h₁ h₁)
  · exact mul_nonneg (transferConstant_nonneg _ _ _) (by positivity)
  · exact mul_nonneg (transferConstant_nonneg _ _ _) (mul_nonneg (mul_nonneg h₁ h₂) h₃)

variable {κ : NormalConstants} (P : NormalPair κ G)

private theorem square_dual : (2:ℝ≥0∞)⁻¹ + 2⁻¹ = 1⁻¹ := by
  rw [ENNReal.inv_two_add_inv_two,inv_one]

private theorem single_borel {X : Event → Sphere → ℝ} (hX : CylinderScalar P.toGeometryPair X) :
    JointBorel S fun q θ => single (X q θ) :=
  single_continuous.measurable.comp (TransportCap.joint_borel hX.joint)

/-- The row `(NF)U(G)/q`. -/
theorem normal_pairing : RowPairing P.toGeometryPair G.dV (fun q θ θ' =>
    G.normalD θ (fun q => P.symbol.f q θ) q * Canonical.screenD G.phase q θ'
      (fun q => P.symbol.f q θ') (Canonical.U G.phase q θ θ') / Canonical.q G.phase q θ θ' ^ 1)
    (basicConstant κ Kg 0 * (P.E * (P.spectral.Λ ^ (-1/2 : ℝ) * P.r ^ (-1:ℤ)))) := by
  have hΛ : 0 ≤ P.spectral.Λ ^ (1/2 : ℝ) := Real.rpow_nonneg (ScalarPair.Λ_pos _).le _
  have hs := slot_constant κ.toGeometryConstants Kg
  have f₀ := symbol_cylinder P.toGeometryPair
  have f₁ := cylinder_normal f₀
  have h := slot_row P.toGeometryPair (volume_measure P.toGeometryPair) P.frame f₁ f₀ 1
    (mul_nonneg (mul_nonneg hs hΛ) (mul_nonneg hs hΛ)) (cap_holder P.toGeometryPair P.frame
      (volume_measure P.toGeometryPair) (single_borel P f₁) (slopeArray_borel P.frame f₀.joint)
        square_dual (mul_nonneg hs hΛ) (fun k => (single_cap P.toScalarPair 0 P.frame k _ 2
          G.dV).trans_le ((normal_slot P 0 k).trans_eq (by rw [Real.sqrt_eq_rpow])))
            fun k => gradient_slot P 1 k)
  refine h.mono (le_of_eq ?_)
  have h₁ := row_cost P.toScalarPair (E := P.E) (x := κ.slot Kg) (y := κ.slot Kg) (s := 1/2)
    (t := 1/2) (w := -1/2) 1 (by norm_num)
  change _ = transferConstant κ.toGeometryConstants (screenMonomial 1) slotContraction *
    (κ.slot Kg * κ.slot Kg) * _
  rw [mul_assoc (transferConstant _ _ _),← h₁]
  norm_num

/-- The trace `F U(G)/q²` on the slices at both ends. -/
theorem trace_pairing {t : ℝ} (ht : t ∈ ({0,S} : Set ℝ)) : RowPairing P.toGeometryPair
    ((PhaseSlab.sliceVolume G.slab t).map (Prod.mk t)) (fun q θ θ' =>
      P.symbol.f q θ * Canonical.screenD G.phase q θ' (fun q => P.symbol.f q θ')
        (Canonical.U G.phase q θ θ') / Canonical.q G.phase q θ θ' ^ 2)
    (basicConstant κ Kg 1 * (P.E * P.r ^ (-3:ℤ))) := by
  have hp (a : ℝ) : 0 ≤ P.spectral.Λ ^ a := Real.rpow_nonneg (ScalarPair.Λ_pos _).le _
  have hb := zero_le_one.trans κ.one_le_Kb
  have hb' : 0 ≤ 2 * π * κ.Kb := by positivity
  have f₀ := symbol_cylinder P.toGeometryPair
  have hμ := slice_measure P.toGeometryPair (end_time G ht)
  have h := slot_row P.toGeometryPair hμ P.frame f₀ f₀ 2
    (mul_nonneg (mul_nonneg hb (hp 0)) (mul_nonneg hb' (hp (1/2)))) (cap_holder P.toGeometryPair
      P.frame hμ (single_borel P f₀) (slopeArray_borel P.frame f₀.joint) square_dual
        (mul_nonneg hb (hp 0)) (fun k => (single_cap P.toScalarPair 0 P.frame k _ 2 _).trans_le
          ((end_slots P 0 k ht).1.trans_eq (by rw [Real.rpow_zero,mul_one])))
            fun k => gradient_slice P 1 k (end_time G ht))
  refine h.mono (le_of_eq ?_)
  have h₁ := row_cost P.toScalarPair (E := P.E) (x := κ.Kb) (y := 2 * π * κ.Kb) (s := 0)
    (t := 1/2) (w := 0) 3 (by norm_num)
  change _ = transferConstant κ.toGeometryConstants (screenMonomial 2) slotContraction *
    (κ.Kb * (2 * π * κ.Kb)) * _
  rw [Real.rpow_zero,one_mul] at h₁
  rw [mul_assoc (transferConstant _ _ _),← h₁]
  norm_num

/-- The row `F g_t(∇log n,U) L'G/q²`. -/
theorem temporal_pairing : RowPairing P.toGeometryPair G.dV (fun q θ θ' =>
    P.symbol.f q θ * (G.slab.slice q (Canonical.logGrad G.slab q) (Canonical.U G.phase q θ θ') *
      G.nullD θ' (fun q => P.symbol.f q θ') q) / Canonical.q G.phase q θ θ' ^ 2)
    (basicConstant κ Kg 2 * (P.E * (P.symbol.η * (P.spectral.Λ ^ (-1/12 : ℝ) *
      P.r ^ (-3:ℤ))))) := by
  haveI := (volume_measure P.toGeometryPair).finite
  have hp (a : ℝ) : 0 ≤ P.spectral.Λ ^ a := Real.rpow_nonneg (ScalarPair.Λ_pos _).le _
  have hb := zero_le_one.trans κ.one_le_Kb
  have hs := slot_constant κ.toGeometryConstants Kg
  have hη := mul_nonneg P.K₁_pos.le P.symbol.η_mem.1.le
  have f₀ := symbol_cylinder P.toGeometryPair
  have f₁ := cylinder_null f₀
  have hc := cap_holder P.toGeometryPair P.frame (volume_measure P.toGeometryPair)
    (single_borel P f₀) (single_borel P f₁) square_dual (mul_nonneg hs (hp 0))
      (fun k => (single_cap P.toScalarPair 0 P.frame k _ 2 G.dV).trans_le (scalar_square P 0 k))
        fun k => (single_cap P.toScalarPair 1 P.frame k _ 2 G.dV).trans_le (null_slot P 1 k)
  have h₀ : 0 ≤ κ.slot Kg * P.spectral.Λ ^ (0:ℝ) * (κ.Kb * P.spectral.Λ ^ (5/12 : ℝ)) :=
    mul_nonneg (mul_nonneg hs (hp 0)) (mul_nonneg hb (hp _))
  have h := outer_row P.toGeometryPair (volume_measure P.toGeometryPair) P.frame f₀ f₁ 2
    (mul_nonneg h₀ hη) fun m n => by
      calc _ ≤ ∫⁻ q, ‖P.A 0 P.frame 1 m (fun q θ => single (P.symbol.f q θ)) q‖ₑ *
            ‖P.A 1 P.frame 1 n (fun q θ =>
              single (G.nullD θ (fun q => P.symbol.f q θ) q)) q‖ₑ *
                ENNReal.ofReal (κ.K₁ * P.symbol.η) ∂G.dV := by
            refine lintegral_mono_ae (G.dV_mem.mono fun q hq => mul_le_mul' le_rfl ?_)
            rw [← ofReal_norm,G.lapseArray_norm P.frame hq]
            exact ENNReal.ofReal_le_ofReal (P.lapse_slope_le hq)
        _ = _ * ENNReal.ofReal (κ.K₁ * P.symbol.η) :=
            lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
        _ ≤ _ * ENNReal.ofReal (κ.K₁ * P.symbol.η) := mul_le_mul' (hc m n) le_rfl
        _ = _ := by
            rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg (P.D_pos m).le
              (P.D_pos n).le) P.E_nonneg) h₀)]
            congr 1
            ring
  refine h.mono (le_of_eq ?_)
  have h₁ := row_cost P.toScalarPair (E := P.E) (x := κ.slot Kg) (y := κ.Kb) (s := 0)
    (t := 5/12) (w := -1/12) 3 (by norm_num)
  change _ = transferConstant κ.toGeometryConstants (screenMonomial 2) outerContraction *
    (κ.slot Kg * κ.Kb * κ.K₁) * _
  rw [show (1 - 2 * ((2:ℕ) : ℤ) : ℤ) = -3 by norm_num]
  linear_combination (transferConstant κ.toGeometryConstants (screenMonomial 2)
    outerContraction * (κ.K₁ * P.symbol.η)) * h₁

end Pair

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {κ : ProductConstants}

/-! ### The convergence of the temporal commutator -/

/-- The row `C F g_t(∇log n,U) L'G` is absolutely integrable for the product of the frequencies with
`dV` and with every `dμ_t`. -/
theorem temporal_convergent (d : PairDatum C κ) : d.ConvergentRow (temporalRow d) := by
  have w := d.cap_weights
  obtain ⟨hf,-,hK,h₀⟩ := d.row_scalars
  let Q := capPairs d.Λ (C.caps.c / √d.Λ) (d.pair.ν 0) (d.pair.ν 1)
  have hQ : ∀ z ∈ Q, z.1 ≠ 0 ∧ z.2 ≠ 0 := fun z hz => w.nonzero hz
  have hd : ∀ q ∈ side (Icc 0 d.S) Space, ∀ z ∈ Q,
      q ∈ Canonical.domain d.phase (unit z.1) (unit z.2) :=
    fun q hq z hz => (d.row_domain hq.1 (d.caps_eq ▸ hz)).1
  have hs := GeometricRows.pairDomain_subset d.phase
  have u := (GeometricRows.field_U d.phase).value.mono hs
  have f₀ := (GeometricRows.PairField.left hf).pair (P := d.phase)
  have g₀ := (GeometricRows.PairField.right
    (PrefixHeat.joint_symbolRate d.X d.pair.r)).pair (P := d.phase)
  have hc : GeometricRows.PairContinuous d.phase fun q θ θ' => realRow d q θ θ' 4 := by
    refine ((f₀.mul ((GeometricRows.slope_continuous (D := d.X.datum.slab) hs u).mul g₀)).mul
      ((GeometricRows.inverse_q d.phase).pow 2)).congr fun w _ => ?_
    exact (div_eq_mul_inv _ _).trans (congrArg _ (inv_pow _ _).symm)
  have hB : PairSymbol d.X.time (tsupport C.χ₀) Q
      (GeometricRows.rowSymbol fun q θ θ' => realRow d q θ θ' 4) :=
    GeometricRows.rowSymbol_pair hQ hd hc fun q hq hq' θ θ' => by
      change d.f q θ * _ / _ = 0
      rw [(h₀ q hq.1 hq' θ).1,zero_mul,zero_div]
  have hB' : PairSymbol d.X.time (tsupport C.χ₀) Q (temporalRow d) :=
    GeometricRows.pair_congr hB fun q hq z hz => (rows_real hq.1 (d.caps_eq ▸ hz)).2.2.2.2
  exact (hB'.absolute w hK).convergent

/-! ### The lemma -/

/-- **Lemma `st:fd137-2:basic-rows`.** The normal row `Cq(NF)U(G)`, the trace `C F U(G)` at both
ends and the temporal commutator `C F g_t(∇log n,U) L'G` of the second null adjoint. The constant is
fixed after the choices `C` of the prefix and the constants `κ` of the records, before the datum.
The opposite order is the datum `d.swap`. -/
theorem basic_rows (C : PrefixChoices p) (κ : ProductConstants) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ d : PairDatum C κ,
      (d.ConvergentRow (fun q z => secondRow d.phase d.F d.F q z 1) ∧
        ‖d.I fun q z => secondRow d.phase d.F d.F q z 1‖ ≤
          K * d.E * (d.Λ ^ (-1/2 : ℝ) * d.r ^ (-1:ℤ))) ∧
      (d.ConvergentRow (secondTrace d.phase d.F d.F) ∧ ∀ t ∈ ({0,d.S} : Set ℝ),
        ‖d.It t (secondTrace d.phase d.F d.F)‖ ≤ K * d.E * d.r ^ (-3:ℤ)) ∧
      d.ConvergentRow (temporalRow d) ∧
        ‖d.I (temporalRow d)‖ ≤ K * d.E * (d.η * (d.Λ ^ (-1/12 : ℝ) * d.r ^ (-3:ℤ))) := by
  let k := basicConstant κ.toNormalConstants C.K
  have hk (i : Fin 3) : 0 ≤ k i := basicConstant_nonneg κ.toNormalConstants C.K i
  have hK (i : Fin 3) : k i ≤ 1 + ∑ i, k i :=
    (Finset.single_le_sum (f := k) (fun i _ => hk i) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨1 + ∑ i, k i,le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hk i),fun d => ?_⟩
  obtain ⟨-,hr,-,-,hE⟩ := d.sizes
  have hΛ (a : ℝ) : 0 ≤ d.Λ ^ a := Real.rpow_nonneg d.sizes.1.le a
  have e : d.record.E = d.E := d.record_eq.2.2.2.2.2.2.1
  have hc := second_convergent d
  have h (i : Fin 3) {x : ℝ} (hx : 0 ≤ x) : k i * (d.record.E * x) ≤ (1 + ∑ i, k i) * d.E * x := by
    rw [e,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hK i) hE) hx
  refine ⟨⟨hc.1 1,?_⟩,⟨hc.2,fun t ht => ?_⟩,temporal_convergent d,?_⟩
  · have h₁ : d.I (fun q z => secondRow d.phase d.F d.F q z 1) =
        d.I (GeometricRows.rowSymbol fun q θ θ' => realRow d q θ θ' 0) :=
      d.I_congr fun q hq z hz => (rows_real hq hz).1
    have h₂ : (fun (q : Event) (θ θ' : Sphere) => realRow d q θ θ' 0) = fun q θ θ' =>
        d.X.charted.normalD θ (fun q => d.record.symbol.f q θ) q *
          Canonical.screenD d.X.charted.phase q θ' (fun q => d.record.symbol.f q θ')
            (Canonical.U d.X.charted.phase q θ θ') / Canonical.q d.X.charted.phase q θ θ' ^ 1 := by
      funext q θ θ'
      rw [pow_one]
      rfl
    rw [h₁,h₂]
    exact (normal_pairing d.record).2.trans (h 0 (mul_nonneg (hΛ _) (zpow_nonneg hr.le _)))
  · have h₁ : d.It t (secondTrace d.phase d.F d.F) =
        d.It t (GeometricRows.rowSymbol fun q θ θ' => realRow d q θ θ' 3) :=
      d.It_congr fun x z hz => (rows_real (end_time d.X.charted ht) hz).2.2.2.1
    rw [h₁]
    exact (trace_pairing d.record ht).2.trans (h 1 (zpow_nonneg hr.le _))
  · have h₁ : d.I (temporalRow d) =
        d.I (GeometricRows.rowSymbol fun q θ θ' => realRow d q θ θ' 4) :=
      d.I_congr fun q hq z hz => (rows_real hq hz).2.2.2.2
    rw [h₁]
    exact (temporal_pairing d.record).2.trans (h 2 (mul_nonneg d.X.size.1.le
      (mul_nonneg (hΛ _) (zpow_nonneg hr.le _))))

end Curvature.Aggregation.CapRows
