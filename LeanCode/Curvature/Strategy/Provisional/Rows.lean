import Curvature.Optical.PhaseSlab.SliceGradient
import Curvature.Strategy.Provisional.Ordinary.Qualitative
import Curvature.Strategy.Provisional.Transition

/-!
# The running optical rows

Definition `st:fd152-4:rows`. For every `r ∈ [0,S]` the three numbers `X₁(r)`, `X₂(r)`, `X₃(r)` in
`[0,∞]` are the suprema over all signs, angles and levels of the three rows of the broad bounds on
`[0,r]`, separately in each row. In the second row `τ` and `b - 1` enter with pointwise absolute
suprema over the points of the face with times in `[0,r]`. At `r = 0` these are suprema over the cap
and all time integrals vanish. For `r > 0` they agree with the essential suprema of the broad bounds
by continuity, so the broad bounds are bounds on the running rows at `r = S`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event Sign)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {S Λ : ℝ}

section Rows
variable (T : TransportedDatum S) (σ : Sign) (θ : Sphere) (c r : ℝ)

/-- The pointwise supremum of `|m|` over the points of the face `{v_σ = c}` with times in `[0,r]`.
It is zero on an empty face. -/
def pointSup (m : Event → ℝ) : ℝ≥0∞ := ⨆ p ∈ faceSet T σ θ c r, ENNReal.ofReal |m p|

/-- The second row `E(χ) + E(ζ) + sup|τ| + sup|b-1|` with pointwise absolute suprema. -/
def supremumRow : ℝ≥0∞ :=
  faceEnergy T σ θ c r (chiField T σ θ) + faceEnergy T σ θ c r (zetaField T σ θ) +
    pointSup T σ θ c r (fun p => PhaseSlab.tau (T.phase σ) p θ) +
      pointSup T σ θ c r fun p => T.b σ p θ - 1

/-- The screen lengths of the four fields `χ, d, κ̄, ζ` of the first row. -/
def rayLengths : Fin 4 → Event → ℝ :=
  ![fieldLength T σ θ (chiField T σ θ),fieldLength T σ θ (defectField T σ θ),
    fieldLength T σ θ (kappaBarField T σ θ),fieldLength T σ θ (zetaField T σ θ)]

end Rows

/-- **Definition** `st:fd152-4:rows`. The running rows `(X₁(r),X₂(r),X₃(r))`, indexed by `Fin 3`.
The supremum over the signs, angles and levels is taken separately in each row. All cap terms use
`dA₀`, the bulk terms use `n dt dA_t` and the ray norms `L²([0,r],dt)`. The values lie in
`[0,∞]`. -/
def runningRow (T : TransportedDatum S) (i : Fin 3) (r : ℝ) : ℝ≥0∞ :=
  ⨆ (σ : Sign) (θ : Sphere) (c : ℝ),
    ![rayRow T σ θ c r,supremumRow T σ θ c r,shearRow T σ θ c r] i

/-! ### Monotonicity and the values at time zero -/

section Basic
variable (T : TransportedDatum S) (σ : Sign) (θ : Sphere) (c : ℝ) {r r' : ℝ}

theorem pointSup_mono (h : r ≤ r') (m : Event → ℝ) :
    pointSup T σ θ c r m ≤ pointSup T σ θ c r' m :=
  biSup_mono fun _ hp => ⟨Icc_subset_Icc_right h hp.1,hp.2⟩

theorem supremumRow_mono (h : r ≤ r') : supremumRow T σ θ c r ≤ supremumRow T σ θ c r' :=
  add_le_add (add_le_add (add_le_add (faceEnergy_mono T σ θ c _ h) (faceEnergy_mono T σ θ c _ h))
    (pointSup_mono T σ θ c h _)) (pointSup_mono T σ θ c h _)

/-- The running rows are nondecreasing. -/
theorem runningRow_mono (i : Fin 3) : Monotone (runningRow T i) := fun r r' h => by
  refine iSup_mono fun σ => iSup_mono fun θ => iSup_mono fun c => ?_
  have hr := rows_mono T σ θ c h
  fin_cases i
  exacts [hr.1,supremumRow_mono T σ θ c h,hr.2.2]

/-- At time zero the pointwise supremum is taken over the cap. -/
theorem pointSup_zero (m : Event → ℝ) : pointSup T σ θ c 0 m =
    ⨆ (x : Space) (_ : T.v σ (0,x) θ = c), ENNReal.ofReal |m (0,x)| := by
  refine le_antisymm (iSup₂_le fun p hp => ?_) (iSup₂_le fun x hx => ?_)
  · obtain ⟨t,x⟩ := p
    obtain rfl : t = 0 := le_antisymm hp.1.2 hp.1.1
    exact le_iSup₂_of_le (f := fun (x : Space) (_ : T.v σ (0,x) θ = c) =>
      ENNReal.ofReal |m (0,x)|) x hp.2 le_rfl
  · exact le_iSup₂_of_le (f := fun p (_ : p ∈ faceSet T σ θ c 0) => ENNReal.ofReal |m p|)
      (0,x) ⟨⟨le_rfl,le_rfl⟩,hx⟩ le_rfl

theorem bulkNorm_zero {k : ℕ} (q : ℝ≥0∞) (F : SlotField k) : bulkNorm T σ θ c 0 q F = 0 := by
  rw [bulkNorm,faceMeasure_zero,eLpNorm_measure_zero]

theorem rayNorm_zero {k : ℕ} (F : SlotField k) : rayNorm T σ θ c 0 F = 0 := by
  simp [rayNorm]

/-- All time integrals vanish at time zero. The first and the third row are zero there. -/
theorem runningRow_zero : runningRow T 0 0 = 0 ∧ runningRow T 2 0 = 0 := by
  have h₁ (σ : Sign) (θ : Sphere) (c : ℝ) : rayRow T σ θ c 0 = 0 := by
    simp only [rayRow,rayNorm_zero,add_zero]
  have h₂ (σ : Sign) (θ : Sphere) (c : ℝ) : shearRow T σ θ c 0 = 0 := by
    simp only [shearRow,bulkNorm_zero,add_zero]
  constructor
  · change ⨆ (σ : Sign) (θ : Sphere) (c : ℝ), rayRow T σ θ c 0 = 0
    simp only [h₁,iSup_const,ENNReal.iSup_zero]
  · change ⨆ (σ : Sign) (θ : Sphere) (c : ℝ), shearRow T σ θ c 0 = 0
    simp only [h₂,iSup_const,ENNReal.iSup_zero]

/-- At time zero the second row consists of the cap norms of `χ, ζ` for `dA₀` and of the suprema of
`|τ|` and `|b-1|` over the cap. -/
theorem runningRow_cap : runningRow T 1 0 = ⨆ (σ : Sign) (θ : Sphere) (c : ℝ),
    (capNorm T σ θ c 2 (chiField T σ θ) + capNorm T σ θ c 4 (chiField T σ θ) +
      (capNorm T σ θ c 2 (zetaField T σ θ) + capNorm T σ θ c 4 (zetaField T σ θ)) +
        (⨆ (x : Space) (_ : T.v σ (0,x) θ = c),
          ENNReal.ofReal |PhaseSlab.tau (T.phase σ) (0,x) θ|) +
          ⨆ (x : Space) (_ : T.v σ (0,x) θ = c), ENNReal.ofReal |T.b σ (0,x) θ - 1|) := by
  refine iSup_congr fun σ => iSup_congr fun θ => iSup_congr fun c => ?_
  change supremumRow T σ θ c 0 = _
  simp only [supremumRow,faceEnergy,bulkNorm_zero,zero_add,pointSup_zero]

end Basic

/-! ### The rows in the transported charts -/

section Charts
variable {T : TransportedDatum S} {σ : Sign} {θ : Sphere} (C : FaceChart T σ θ) {c r : ℝ}
include C

/-- The chart maps `[0,r] × ℝ²` onto the part of the face with times in `[0,r]`. -/
theorem FaceChart.faceSet_image (hr : r ≤ S) :
    faceSet T σ θ c r = C.face c '' (Icc 0 r ×ˢ univ) := by
  refine Subset.antisymm (fun p hp => ?_) ?_
  · obtain ⟨t,x⟩ := p
    have ht : t ∈ Icc 0 S := ⟨hp.1.1,hp.1.2.trans hr⟩
    refine ⟨(t,(C.inverse (t,x)).2),⟨hp.1,mem_univ _⟩,?_⟩
    have h₁ : C.inverse (t,x) = (c,(C.inverse (t,x)).2) :=
      Prod.ext ((C.inverse_fst ht x).trans hp.2) rfl
    exact Prod.ext rfl ((congrArg (fun q => C.X (t,q)) h₁).symm.trans (C.slices.left t ht x))
  · rintro _ ⟨q,hq,rfl⟩
    exact C.face_mem hr hq.1

/-- The pointwise supremum in the plane labels, first along the rays. -/
theorem FaceChart.pointSup_eq (hr : r ≤ S) (m : Event → ℝ) :
    pointSup T σ θ c r m = ⨆ y : R₂, C.rayMax c r m y := by
  refine le_antisymm (iSup₂_le fun p hp => ?_) (iSup_le fun y => iSup₂_le fun t ht => ?_)
  · rw [C.faceSet_image hr] at hp
    obtain ⟨q,hq,rfl⟩ := hp
    exact le_iSup_of_le q.2 (le_iSup₂_of_le (f := fun t (_ : t ∈ Icc 0 r) =>
      ENNReal.ofReal |m (C.face c (t,q.2))|) q.1 hq.1 le_rfl)
  · exact le_iSup₂_of_le (f := fun p (_ : p ∈ faceSet T σ θ c r) => ENNReal.ofReal |m p|)
      (C.face c (t,y)) (C.face_mem hr ht) le_rfl

/-- On a positive interval the pointwise supremum of a continuous function is its norm in `L^∞` for
the bulk measure of the face. -/
theorem FaceChart.pointSup_top (h0 : 0 < r) (hr : r ≤ S) {m : Event → ℝ}
    (hm : ContinuousOn m (faceSet T σ θ c r)) :
    pointSup T σ θ c r m = eLpNorm m ⊤ (faceMeasure T σ θ c r) := by
  rw [eLpNorm_exponent_top]
  refine le_antisymm ?_ (eLpNormEssSup_le_of_ae_enorm_bound ?_)
  · by_cases hM : eLpNormEssSup m (faceMeasure T σ θ c r) = ⊤
    · rw [hM]
      exact le_top
    have he : ∀ᵐ p ∂faceMeasure T σ θ c r,
        |m p| ≤ (eLpNormEssSup m (faceMeasure T σ θ c r)).toReal := by
      filter_upwards [ae_le_eLpNormEssSup (f := m) (μ := faceMeasure T σ θ c r)] with p hp
      rw [← Real.norm_eq_abs, ← toReal_enorm]
      exact ENNReal.toReal_mono hM hp
    have key : ∀ M : ℝ, (∀ᵐ p ∂faceMeasure T σ θ c r, |m p| ≤ M) →
        ∀ p ∈ faceSet T σ θ c r, |m p| ≤ M := by
      intro M hN p hp
      have ha := C.face_aemeasurable hr c
      rw [C.faceMeasure_map hr c] at hN
      have h₁ := ae_of_ae_map (ha.1.mono_ac (withDensity_absolutelyContinuous _ _)) hN
      rw [ae_withDensity_iff' ha.2,FaceChart.stripMeasure_eq] at h₁
      have h₂ : (fun q => |m (C.face c q)|) =ᵐ[volume.restrict (Icc 0 r ×ˢ univ)]
          fun q => min |m (C.face c q)| M := by
        filter_upwards [h₁,ae_restrict_mem (measurableSet_Icc.prod .univ)] with q hq hs
        exact (min_eq_left (hq (ENNReal.ofReal_pos.mpr
          (C.bulkDensity_pos ⟨hs.1.1,hs.1.2.trans hr⟩ c)).ne')).symm
      have hc := (C.magnitude_continuous hr hm).abs
      have h₃ := Measure.eqOn_of_ae_eq h₂ hc (hc.inf continuousOn_const) (by
        rw [interior_prod_eq,interior_Icc,interior_univ,closure_prod_eq,closure_Ioo h0.ne,
          closure_univ])
      rw [C.faceSet_image hr] at hp
      obtain ⟨q,hq,rfl⟩ := hp
      exact min_eq_left_iff.mp (h₃ hq).symm
    exact iSup₂_le fun p hp => ENNReal.ofReal_le_of_le_toReal (key _ he p hp)
  · filter_upwards [faceMeasure_ae T σ θ c (r := r)] with p hp
    rw [Real.enorm_eq_ofReal_abs]
    exact le_iSup₂_of_le (f := fun p (_ : p ∈ faceSet T σ θ c r) => ENNReal.ofReal |m p|)
      p ⟨hp.2.1,hp.2.2⟩ le_rfl

omit C in
/-- The trace `τ` and the defect `b - 1` are continuous on every face up to the caps. -/
theorem trace_continuous (T : TransportedDatum S) (σ : Sign) (θ : Sphere) (hr : r ≤ S) :
    ContinuousOn (fun p => PhaseSlab.tau (T.phase σ) p θ) (faceSet T σ θ c r) ∧
      ContinuousOn (fun p => T.b σ p θ - 1) (faceSet T σ θ c r) := by
  have hs : faceSet T σ θ c r ⊆ PhaseSlab.space (Time.Domain.closedInterval T.pos) Space :=
    fun p hp => ⟨⟨hp.1.1,hp.1.2.trans hr⟩,mem_univ _⟩
  refine ⟨(PhaseSlab.smooth_continuousOn (PhaseSlab.joint_slab
    (PhaseSlab.joint_tau (P := T.phase σ)) (mem_univ θ))).mono hs,?_⟩
  have hb : ContinuousOn (fun p => (T.phase σ).b p θ) (faceSet T σ θ c r) :=
    (PhaseSlab.smooth_continuousOn (PhaseSlab.joint_slab
      (PhaseSlab.joint_b (P := T.phase σ)) (mem_univ θ))).mono hs
  exact (hb.sub (continuousOn_const (c := (1:ℝ)))).congr fun p hp =>
    congrArg (· - 1) (T.phase_b (hs hp).1).symm

/-- For `0 < r ≤ S` the second row agrees with the row of the broad bounds, which has essential
suprema for the bulk measure. -/
theorem FaceChart.supremumRow_eq (h0 : 0 < r) (hr : r ≤ S) :
    supremumRow T σ θ c r = energyRow T σ θ c r := by
  have hc := trace_continuous (c := c) T σ θ hr
  have h₁ (m : Event → ℝ) : eLpNorm m ⊤ (faceMeasure T σ θ c r) = bulkNorm T σ θ c r ⊤
      fun p => Dispersive.Rays.scalar (ℝ × Space) (m p) := by
    rw [bulkNorm]
    refine (eLpNorm_norm m).symm.trans (eLpNorm_congr_ae (Eventually.of_forall fun p => ?_))
    exact (size_scalar (m p)).symm
  rw [supremumRow,C.pointSup_top h0 hr hc.1,C.pointSup_top h0 hr hc.2,h₁,h₁]
  rfl

end Charts

section Labels
variable {T : TransportedDatum S} {h : UniformDatum T Λ} (L : LabelCharts h) {r : ℝ}
include L

omit L in
private theorem ray_integral {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) (r : ℝ) :
    eLpNorm f 2 (volume.restrict (Icc 0 r)) =
      (∫⁻ t in Icc 0 r, ENNReal.ofReal (f t) ^ 2) ^ (1/2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat,Real.enorm_of_nonneg (hf _)]

/-- The first row in initial labels. The supremum over the face indices is taken after the sum over
the four field names, and in each term the supremum over the plane labels after the time
integral. -/
theorem runningRow_first (hr : r ≤ S) : runningRow T 0 r = ⨆ (σ : Sign) (θ : Sphere) (c : ℝ),
    ∑ i, ⨆ y : R₂, (∫⁻ t in Icc 0 r,
      ENNReal.ofReal (rayLengths T σ θ i ((L.graphChart σ θ).face c (t,y))) ^ 2) ^ (1/2 : ℝ) := by
  refine iSup_congr fun σ => iSup_congr fun θ => iSup_congr fun c => ?_
  change rayRow T σ θ c r = _
  have hQ {k : ℕ} (F : SlotField k) : rayNorm T σ θ c r F = ⨆ y : R₂, (∫⁻ t in Icc 0 r,
      ENNReal.ofReal (fieldLength T σ θ F ((L.graphChart σ θ).face c (t,y))) ^ 2) ^ (1/2 : ℝ) := by
    rw [(L.graphChart σ θ).rayNorm_eq h c hr F]
    exact iSup_congr fun y => ray_integral (f := fun t => fieldLength T σ θ F
      ((L.graphChart σ θ).face c (t,y))) (fun t => PositivePhase.size_nonneg _ _) r
  rw [Fin.sum_univ_four,rayRow,hQ,hQ,hQ,hQ]
  rfl

/-- On a positive prefix the second running row is the supremum of the second rows of the broad
bounds. -/
theorem runningRow_second (h0 : 0 < r) (hr : r ≤ S) :
    runningRow T 1 r = ⨆ (σ : Sign) (θ : Sphere) (c : ℝ), energyRow T σ θ c r :=
  iSup_congr fun σ => iSup_congr fun θ => iSup_congr fun _ =>
    (L.graphChart σ θ).supremumRow_eq h0 hr

/-- The broad bounds are the bounds `X₁(S) ≤ h`, `X₂(S) ≤ h + K₀η` and `X₃(S) ≤ h`. -/
theorem broadBounds_iff {K₀ a η : ℝ} : BroadBounds T K₀ a η ↔ 1 ≤ K₀ ∧ 0 ≤ a ∧
    runningRow T 0 S ≤ ENNReal.ofReal a ∧ runningRow T 1 S ≤ ENNReal.ofReal (a + K₀*η) ∧
      runningRow T 2 S ≤ ENNReal.ofReal a := by
  have h₁ : runningRow T 0 S = ⨆ (σ : Sign) (θ : Sphere) (c : ℝ), rayRow T σ θ c S := rfl
  have h₃ : runningRow T 2 S = ⨆ (σ : Sign) (θ : Sphere) (c : ℝ), shearRow T σ θ c S := rfl
  rw [h₁,h₃,runningRow_second L T.pos le_rfl]
  simp only [iSup_le_iff]
  exact ⟨fun H => ⟨H.one,H.nonneg,H.rays,H.energies,H.shear⟩,
    fun H => ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1,H.2.2.2.2⟩⟩

end Labels

/-! ### Prefix inputs -/

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {d : ℝ} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {z : Sizes}

/-- The running rows of prefix inputs. -/
abbrev Inputs.runningRow (I : Inputs P D hs S d z) : Fin 3 → ℝ → ℝ≥0∞ :=
  Provisional.runningRow I.transported

/-- The broad bounds of prefix inputs with qualitative records in terms of the running rows. -/
theorem Inputs.broad_iff (I : Inputs P D hs S d z) {hc : Compared I.toFramed Λ}
    (L : I.Qualitative hc) {K₀ a : ℝ} : I.Broad K₀ a ↔ 1 ≤ K₀ ∧ 0 ≤ a ∧
      I.runningRow 0 S ≤ ENNReal.ofReal a ∧ I.runningRow 1 S ≤ ENNReal.ofReal (a + K₀*z.η) ∧
        I.runningRow 2 S ≤ ENNReal.ofReal a :=
  broadBounds_iff L.toLabelCharts

end Curvature.Strategy.Provisional
