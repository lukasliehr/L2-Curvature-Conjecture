import Curvature.Optical.ShortNull.Traces.Fixed
import Curvature.Optical.SignedPhase.Areas
import Curvature.Recovery.Datum.Facts
import Curvature.Recovery.Datum.TraceFrame

/-!
# Integrated traces and restriction of a uniform bound

Lemma `st:fd178-1:trace`. The leaves of a fixed signed phase have charts of the constant
`D = 9K⁶`. The transverse power estimate and the critical trace estimate hold on every section with
the constant `C(K) = 4D³`, and they integrate over the face since the lapse and the length of the
interval are at most one. The time suprema are essential suprema for `dt`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery
open Angular (Sphere planeAt)
open Coarea (TemporalSlab)
open CoordinateDensity (differentialLength)
open DivCurl (arrayNorm)
open Harmonic (X volumeMeasure)
open Optical (FixedPhase)
open Optical.Section.Critical (arrayRate array_magnitude gradientConstant_two magnitude_critical)
open SliceMeasurable (timeMeasure)

local notation "S₃" => 𝓘(ℝ,X)

/-- The number `C(K) = 4D³` with the constant `D = 9K⁶` of the leaf and face charts. -/
def traceNumber (K : ℝ) : ℝ := 4 * (9 * K ^ 6) ^ 3

theorem traceNumber_pos {K : ℝ} (hK : 1 ≤ K) : 0 < traceNumber K := by
  have : 0 < K := zero_lt_one.trans_le hK
  unfold traceNumber
  positivity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {J : Time.Domain} {P : J → Type*} [∀ r, TopologicalSpace (P r)]
  [∀ r, ChartedSpace X (P r)] [∀ r, IsManifold 𝓘(ℝ,X) ∞ (P r)] {j : ∀ r, P r → M}
  [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)] [∀ r, SecondCountableTopology (P r)]
  [MeasurableSpace M] [BorelSpace M]

section Single

variable {o : DivCurl.TimeOrientation I g} {F : ℝ × X → M} {σ : ℝ} {u : M × Sphere → ℝ}
  {t₀ t₁ K : ℝ} (h : FixedPhase (V := X) I g J t P j o F σ u t₀ t₁ K) (θ : Sphere) (v : ℝ)
  {r s : ℝ}

/-- The face `{u(·,θ) = v, t ∈ [r,s]}` with its measure `n dt dA_t`. -/
def phaseFace (r s : ℝ) : Measure M :=
  ((h.phase.fixed h.slab.toTemporalSlab h.slab.smooth_clock θ).face v).restrict (t ⁻¹' Icc r s)

variable (hs : Icc r s ⊆ J.carrier)

/-- The leaves over `[r,s]` with the volumes `dμ_t`. The outer norms use `dt` on `[r,s]`. -/
abbrev phaseLeaves : Leaves (⟨Icc r s,ordConnected_Icc⟩ : Time.Interval)
    (fun τ => P ⟨τ.val,hs τ.property⟩) M := (slabLeaves h.slab.toTemporalSlab).cut hs

variable (hrs : r < s)

theorem phaseFace_eq [SecondCountableTopology M] (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) :
    phaseFace h θ v r s = (h.nullSlab θ e hs v hrs).nullMeasure :=
  Coarea.SignedPhase.face_chart _ _ (Set.ext fun _ => and_comm) hs

omit [MeasurableSpace M] [BorelSpace M] in
include hrs in
/-- The outer norms are suprema over all times of `[r,s]`. -/
theorem phase_sup {κ : Type*} [Fintype κ] {U : M → κ → ℝ} (hU : Continuous U) {p : ℝ≥0∞}
    (hp : 1 ≤ p) : (phaseLeaves h hs).mixed ⊤ p U = (phaseLeaves h hs).sup p U :=
  slab_mixed_top h.slab.toTemporalSlab h.product hs hrs hU hp

variable {e : Fin 3 → ∀ p : M, TangentSpace I p} (he : LeafTriad I g t e)

include he hrs in
/-- The fourth power of a smooth scalar on a face. -/
theorem phase_four [SecondCountableTopology M] {f : M → ℝ} (hf : SmoothScalar I f)
    (h₆ : (phaseLeaves h hs).mixed ⊤ 6 (single f) < ⊤) :
    eLpNorm f 4 (phaseFace h θ v r s) ^ 4 ≤ ENNReal.ofReal (traceNumber K) *
      (phaseLeaves h hs).mixed ⊤ 6 (single f) ^ 3 *
        (phaseLeaves h hs).mixed ⊤ 2 (frameGrad e (single f)) := by
  obtain ⟨a⟩ : Nonempty (OrthonormalBasis (Fin 2) ℝ (planeAt θ)) := FixedPhase.exists_basis θ
  have hS := h.slab.toTemporalSlab
  have hU : SmoothArray I (single f) := fun _ => hf
  have hc := hU.continuous
  have hd := (frameGrad_smooth he hU).continuous
  rw [phase_sup h hs hrs hc (by norm_num)] at h₆ ⊢
  rw [phase_sup h hs hrs hd (by norm_num)]
  set ℓ := phaseLeaves h hs
  set Y := ENNReal.ofReal (traceNumber K) * ℓ.sup 6 (single f) ^ 3 *
    ℓ.sup 2 (frameGrad e (single f))
  have key : eLpNorm f 4 (h.nullSlab θ a hs v hrs).nullMeasure ≤ Y ^ (4:ℝ)⁻¹ := by
    refine Optical.ShortNull.Slab.face_uniform _ (by norm_num) (by norm_num) fun τ hτ => ?_
    rw [h.section_norm θ a hs v hrs f 4 hτ]
    refine (ENNReal.le_rpow_inv_iff (by norm_num)).mpr ?_
    let ρ : J := ⟨τ,hs hτ⟩
    have h₀ : eLpNorm (f ∘ j ρ) 6 (volumeMeasure (hS.slice_metric ρ)) ≤ ℓ.sup 6 (single f) := by
      refine le_trans (le_of_eq ?_) (ℓ.slice_le_sup 6 (single f) ⟨τ,hτ⟩)
      refine eLpNorm_congr_norm_ae (.of_forall fun x => ?_)
      rw [single_length,Real.norm_eq_abs,Real.norm_eq_abs,abs_abs]
      rfl
    have h₁ : eLpNorm (differentialLength (inducedField S₃ I (j ρ) g) (f ∘ j ρ)) 2
        (volumeMeasure (hS.slice_metric ρ)) ≤ ℓ.sup 2 (frameGrad e (single f)) := by
      refine le_trans (le_of_eq ?_) (ℓ.slice_le_sup 2 (frameGrad e (single f)) ⟨τ,hτ⟩)
      exact congrArg (fun w => eLpNorm w 2 (volumeMeasure (hS.slice_metric ρ)))
        (funext fun x => he.differential hS hf ρ x)
    have h₂ := (h.leafChart ρ θ a).four_le (EuclideanSpace.basisFun (Fin 3) ℝ)
      (((Coarea.scalar_contMDiff hf).comp (hS.smooth ρ)).of_le (by simp)) (h₀.trans_lt h₆) v
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast]
    refine h₂.trans ?_
    exact mul_le_mul' (mul_le_mul_right (pow_le_pow_left' h₀ 3) _) h₁
  rw [phaseFace_eq h θ v hs hrs a]
  have := (ENNReal.le_rpow_inv_iff (by norm_num)).mp key
  rwa [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast] at this

variable {κ : Type*} [Fintype κ] {U : M → κ → ℝ}

include he hrs in
/-- The critical trace on a face needs only the derivative on the right. -/
theorem phase_critical [SecondCountableTopology M] (hU : SmoothArray I U)
    (h₂ : (phaseLeaves h hs).mixed ⊤ 2 U < ⊤) :
    eLpNorm (fun p => arrayNorm (U p)) 2 (phaseFace h θ v r s) ≤
      ENNReal.ofReal (2 * (9 * K ^ 6) ^ 2) * (phaseLeaves h hs).mixed ⊤ (3/2) (frameGrad e U) := by
  obtain ⟨a⟩ : Nonempty (OrthonormalBasis (Fin 2) ℝ (planeAt θ)) := FixedPhase.exists_basis θ
  have hS := h.slab.toTemporalSlab
  have h32 : (1:ℝ≥0∞) ≤ 3/2 := by
    rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    norm_num
  rw [phase_sup h hs hrs hU.continuous (by norm_num)] at h₂
  rw [phase_sup h hs hrs (frameGrad_smooth he hU).continuous h32,
    phaseFace_eq h θ v hs hrs a]
  set ℓ := phaseLeaves h hs
  refine Optical.ShortNull.Slab.face_uniform _ (by norm_num) (by norm_num) fun τ hτ => ?_
  rw [h.section_norm θ a hs v hrs _ 2 hτ]
  let ρ : J := ⟨τ,hs hτ⟩
  let V : P ρ → EuclideanSpace ℝ κ := fun z => WithLp.toLp 2 (U (j ρ z))
  have hV : ContMDiff S₃ 𝓘(ℝ,EuclideanSpace ℝ κ) ∞ V :=
    (EuclideanSpace.equiv κ ℝ).symm.contDiff.contMDiff.comp
      (contMDiff_pi_space.mpr fun b => (Coarea.scalar_contMDiff (hU b)).comp (hS.smooth ρ))
  have hn : (fun z => ‖V z‖) = (fun p => arrayNorm (U p)) ∘ j ρ :=
    funext fun z => (DivCurl.arrayNorm_eq _).symm
  have m := array_magnitude (hS.slice_metric ρ) hV
  rw [hn] at m
  have h₀ : eLpNorm ((fun p => arrayNorm (U p)) ∘ j ρ) 2 (volumeMeasure (hS.slice_metric ρ)) < ⊤ :=
    (ℓ.slice_le_sup 2 U ⟨τ,hτ⟩).trans_lt h₂
  refine (magnitude_critical (h.leafChart ρ θ a) (EuclideanSpace.basisFun (Fin 3) ℝ) m
    gradientConstant_two h₀ v).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) ?_)
  · rw [show (2:ℝ) * 2 = 2 ^ 2 by norm_num,Real.sqrt_sq zero_le_two]
  · refine le_trans (le_of_eq ?_) (ℓ.slice_le_sup (3/2) (frameGrad e U) ⟨τ,hτ⟩)
    exact congrArg (fun w => eLpNorm w (3/2) (volumeMeasure (hS.slice_metric ρ)))
      (funext fun x => he.rate hS hU ρ x)

include he hrs in
/-- The square of a smooth array on a face. -/
theorem phase_square [SecondCountableTopology M] (hU : SmoothArray I U) :
    eLpNorm (fun p => arrayNorm (U p)) 2 (phaseFace h θ v r s) ≤ ENNReal.ofReal (traceNumber K) *
      ((phaseLeaves h hs).mixed ⊤ 2 U + (phaseLeaves h hs).mixed ⊤ (3/2) (frameGrad e U)) := by
  have hK := h.one_le
  rcases eq_or_ne ((phaseLeaves h hs).mixed ⊤ 2 U) ⊤ with h₂ | h₂
  · rw [h₂,top_add,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (traceNumber_pos hK)).ne']
    exact le_top
  · refine (phase_critical h θ v hs hrs he hU h₂.lt_top).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_add_self)
    have hD : 1 ≤ 9 * K ^ 6 := h.one_le_const
    unfold traceNumber
    nlinarith [pow_le_pow_right₀ hD (show 2 ≤ 3 by norm_num),pow_pos (zero_lt_one.trans_le hD) 2]

include hrs in
/-- The supremum of a smooth scalar on a face. -/
theorem phase_top {f : M → ℝ} (hf : SmoothScalar I f) :
    eLpNorm f ⊤ (phaseFace h θ v r s) ≤ (phaseLeaves h hs).mixed ⊤ ⊤ (single f) := by
  have hS := h.slab.toTemporalSlab
  have hU : SmoothArray I (single f) := fun _ => hf
  haveI (τ : Icc r s) : ((phaseLeaves h hs).measure τ).IsOpenPosMeasure :=
    ((hS.slice_metric ⟨τ.val,hs τ.property⟩).open_volume _).2
  rw [phase_sup h hs hrs hU.continuous le_top,Leaves.sup_top _ fun τ =>
    hU.continuous.comp (hS.smooth _).continuous,eLpNorm_exponent_top]
  refine eLpNormEssSup_le_of_ae_enorm_bound ?_
  have hm : MeasurableSet (t ⁻¹' Icc r s) := hS.clock.continuous.measurable measurableSet_Icc
  filter_upwards [ae_restrict_mem hm] with p hp
  obtain ⟨x,hx⟩ : p ∈ range (j ⟨t p,hs hp⟩) := by
    rw [hS.levels]
    rfl
  refine le_trans (le_of_eq ?_) (le_iSup₂_of_le (f := fun (τ : Icc r s) x =>
    ‖arrayNorm (single f ((phaseLeaves h hs).map τ x))‖ₑ) ⟨t p,hp⟩ x le_rfl)
  change _ = ‖arrayNorm (single f (j ⟨t p,hs hp⟩ x))‖ₑ
  rw [hx,single_length,Real.enorm_abs]

include he hrs in
/-- **Lemma** `st:fd178-1:trace`. The slab carries a single signed phase with the comparison number
`K` on a normal product over `ℝ³` and a smooth orthonormal frame `e` of its slices. The face is
`{u(·,θ) = v, t ∈ [r,s]}` with the measure `n dt dA_t`. All norms are extended. In the first bound
the norm in `L⁶` has to be finite, the other two hold without a condition. -/
theorem integrated_traces [SecondCountableTopology M] {f : M → ℝ} (hf : SmoothScalar I f)
    (hU : SmoothArray I U) :
    let ℓ := phaseLeaves h hs
    let ν := phaseFace h θ v r s
    let c := ENNReal.ofReal (traceNumber K)
    (ℓ.mixed ⊤ 6 (single f) < ⊤ → eLpNorm f 4 ν ^ 4 ≤
      c * ℓ.mixed ⊤ 6 (single f) ^ 3 * ℓ.mixed ⊤ 2 (frameGrad e (single f))) ∧
    eLpNorm (fun p => arrayNorm (U p)) 2 ν ≤
      c * (ℓ.mixed ⊤ 2 U + ℓ.mixed ⊤ (3/2) (frameGrad e U)) ∧
    eLpNorm f ⊤ ν ≤ ℓ.mixed ⊤ ⊤ (single f) :=
  ⟨phase_four h θ v hs hrs he hf,phase_square h θ v hs hrs he hU,phase_top h θ v hs hrs hf⟩

end Single

namespace FramedProduct

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Connection.Setting I g t} [MeasurableSpace M] [BorelSpace M] {a b Λ : ℝ}
  (P : FramedProduct C a b Λ) {Φ : FaceFamily I g t} {K₀ : ℝ} (hΦ : P.FixedPhases Φ.u K₀)
  (K : ClosedCut P.J) (x : Strategy.Sign × Sphere × ℝ) {κ : Type*} [Fintype κ] {U : M → κ → ℝ}
include hΦ

/-- Lemma `st:fd178-1:trace` for the faces and the norms of `st:fd176-1:norms` over a cut of a
framed product with two fixed phases. At a single time the face has no mass. -/
theorem face_traces {f : M → ℝ} (hf : SmoothScalar I f) (hU : SmoothArray I U) :
    let ℓ := P.slab.over K
    let ν := P.slab.faceMeasure P.long Φ K x
    let c := ENNReal.ofReal (traceNumber K₀)
    (ℓ.mixed ⊤ 6 (single f) < ⊤ → eLpNorm f 4 ν ^ 4 ≤
      c * ℓ.mixed ⊤ 6 (single f) ^ 3 * ℓ.mixed ⊤ 2 (grad C (single f))) ∧
    eLpNorm (fun p => arrayNorm (U p)) 2 ν ≤
      c * (ℓ.mixed ⊤ 2 U + ℓ.mixed ⊤ (3/2) (grad C U)) ∧
    eLpNorm f ⊤ ν ≤ ℓ.mixed ⊤ ⊤ (single f) := by
  haveI := P.secondCountable
  intro ℓ ν c
  rcases K.le.eq_or_lt with hK | hK
  · have hν : ν = 0 := by
      refine Measure.measure_univ_eq_zero.mp ?_
      have he := P.slab.face_null P.long Φ K x (A := Icc K.left K.right)
        (by rw [hK,Icc_self,Real.volume_singleton])
      refine le_antisymm ((measure_mono_ae ?_).trans he.le) zero_le
      exact (P.slab.face_carrier P.long Φ K x).mono fun p hp _ => hp.2
    simp [hν]
  · exact integrated_traces (hΦ x.1) x.2.1 x.2.2 K.subset hK (triad_setting C) hf hU

end FramedProduct

end Curvature.Recovery
