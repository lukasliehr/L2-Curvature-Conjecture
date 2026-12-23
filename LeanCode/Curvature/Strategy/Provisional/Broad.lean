import Curvature.Dispersive.Rays.Fields
import Curvature.Optical.AngularGeometry.ScreenNorm
import Curvature.Strategy.Provisional.Rays

/-!
# The broad bounds on the signed faces

Definition `st:fd152-2:broad`. The sections of the face `{v_σ = c}` carry the induced area `dA_t`
and the face carries the bulk measure `n dt dA_t`. The five terms of the energy `E`, the ray norm
`Q` and the three rows take values in `[0,∞]`, use the induced screen lengths in all slots, and are
defined on every initial interval `[0,r]`. The broad bounds are the rows on the whole interval.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum nablaP nablaL)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event Sign)
open Optical.PhaseSlab (ScreenFrame lapseExt lapseExt_measurable sheet space)

variable {S Λ : ℝ}

/-- A covariant tensor field of rank k on the slab. Screen fields are extended by projection. -/
abbrev SlotField (k : ℕ) := Event → (ℝ × Space) [×k]→L[ℝ] ℝ

section Norms
variable (T : TransportedDatum S) (σ : Sign) (θ : Sphere) (c r : ℝ) {k : ℕ}

/-- The induced area `dA_t` of the section `P_t = {v_σ(t,·,ω) = c}`. The increasing phase is `-v_σ`,
so its level is `-c`. -/
def faceArea (t : ℝ) : Measure Space := PhaseSlab.sectionArea (T.phase σ) t (-c) θ

/-- The bulk measure `n dt dA_t` of the face `{v_σ = c}` over `[0,r]`. -/
def faceMeasure : Measure Event :=
  ((PhaseSlab.face (T.phase σ) (-c) θ).restrict (Icc 0 r ×ˢ univ)).withDensity
    fun p => ENNReal.ofReal (T.slab.n p)

/-- The norm in `L^q(n dt dA_t)` of the screen length over `[0,r]`. -/
def bulkNorm (q : ℝ≥0∞) (F : SlotField k) : ℝ≥0∞ :=
  eLpNorm (fun p => (T.phase σ).size p θ (F p)) q (faceMeasure T σ θ c r)

/-- The norm in `L^q(dA_0)` of the screen length on the initial section. -/
def capNorm (q : ℝ≥0∞) (F : SlotField k) : ℝ≥0∞ :=
  eLpNorm (fun x => (T.phase σ).size (0,x) θ (F (0,x))) q (faceArea T σ θ c 0)

/-- The five terms of the first energy `E` of `st:fm109-3:plane-energy` on the face. -/
def faceEnergy (F : SlotField k) : ℝ≥0∞ :=
  bulkNorm T σ θ c r 2 F + bulkNorm T σ θ c r 2 (nablaP (T.phase σ) θ F) +
    bulkNorm T σ θ c r 2 (nablaL (T.phase σ) θ F) + capNorm T σ θ c 2 F + capNorm T σ θ c 4 F

/-- The norm `Q`, the supremum over the rays of the face of the norm in `L²(dt)` over `[0,r]`. It is
zero on an empty face. -/
def rayNorm (F : SlotField k) : ℝ≥0∞ :=
  ⨆ (γ : ℝ → Space) (_ : IsRay T σ θ c γ),
    eLpNorm (fun t => (T.phase σ).size (t,γ t) θ (F (t,γ t))) 2 (volume.restrict (Icc 0 r))

/-! ### The fields and the rows -/

/-- The second form `χ`. -/
def chiField : SlotField 2 := fun p => T.chi σ p θ

/-- The torsion `ζ`. -/
def zetaField : SlotField 1 := fun p => T.zeta σ p θ

/-- The one-form `κ̄ = κ - d_P log n`. -/
def kappaBarField : SlotField 1 := fun p => one ((T.phase σ).jet p θ).U

/-- The scalar `d = k(N,N) - N log n`. -/
def defectField : SlotField 0 := fun p => Dispersive.Rays.scalar _ ((T.phase σ).jet p θ).d

/-- The trace `τ = tr χ`. -/
def traceField : SlotField 0 := fun p => Dispersive.Rays.scalar _ (PhaseSlab.tau (T.phase σ) p θ)

/-- The defect `b - 1` of the null lapse. -/
def lapseField : SlotField 0 := fun p => Dispersive.Rays.scalar _ (T.b σ p θ - 1)

/-- The first row `Q(χ) + Q(d) + Q(κ̄) + Q(ζ)`. -/
def rayRow : ℝ≥0∞ :=
  rayNorm T σ θ c r (chiField T σ θ) + rayNorm T σ θ c r (defectField T σ θ) +
    rayNorm T σ θ c r (kappaBarField T σ θ) + rayNorm T σ θ c r (zetaField T σ θ)

/-- The second row `E(χ) + E(ζ) + ‖τ‖_∞ + ‖b-1‖_∞`. -/
def energyRow : ℝ≥0∞ :=
  faceEnergy T σ θ c r (chiField T σ θ) + faceEnergy T σ θ c r (zetaField T σ θ) +
    bulkNorm T σ θ c r ⊤ (traceField T σ θ) + bulkNorm T σ θ c r ⊤ (lapseField T σ θ)

/-- The third row `‖χ‖₂ + ‖∇_Pχ‖₂ + ‖∇_L^Pχ‖₂`. -/
def shearRow : ℝ≥0∞ :=
  bulkNorm T σ θ c r 2 (chiField T σ θ) +
    bulkNorm T σ θ c r 2 (nablaP (T.phase σ) θ (chiField T σ θ)) +
      bulkNorm T σ θ c r 2 (nablaL (T.phase σ) θ (chiField T σ θ))

end Norms

/-- **Definition** `st:fd152-2:broad`. The three broad bounds with the reals `K₀ ≥ 1` and `h ≥ 0` on
every face of both signs at all angles and levels, over the entire interval. -/
structure BroadBounds (T : TransportedDatum S) (K₀ h η : ℝ) : Prop where
  one : 1 ≤ K₀
  nonneg : 0 ≤ h
  rays : ∀ (σ : Sign) (θ : Sphere) (c : ℝ), rayRow T σ θ c S ≤ ENNReal.ofReal h
  energies : ∀ (σ : Sign) (θ : Sphere) (c : ℝ), energyRow T σ θ c S ≤ ENNReal.ofReal (h + K₀*η)
  shear : ∀ (σ : Sign) (θ : Sphere) (c : ℝ), shearRow T σ θ c S ≤ ENNReal.ofReal h

/-! ### Screen lengths -/

section Lengths
variable {T : TransportedDatum S} {σ : Sign} {θ : Sphere} {p : Event} {k : ℕ}

theorem size_scalar (a : ℝ) :
    (T.phase σ).size p θ (Dispersive.Rays.scalar (ℝ × Space) a) = |a| := by
  rw [PositivePhase.size,frameLength_eq,Fintype.sum_unique,Real.sqrt_sq_eq_abs]
  rfl

/-- On fields extended by the projection the screen length is the observer length. -/
theorem size_observer (hp : p.1 ∈ Icc 0 S) {F : (ℝ × Space) [×k]→L[ℝ] ℝ}
    (hF : pull ((T.phase σ).proj p θ) F = F) :
    (T.phase σ).size p θ F = PhaseSlab.size T.slab p F := by
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  obtain ⟨e,he⟩ := PhaseSlab.exists_frame (T.phase σ) (p := p) hp hθ
  have hs : (T.phase σ).ScreenPair p θ e := by
    refine ⟨fun a => ?_,he.ortho⟩
    have hl := (T.phase σ).laws hp hθ
    have hm := he.mem a
    exact ⟨(hl.symm _ _).trans hm.1,(hl.symm _ _).trans hm.2⟩
  rw [hs.size hp hθ,Dispersive.Rays.size_screen he hp hθ hF]

/-- The derivative `∇_P F` in the two notations. -/
theorem nablaP_eq (F : SlotField k) : nablaP (T.phase σ) θ F p = (T.phase σ).nabla θ F p := rfl

end Lengths

/-! ### The bulk measure -/

section Measure
variable (T : TransportedDatum S) (σ : Sign) (θ : Sphere) (c : ℝ) {r r' : ℝ} {k : ℕ}

theorem box_measurable (r : ℝ) : MeasurableSet (Icc 0 r ×ˢ (univ : Set Space)) :=
  measurableSet_Icc.prod .univ

/-- The bulk measure is carried by the face. -/
theorem faceMeasure_ae : ∀ᵐ p ∂faceMeasure T σ θ c r,
    p.1 ∈ Icc 0 S ∧ p.1 ∈ Icc 0 r ∧ T.v σ p θ = c := by
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  have h₁ := ae_restrict_of_ae (s := Icc 0 r ×ˢ (univ : Set Space))
    (PhaseSlab.face_ae (T.phase σ) (mem_univ θ) (-c))
  filter_upwards [h₁,ae_restrict_mem (box_measurable r)] with p hp hr
  exact ⟨hp.1,hr.1,neg_injective hp.2⟩

/-- The bulk measure with the lapse extended by zero. -/
theorem faceMeasure_eq : faceMeasure T σ θ c r =
    ((PhaseSlab.face (T.phase σ) (-c) θ).restrict (Icc 0 r ×ˢ univ)).withDensity
      (lapseExt T.slab) := by
  refine withDensity_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [PhaseSlab.face_ae (T.phase σ) (mem_univ θ) (-c)] with p hp
  exact congrArg ENNReal.ofReal (indicator_of_mem
    (show p ∈ space (Time.Domain.closedInterval T.pos) Space from ⟨hp.1,mem_univ _⟩) _).symm

/-- Integration over the face is integration of `n dA_t` over the sections and then in time. -/
theorem lintegral_faceMeasure (hr : r ≤ S) {f : Event → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂faceMeasure T σ θ c r =
      ∫⁻ t in Icc 0 r, ∫⁻ x, ENNReal.ofReal (T.slab.n (t,x)) * f (t,x) ∂faceArea T σ θ c t := by
  have hm : Measurable fun p => lapseExt T.slab p * f p := (lapseExt_measurable T.slab).mul hf
  rw [faceMeasure_eq,lintegral_withDensity_eq_lintegral_mul _ (lapseExt_measurable T.slab) hf,
    ← lintegral_indicator (box_measurable r)]
  refine (PhaseSlab.lintegral_face (T.phase σ) (hm.indicator (box_measurable r)) (-c) θ).trans ?_
  have hb : ∀ t ∈ Icc 0 S, ∫⁻ x, (Icc 0 r ×ˢ univ).indicator
      (fun p => lapseExt T.slab p * f p) (t,x) ∂PhaseSlab.sectionArea (T.phase σ) t (-c) θ =
        (Icc 0 r).indicator (fun t => ∫⁻ x, ENNReal.ofReal (T.slab.n (t,x)) * f (t,x)
          ∂faceArea T σ θ c t) t := by
    intro t ht
    by_cases h : t ∈ Icc 0 r
    · rw [indicator_of_mem h]
      refine lintegral_congr fun x => ?_
      rw [indicator_of_mem (show (t,x) ∈ Icc 0 r ×ˢ univ from ⟨h,mem_univ _⟩)]
      exact congrArg (ENNReal.ofReal · * f (t,x)) (indicator_of_mem
        (show (t,x) ∈ space (Time.Domain.closedInterval T.pos) Space from ⟨ht,mem_univ _⟩) _)
    · rw [indicator_of_notMem h]
      refine (lintegral_congr fun x => indicator_of_notMem (fun hx => h hx.1) _).trans ?_
      exact lintegral_zero
  refine (setLIntegral_congr_fun measurableSet_Icc hb).trans ?_
  rw [setLIntegral_indicator measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc_right hr)]

theorem faceMeasure_mono (h : r ≤ r') : faceMeasure T σ θ c r ≤ faceMeasure T σ θ c r' := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [faceMeasure,faceMeasure,withDensity_apply _ hs,withDensity_apply _ hs]
  exact lintegral_mono' (Measure.restrict_mono le_rfl (Measure.restrict_mono_set _
    (prod_mono_left (Icc_subset_Icc_right h)))) le_rfl

/-- All time integrals vanish on the degenerate interval. -/
theorem faceMeasure_zero : faceMeasure T σ θ c 0 = 0 := by
  refine Measure.measure_univ_eq_zero.mp ?_
  rw [← lintegral_one,lintegral_faceMeasure T σ θ c T.pos.le measurable_const,Icc_self,
    Measure.restrict_singleton]
  simp

variable (F : SlotField k)

theorem bulkNorm_mono (q : ℝ≥0∞) (h : r ≤ r') :
    bulkNorm T σ θ c r q F ≤ bulkNorm T σ θ c r' q F :=
  eLpNorm_mono_measure _ (faceMeasure_mono T σ θ c h)

theorem rayNorm_mono (h : r ≤ r') : rayNorm T σ θ c r F ≤ rayNorm T σ θ c r' F :=
  iSup₂_mono fun _ _ => eLpNorm_mono_measure _ (Measure.restrict_mono_set _
    (Icc_subset_Icc_right h))

theorem faceEnergy_mono (h : r ≤ r') : faceEnergy T σ θ c r F ≤ faceEnergy T σ θ c r' F := by
  unfold faceEnergy
  gcongr <;> exact bulkNorm_mono T σ θ c _ _ h

theorem rows_mono (h : r ≤ r') : rayRow T σ θ c r ≤ rayRow T σ θ c r' ∧
    energyRow T σ θ c r ≤ energyRow T σ θ c r' ∧ shearRow T σ θ c r ≤ shearRow T σ θ c r' := by
  unfold rayRow energyRow shearRow
  refine ⟨?_,?_,?_⟩ <;> gcongr <;>
    first | exact rayNorm_mono T σ θ c _ h | exact faceEnergy_mono T σ θ c _ h |
      exact bulkNorm_mono T σ θ c _ _ h

/-- An empty face has no rays. -/
theorem rayNorm_empty (h : ∀ x : Space, T.v σ (0,x) θ ≠ c) : rayNorm T σ θ c r F = 0 := by
  refine le_antisymm (iSup₂_le fun γ hγ => ?_) bot_le
  exact absurd hγ.initial (h (γ 0))

end Measure

/-! ### Rays through the initial section -/

/-- The ray norm is the supremum over the points of the initial section, along the flow of `nN` from
time zero, which exists by `UniformDatum.exists_flow`. -/
theorem rayNorm_flow {T : TransportedDatum S} {σ : Sign} {θ : Sphere} {F G : Event → Space}
    (hF : PrefixFlow (Icc 0 S) (rayVelocity T σ θ) F G) (c : ℝ) {r : ℝ} (hr : r ≤ S) {k : ℕ}
    (H : SlotField k) :
    rayNorm T σ θ c r H = ⨆ (x : Space) (_ : T.v σ (0,x) θ = c),
      eLpNorm (fun t => (T.phase σ).size (t,F (t,x)) θ (H (t,F (t,x)))) 2
        (volume.restrict (Icc 0 r)) := by
  refine le_antisymm (iSup₂_le fun γ hγ => ?_) (iSup₂_le fun x hx => ?_)
  · refine le_iSup₂_of_le (γ 0) hγ.initial (le_of_eq (eLpNorm_congr_ae ?_))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [UniformDatum.ray_flow hF hγ ⟨ht.1,ht.2.trans hr⟩]
  · exact le_iSup₂_of_le (fun t => F (t,x)) (UniformDatum.flow_ray hF hx) le_rfl

/-! ### Prefix inputs -/

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {d : ℝ} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {z : Sizes}

/-- The broad bounds of prefix inputs, with the size `η` of the inputs. The comparison
`Λ⁻¹I ≤ g ≤ ΛI` of the definition gives the rays through `Inputs.uniformDatum`. -/
def Inputs.Broad (I : Inputs P D hs S d z) (K₀ h : ℝ) : Prop := BroadBounds I.transported K₀ h z.η

end Curvature.Strategy.Provisional
