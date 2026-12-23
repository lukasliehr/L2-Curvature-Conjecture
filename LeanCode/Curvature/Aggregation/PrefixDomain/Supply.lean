import Curvature.Aggregation.AngularProducts.Field
import Curvature.Aggregation.PrefixHeat.CutEstimates
import Curvature.Aggregation.SpectralSum.Gradients

/-!
# The estimates of a signed prefix behind the individual caps

For Lemma `st:fd147-3:domain`. The caps of all scales use the same finitely many estimates of the
prefix with one constant `a`. These are the cut source estimates, the ordinary face data, the
pointwise bound of `τ`, the section bounds of `∇f_r`, the own norms of the geometric fields, the
lapse row, the norms `L²(dt)` of `χ,d,ζ,k₁` on every ray and the area of the support of `χ₀`. The
squares of `d_Pf` and `Nf` add up to the one of the full spatial gradient, and the bounds on the
sections pass to the faces by integration in time, since `S ≤ 1`.
-/

open MeasureTheory Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation

open Angular (Space Sphere)
open CapInputs (CapField ChartedSlab)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (ordinaryLength)
open Optical.NormalData (Event)
open TransportCap (Plane)

namespace CapInputs.ChartedSlab

variable {S Kg : ℝ} (G : ChartedSlab S Kg) {q : Event}

/-- `|d_Pf|² + (Nf)² = |∇f|²`. -/
theorem slope_parts (hq : q.1 ∈ Icc 0 S) (θ : Sphere) {f : Event → ℝ}
    (hf : SmoothFunction (Time.Domain.closedInterval G.pos) Space f) :
    G.gradP θ f q ^ 2 + G.normalD θ f q ^ 2 = G.gradient f q ^ 2 := by
  obtain ⟨b,hb⟩ := Buffer.exists_adapted (p := q) hq G.phase θ
  have h := hb.gradient_sq hq hf
  rw [G.size_gradP hq] at h
  exact h.symm

/-- The screen part and the normal part of a gradient are at most the full gradient. -/
theorem slope_le (hq : q.1 ∈ Icc 0 S) (θ : Sphere) {f : Event → ℝ}
    (hf : SmoothFunction (Time.Domain.closedInterval G.pos) Space f) :
    |G.gradP θ f q| ≤ |G.gradient f q| ∧ |G.normalD θ f q| ≤ |G.gradient f q| := by
  have h := G.slope_parts hq θ hf
  exact ⟨sq_le_sq.mp (by nlinarith [sq_nonneg (G.normalD θ f q)]),
    sq_le_sq.mp (by nlinarith [sq_nonneg (G.gradP θ f q)])⟩

/-- Almost every point of a face lies on the slab. -/
theorem face_ae (v : ℝ) (θ : Sphere) : ∀ᵐ q ∂G.face v θ, q.1 ∈ Icc 0 S :=
  (PhaseSlab.face_ae G.phase (mem_univ θ) v).mono fun _ hq => hq.1

/-- The norms on a face depend only on the values on the slab. -/
theorem face_mono {W W' : Type*} [NormedAddCommGroup W] [NormedAddCommGroup W'] {F : Event → W}
    {F' : Event → W'} (θ : Sphere) (h : ∀ q : Event, q.1 ∈ Icc 0 S → ‖F q‖ ≤ ‖F' q‖) (v : ℝ)
    (d : ℝ≥0∞) : eLpNorm F d (G.face v θ) ≤ eLpNorm F' d (G.face v θ) :=
  eLpNorm_mono_ae ((G.face_ae v θ).mono h)

/-- A bound on all sections holds on every face, since `S ≤ 1`. -/
theorem face_of_sections {F : Event → ℝ} (hF : ContinuousOn F (Icc 0 S ×ˢ univ)) {c : ℝ≥0∞}
    (θ : Sphere) (h : ∀ t ∈ Icc 0 S, ∀ v, eLpNorm (fun x => F (t,x)) 2 (G.area t v θ) ≤ c)
    (v : ℝ) : eLpNorm F 2 (G.face v θ) ≤ c := by
  have h₁ := PhaseSlab.OpticalSlab.ownNorm_le_secNorm (Q := G.toOpticalSlab) (p := 2) (θ := θ)
    (F := fun q => ‖F q‖ₑ) G.height_le two_ne_zero ENNReal.ofNat_ne_top
    (continuousOn_iff_continuous_restrict.mp hF).measurable.enorm
  have h₂ : G.toOpticalSlab.secNorm 2 θ (fun q => ‖F q‖ₑ) ≤ c :=
    iSup₂_le fun t ht => iSup_le fun v => (eLpNorm_enorm _).trans_le (h t ht v)
  exact (eLpNorm_enorm F).symm.trans_le ((le_iSup (fun v => eLpNorm (fun q => ‖F q‖ₑ) 2
    (PhaseSlab.face G.phase v θ)) v).trans (h₁.trans h₂))

end CapInputs.ChartedSlab

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {S η : ℝ}

/-- The symbols `f_r` are smooth on the closed slab at every angle. -/
theorem SignedPrefix.symbol_smooth (Z : SignedPrefix C S η) (r : ℕ) (θ : Sphere) :
    SmoothFunction (Time.Domain.closedInterval Z.datum.pos) Space fun q => Z.f r q θ :=
  PhaseSlab.joint_slab (CapInputs.traceAmplitude_joint Z.phase r
    (C.smooth.comp contDiff_snd).contDiffOn) (mem_univ θ)

/-- The estimates of a signed prefix which enter the caps, with one constant `a`. -/
structure SignedPrefix.Supplied (Z : SignedPrefix C S η) (a : ℝ) : Prop where
  /-- The displays of the cut source, and the ordinary face data at the affine radius `3/2`. -/
  cut : Z.CutEstimates a
  face : Z.FaceInput a (3/2)
  trace : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ, |Z.tau q θ| ≤ a * η
  /-- The full spatial gradient of the symbols on every section. -/
  gradient : ∀ (r : ℕ) (θ : Sphere) (v : ℝ), ∀ t ∈ Icc 0 S,
    eLpNorm (fun x => Z.charted.gradient (fun q => Z.f r q θ) (t,x)) 2 (Z.area t v θ) ≤
      ENNReal.ofReal (a * Z.e r)
  /-- The own norms of `τ,χ,d,ζ,∇_NN,k,k₁`. -/
  own : ∀ F : CapField, ∀ d ∈ ({2,4,6} : Set ℝ≥0∞),
    Z.charted.own univ d (Z.charted.size F) ≤ ENNReal.ofReal (a * η)
  /-- The lapse row. -/
  slopes : Z.slopeSum ≤ ENNReal.ofReal (a * η)
  /-- The norms `L²(dt)` on every ray of a transported chart. -/
  rays : ∀ F ∈ ({.chi,.d,.zeta,.k₁} : Set CapField), ∀ (θ : Sphere) (z : ℝ × Plane),
    eLpNorm (fun t => Z.charted.size F (t,(Z.charts.chart θ).x t z) θ) 2
      (volume.restrict (Icc 0 S)) ≤ ENNReal.ofReal (a * η)
  /-- The area of the support of the cutoff on every section. -/
  area : ∀ t ∈ Icc 0 S, ∀ (θ : Sphere) (v : ℝ),
    Z.area t v θ (tsupport C.χ₀) ≤ ENNReal.ofReal a

namespace SignedPrefix.Supplied

variable {Z : SignedPrefix C S η} {a : ℝ} (h : Z.Supplied a)
include h

theorem one_le : 1 ≤ a := h.face.one_le

/-- `|f_r| ≤ ae_r` on the slab. -/
theorem value (r : ℕ) {q : Event} (hq : q.1 ∈ Icc 0 S) (θ : Sphere) :
    |Z.f r q θ| ≤ a * Z.e r :=
  (PrefixHeat.symbol_value r hq θ).2 (h.trace q hq θ)

/-- The section bound of the symbol, from the cut source estimates. -/
theorem section_le (r : ℕ) (θ : Sphere) (v : ℝ) {t : ℝ} (ht : t ∈ Icc 0 S) :
    eLpNorm (fun x => Z.f r (t,x) θ) 2 (Z.area t v θ) ≤ ENNReal.ofReal (a * Z.e r) := by
  refine le_trans ?_ (h.cut.value r v θ)
  refine le_trans ?_ (le_self_add.trans' le_add_self)
  exact le_iSup₂ (f := fun t (_ : t ∈ Icc 0 S) =>
    eLpNorm (fun x => Z.f r (t,x) θ) 2 (Z.area t v θ)) t ht

end SignedPrefix.Supplied
end Curvature.Aggregation
