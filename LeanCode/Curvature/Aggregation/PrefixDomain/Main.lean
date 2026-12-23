import Curvature.Aggregation.PrefixData.Angular.Main
import Curvature.Aggregation.PrefixDomain.FieldsFaces
import Curvature.Aggregation.PrefixDomain.FieldsSectors
import Curvature.Aggregation.PrefixDomain.FieldsSingle
import Curvature.Aggregation.PrefixDomain.FieldsWindow
import Curvature.Aggregation.PrefixDomain.Products
import Curvature.Aggregation.PrefixDomain.Transfer
import Curvature.Aggregation.PrefixSeparation.Separation
import Curvature.Aggregation.PreparedPrefix.Fields

/-!
# The signed preparation domain

**Lemma** `st:fd147-3:domain`. For full parameters with fitted angular witnesses and every bound
`B_q ≥ 1` of the exterior cutoff there are choices of the prepared fields with the assembly, the
restricted angular tests and the caps of the parameters. For every sufficiently small prefix each of
the two increasing branches gives a signed prefix of the datum, formed from the original cap, the
projection bases and the transported graphs, which is prepared for these choices. All constants are
fixed before the size threshold, the multipliers and the product. The requirements on single angles
and caps do not use separated pairs, see `requirements_without_pairs`.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

universe u

namespace Curvature.Aggregation.PrefixDomain

open Angular (Space Sphere)
open Initial.Annulus (Parameters)
open Optical.Lapse.FixedExterior (ExteriorCutoff)
open Optical.NormalData (Event Sign minus)
open PrefixAngular (Fitted recorded small_below small_both small_mono)
open PrefixData (CapRecord FullChoices Recorded prefix_separation slots)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- One constant `a` of the estimates of the prefix. It follows the full parameters, the area bound
`a₀` and any given number `m`, and it precedes the size threshold. -/
theorem exists_supplied (G : FullChoices.{u} p) {a₀ : ℝ} (h₀ : 0 ≤ a₀) (m : ℝ) :
    ∃ a : ℝ, 1 ≤ a ∧ m ≤ a ∧ G.toDomainChoices.Small.{u} fun X D => ∀ (σ : Sign)
      (Z : SignedPrefix G.choices.signed X.S X.record.q.η),
      X.IsSigned D.labels.toLabelCharts G.comparisons.spec.1.2.2.2.2.1 G.cap.system σ Z →
        Z.FaceInput G.comparisons.K (3/2) →
        Z.slopeSum ≤ ENNReal.ofReal (G.comparisons.K * X.record.q.η) →
        (∀ t ∈ Icc 0 X.S, ∀ (θ : Sphere) (v : ℝ),
          Z.area t v θ (tsupport G.χ₀) ≤ ENNReal.ofReal a₀) → Z.Supplied a := by
  obtain ⟨H,hH,h₁⟩ := PrefixData.exists_prefixRows.{u} G.toDomainChoices
  obtain ⟨b,hb,h₂⟩ := PrefixData.exists_cutConstant.{u} G.toDomainChoices G.one_le.1
  have hK := G.one_le.1
  have hm := le_max_right m 0
  refine ⟨2 * H + G.comparisons.K + b + a₀ + max m 0,by linarith,by linarith [le_max_left m 0],
    small_mono (small_both h₁ (small_both h₂ G.individual)) fun X D h σ Z hZ hF hS hA => ?_⟩
  obtain ⟨R,hE,E⟩ := h
  exact hZ.supplied hH (by linarith) (by linarith) h₀ (by linarith) R hF (hE _ _ σ Z hZ hF) hS
    (fun r θ v t ht => le_add_self.trans (E.weights r θ v t ht)) hA

/-- **Lemma** `st:fd147-3:domain`. The choices `E` of the prepared fields and the threshold in
`Small` follow the parameters `C` and the bound `B_q`. They precede the multipliers and the
product. -/
theorem prefix_domain (C : FullChoices.{u} p) (hC : Fitted.{u} C.toIndividualChoices) {Bq : ℝ}
    (hq : 1 ≤ Bq) (hcut : ExteriorCutoff (normalEnd C.R₀) Bq C.R₁ C.outerCutoff) :
    ∃ E : FieldChoices C.choices, E.optical.Bq = Bq ∧ E.optical.assembly = C.assembly ∧
      (∃ h : 0 < min C.tests.c C.cF, E.optical.tests = C.restricted.withAperture h) ∧
      E.optical.products.Kf = C.comparisons.K ∧
      C.toDomainChoices.Small.{u} fun X _ => ∀ σ : Sign,
        ∃ Z : SignedPrefix C.choices.signed X.S X.record.q.η,
          PrefixData.Base.Selects (C := C.choices) X σ Z ∧ IsPrepared E.prepared Z := by
  obtain ⟨K₀,hK₀,hf⟩ := exists_faces.{u} C
  obtain ⟨-,K₁,-,-,hx⟩ := PrefixData.exists_exterior.{u} C.toDomainChoices
  obtain ⟨⟨ηe,CE,hw⟩,-⟩ := hx (max K₀ K₁) (le_max_right _ _) Bq hq hcut
  obtain ⟨w,a₀,hw₀,ha₀,hW⟩ := exists_window.{u} C
  obtain ⟨a,ha,hm,hS⟩ := exists_supplied.{u} C (zero_le_one.trans ha₀)
    (max C.apertureTests.sym C.apertureTests.half)
  obtain ⟨D₀,hD₁,hD⟩ := exists_nullConstant C.comparisons.K C.comparisons.Ksh C.comparisons.A₀
    C.comparisons.prefactor C.one_le.2.2.1 C.one_le.2.2.2
  have h₁ := C.one_le.1
  have h₂ := C.comparisons.one_le_Ksh
  have h₃ := le_max_left 1 (√C.comparisons.K * C.comparisons.Ca)
  have h₄ := le_max_right C.apertureTests.shear 0
  let N : DomainNumbers C := {
    Ke := max K₀ K₁
    one_le_Ke := hK₀.trans (le_max_left _ _)
    Bq := Bq
    one_le_Bq := hq
    cutoff := hcut
    ηext := ηe
    CE := CE
    exterior := hw
    ηcap := 1
    ηcap_pos := one_pos
    ηbroad := 1
    ηbroad_pos := one_pos
    ℓ := 2 * w
    ℓ_pos := by linarith
    a := C.comparisons.K + 8 * max 1 (√C.comparisons.K * C.comparisons.Ca) + 2 * a + D₀ +
      C.comparisons.Ksh + max C.apertureTests.shear 0
    le_a := by linarith }
  have hN : N.Dominates a D₀ := ⟨by change _ ≤ C.comparisons.K + _ + _ + _ + _ + _; linarith,
    by change _ ≤ C.comparisons.K + _ + _ + _ + _ + _; linarith,
    by change _ ≤ C.comparisons.K + _ + _ + _ + _ + _; linarith,
    by change _ ≤ C.comparisons.K + _ + _ + _ + _ + _; linarith⟩
  have hT : C.apertureTests.shear ≤ N.a := by
    change _ ≤ C.comparisons.K + _ + _ + _ + _ + _
    linarith [le_max_left C.apertureTests.shear 0]
  have hrec := FullChoices.small_of_individual (C := C)
    ((recorded.{u} hC).combine C.comparisons.records.{u} fun X D κ h h' => h' h)
  refine ⟨N.fields,rfl,rfl,⟨_,rfl⟩,rfl,small_mono (small_both (exists_sectors C hC N)
    (small_both (hf N (le_max_left _ _)) (small_both (exists_single C N) (small_both (hW N)
      (small_both hS (small_both hrec (small_both (prefix_separation C)
        (small_below C.toDomainChoices N.optical.toOpticalChoices.η₀_spec.1)))))))) ?_⟩
  intro μ ε X D h σ
  obtain ⟨hE,hF,h₅,h₆,h₇,⟨hχ,h₈⟩,h₉,hη⟩ := h
  obtain ⟨Z,hZ,hI,hR⟩ := h₈ σ
  obtain ⟨h,E,hA,hB,hU⟩ := hE σ Z hZ
  obtain ⟨hs,hb,hl⟩ := h₅ σ Z hZ
  obtain ⟨I,ha₁⟩ := h₆ σ Z hZ
  obtain ⟨hc,-⟩ := (h₉ σ).2 Z hZ
  have hP : Z.Supplied a := h₇ σ Z hZ hI hl ha₁
  have e₁ : (fun q θ => slots ((D.uniform.buffer minus).innerShear C.χ₀ E.U q θ)) =
      fun q θ => slots (E.inner q θ) := funext fun q => funext fun θ => congrArg slots (hU q θ).1
  have e₂ : (fun q θ => slots ((D.uniform.buffer minus).restShear C.χ₀ E.U q θ)) =
      fun q θ => slots (E.rest q θ) := funext fun q => funext fun θ => congrArg slots (hU q θ).2
  have hR' (s : CapChoice Z) := hR E.U E.Z hB (s.transportCap Z.comparedAt (hc s)) rfl
  rw [e₁,e₂] at hR'
  exact ⟨Z,⟨_,D.uniform,D.labels.toLabelCharts,D.plane,hZ⟩,⟨{
    size := hη
    h := h
    sectors := E
    angular := hA
    faces := hF σ Z hZ hI
    single := hs
    lo := -w
    hi := w
    products := productField N I Z.comparedAt hχ hN hD₁ hD hP hI hs (by
      change w - -w ≤ 2 * w
      linarith) hb hl hc (fun s => hA.capIncrements s ((le_max_left _ _).trans hm)
        ((le_max_right _ _).trans hm)) hR' fun o => centres_le hA hT o }⟩⟩

end Curvature.Aggregation.PrefixDomain
