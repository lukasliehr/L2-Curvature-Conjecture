import Curvature.Strategy.Provisional.Bootstrap.Continuation

/-!
# The broad rows on the entire selected interval

Lemma `st:fd152-4:bootstrap`. For the fixed preparation, `d₀ ∈ (0,1]`, `K₀ ≥ 1` and the witnesses of
the angular cap bounds there are thresholds `h₀,a₀` and constants `C_br ≥ C_s ≥ K_sh ≥ K_f ≥ 1`. For
a selected datum with `d_* ≤ d₀`, `η ≤ a₀`, exterior data on the same fields, a `C¹` path of `1-n`
in the sum norm and `4C_brη ≤ h ≤ h₀` the three running rows are finite, nondecreasing, continuous
and at most `C_brη` on `[0,S]`. On every positive prefix the graph labels have the parallel frame at
`K_f`, the hypotheses of the sharp prefix at `(K_sh,h,η)` and all sharp estimates at `C_s`.
-/

open Filter Function MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy

open Angular (Space Sphere)
open Initial.Annulus (CutoffInput Parameters)
open NormalGraph (prefixConstant)
open Optical
open Optical.FixedFace.Traces (Primitive)
open Optical.NormalData (Event Sign)
open Optical.NormalizedPhase (AngularBasis)
open Provisional

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {d₀ h : ℝ}

namespace Selected

variable {P : Choices p} {q : Numbers}

/-- **The conclusions of** `st:fd152-4:bootstrap` for a selected datum with exterior data and a `C¹`
path of the lapse. The first three fields are the conclusions of `st:fd152-4:cap-size` and
`st:fd152-4:prefix-inputs`. The field `inputs` contains the normal record at `d₀` on every positive
prefix and the single Borel source majorant. The last field holds on every positive prefix for
every normal record at `d₀` and every qualitative record, in particular for the given graph
labels. -/
structure BootstrapConclusions (k : BootstrapConstants d₀) (h : ℝ) (Y : Datum.{u} P q)
    (hη : q.η ≤ 1) {Λ : ℝ}
    (E : ExteriorData P.toPreparation Y.input Y.threshold Λ Y.geometry.transported)
    (hw : Y.LapsePath) (round : ∀ (_ : Sign) (θ : Sphere), AngularBasis θ) : Prop where
  cap_size : Y.input.d.η.toReal ≤ 2 * weight Y.D ∧ 2 * weight Y.D ≤ q.ε ∧
    q.ε ≤ q.m ∧ q.m ≤ q.η
  cap_buffer : 2 * q.CI ≤ q.Cprep → q.CI * Y.input.d.η.toReal ≤ q.ε
  inputs : ∃ (K : ℝ) (R : (Y.inputs hη E hw).Qualitative (Λ := prefixConstant q.d) Y.compared),
    R.round = round ∧ PrefixConclusions R K
  rows : ∀ i, Monotone ((Y.inputs hη E hw).runningRow i) ∧
    ContinuousOn ((Y.inputs hη E hw).runningRow i) (Icc 0 Y.S) ∧
      ∀ r ∈ Icc 0 Y.S, (Y.inputs hη E hw).runningRow i r < ⊤ ∧
        (Y.inputs hη E hw).runningRow i r ≤ ENNReal.ofReal (k.broad * q.η)
  prefixes : ∀ (r : ℝ) (hr : r ∈ Ioc 0 Y.S)
    (N : NormalRecord ((Y.inputs hη E hw).restrict hr) d₀)
    (R : ((Y.inputs hη E hw).restrict hr).Qualitative N.comparison),
      PrefixBootstrap k h ((Y.inputs hη E hw).restrict hr) N R

/-- **Lemma** `st:fd152-4:bootstrap`. Fix the preparation, `d₀ ∈ (0,1]`, `K₀ ≥ 1` and witnesses
`ε_A,C_A'` of the angular cap bounds. There are constants `C_br ≥ C_s ≥ K_sh ≥ K_f ≥ 1` and
thresholds `h₀,a₀ > 0`, chosen before the datum, such that every selected datum with `d_* ≤ d₀`,
with exterior data on the same fields and with `1-n ∈ C¹([0,S];E)` has the conclusions above for
all `0 < h ≤ h₀` with `η ≤ a₀` and `4C_brη ≤ h`. The hypothesis `η ≤ 1` of the inputs follows from
`η ≤ a₀`. The round bases of the angular charts can be prescribed. -/
theorem broad_rows_bootstrap (P : Choices p) {K₀ εA CA : ℝ} (hd : d₀ ∈ Ioc (0:ℝ) 1) (hK₀ : 1 ≤ K₀)
    (hA : AngularWitness P.toPreparation εA CA) :
    ∃ k : BootstrapConstants d₀, ∀ {q : Numbers} (Y : Datum.{u} P q) (hη : q.η ≤ 1), q.d ≤ d₀ →
      ∀ {Λ : ℝ} (E : ExteriorData P.toPreparation Y.input Y.threshold Λ Y.geometry.transported)
        (hw : Y.LapsePath) (round : ∀ (_ : Sign) (θ : Sphere), AngularBasis θ) {h : ℝ},
          0 < h → h ≤ k.size → q.η ≤ k.threshold → 4 * k.broad * q.η ≤ h →
            BootstrapConclusions k h Y hη E hw round := by
  obtain ⟨a,ha,-,HP⟩ := prefix_inputs.{u} P
  obtain ⟨k,hka,hk⟩ := exists_bootstrapConstants P hd hK₀ hA ha
  refine ⟨k,fun {q} Y hη hq Λ E hw round h hh hsize hηk hbr => ?_⟩
  obtain ⟨K,R,hR,hP⟩ := HP Y hη (hηk.trans hka) E hw round
  obtain ⟨hrows,hprefix⟩ := hk.continuation (I := Y.inputs hη E hw) Y.compared hP.bounds
    (fun r hr => by
      obtain ⟨N,R',-⟩ := hP.prefixes d₀ ⟨hq,hd.2⟩ r hr
      exact ⟨N,⟨R'⟩⟩) hh hsize hηk hbr
  exact ⟨Y.cap_size,Y.cap_buffer,⟨K,R,hR,hP⟩,hrows,hprefix⟩

/-! ### Given versions of the inputs -/

/-- Inputs with the geometry of the datum are `Y.inputs`, since all other fields are proofs. -/
theorem Datum.inputs_eq (Y : Datum.{u} P q) (hη : q.η ≤ 1) {Λ : ℝ}
    (E : ExteriorData P.toPreparation Y.input Y.threshold Λ Y.geometry.transported)
    (hw : Y.LapsePath) (I : Inputs P Y.input Y.threshold Y.S q.d (q.sizes hη))
    (hI : I.toGeometry = Y.geometry) : I = Y.inputs hη E hw := by
  obtain ⟨⟨G,_⟩,_⟩ := I
  subst hI
  rfl

namespace BootstrapConclusions

variable {k : BootstrapConstants d₀} {Y : Datum.{u} P q} {hη : q.η ≤ 1} {Λ : ℝ}
    {E : ExteriorData P.toPreparation Y.input Y.threshold Λ Y.geometry.transported}
    {hw : Y.LapsePath} {round : ∀ (_ : Sign) (θ : Sphere), AngularBasis θ}
    (H : BootstrapConclusions k h Y hη E hw round)
    (I : Inputs P Y.input Y.threshold Y.S q.d (q.sizes hη)) (hI : I.toGeometry = Y.geometry)
include H hI

/-- The rows of any version of the inputs on the fields of the datum. -/
theorem rows_of (i : Fin 3) : ContinuousOn (I.runningRow i) (Icc 0 Y.S) ∧
    ∀ r ∈ Icc 0 Y.S, I.runningRow i r ≤ ENNReal.ofReal (k.broad * q.η) := by
  obtain rfl := Y.inputs_eq hη E hw I hI
  exact ⟨(H.rows i).2.1,fun r hr => ((H.rows i).2.2 r hr).2⟩

/-- The qualitative conclusions for any version of the inputs on the fields of the datum. -/
theorem inputs_of : ∃ (hc : Compared I.toFramed (prefixConstant q.d)) (K : ℝ)
    (R : I.Qualitative hc), R.round = round ∧ PrefixConclusions R K := by
  obtain rfl := Y.inputs_eq hη E hw I hI
  exact ⟨Y.compared,H.inputs⟩

/-- The outputs on every positive prefix for any version of the inputs on the fields of the
datum. -/
theorem prefixes_of {r : ℝ} (hr : r ∈ Ioc 0 Y.S) (N : NormalRecord (I.restrict hr) d₀)
    (R : (I.restrict hr).Qualitative N.comparison) :
    PrefixBootstrap k h (I.restrict hr) N R := by
  obtain rfl := Y.inputs_eq hη E hw I hI
  exact H.prefixes r hr N R

end BootstrapConclusions
end Selected

/-! ### The primitives of a face record -/

namespace Provisional

variable {S d : ℝ} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
    {z : Sizes} {I : Inputs P D hs S d z}

/-- The primitive data of `nρ` in the graph labels of a face record are primitive data of its
source. -/
theorem FaceRecords.source_primitive {k : RecordConstants} (F : FaceRecords k I) {B : ℝ≥0∞}
    (H : ∀ (σ : Sign) (θ : Sphere) (v : ℝ),
      ∃ Q : Primitive S (F.labels.toPrefixLabels.source σ θ v), Q.size ≤ B)
    (σ : Sign) (θ : Sphere) (v : ℝ) : ∃ Q : Primitive S (F.source σ θ v), Q.size ≤ B := by
  obtain ⟨Q,hQ⟩ := H σ θ v
  exact ⟨Q.congr fun y hy => (F.source_eq σ θ v ⟨Ioo_subset_Icc_self hy.1,mem_univ _⟩).symm,hQ⟩

end Provisional
end Curvature.Strategy
