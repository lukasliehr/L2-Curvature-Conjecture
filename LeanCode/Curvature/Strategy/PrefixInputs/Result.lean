import Curvature.Strategy.PrefixInputs.Inputs
import Curvature.Strategy.PrefixInputs.Reflection

/-!
# Provisional and qualitative inputs on every prefix

Lemma `st:fd152-4:prefix-inputs`. For the fixed preparation there is `a > 0` such that a selected
datum with `η ≤ a`, exterior data on the same fields and a `C¹` path of `1 - n` in the sum norm has
on every prefix `[0,r]` the inputs with the unchanged sizes `(m,η,β)`, the normal records at all
`d₀ ∈ [d_*,1]` and the qualitative records. The charts of all prefixes are restrictions of one
family on `[0,S]`, which is jointly smooth through both caps and common for the branches `(+,ω)` and
`(-,-ω)`. The bounds of `st:a28-optical-prefix:tails` hold on `[0,S]`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (CutoffInput Parameters)
open NormalGraph (prefixConstant)
open Optical
open Optical.NormalData (Event Sign plus minus)
open Optical.NormalizedPhase (AngularBasis)
open Provisional

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

namespace Provisional
variable {S d Λ K : ℝ} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
    {z : Sizes} {I : Inputs P D hs S d z} {hc : Compared I.toFramed Λ}

/-- The two branches of inputs start from the same prepared seed. -/
theorem Inputs.reflected (I : Inputs P D hs S d z) : Reflected I.transported := fun x θ => by
  have h := I.capValues.reflection x (-θ)
  rw [neg_neg] at h
  change (1:ℝ) * I.transported.u plus (0,x,θ) = (-1:ℝ) * I.transported.u minus (0,x,-θ)
  rw [h,one_mul,neg_one_mul,neg_neg]

/-- **The conclusions of** `st:fd152-4:prefix-inputs` for inputs on `[0,S]` with a qualitative
record. The bounds hold for all times, signs and angles with one constant. On every prefix the
normal record holds at every `d₀` between the distortion bound and one, and the qualitative record
for this comparison has the charts of the whole interval. -/
structure PrefixConclusions (R : I.Qualitative hc) (K : ℝ) : Prop where
  one : 1 ≤ K
  bounds : TailBounds I.transported K
  charts : TailCharts R.toLabelCharts I.orientation K
  lifts : ∀ (σ : Sign) (θ : Sphere),
    Slab.Smooth (Icc 0 S) (fun p : ℝ × FaceLabels => (p.1,R.graph σ θ p.1 p.2)) ∧
      Slab.Smooth (Icc 0 S) fun p : ℝ × FaceLabels => (p.1,R.angular σ θ p.1 p.2)
  phases : ∀ t ∈ Icc 0 S, ∀ (x : Space) (θ : Sphere),
    I.transported.v plus (t,x) θ = I.transported.v minus (t,x) (-θ)
  bases : R.CommonBases
  reflected : ∀ (L : I.Qualitative hc) (θ : Sphere),
    (∀ i, (L.plane plus θ i : Space) = (L.plane minus (-θ) i : Space)) → ∀ t ∈ Icc 0 S,
      (∀ x, (L.graph plus θ t).symm x = (L.graph minus (-θ) t).symm x) ∧
        ∀ q, L.graph plus θ t q = L.graph minus (-θ) t q
  prefixes : ∀ d₀ ∈ Icc d 1, ∀ (r : ℝ) (hr : r ∈ Ioc 0 S),
    ∃ (N : NormalRecord (I.restrict hr) d₀) (R' : (I.restrict hr).Qualitative N.comparison),
      R'.plane = R.plane ∧ R'.round = R.round ∧ R'.graph = R.graph ∧ R'.angular = R.angular

/-- The spacetime lift of a smooth family of maps of the slices is smooth up to the caps. -/
theorem smooth_lift {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {J : Set ℝ} {f : ℝ × E → F} (hf : Slab.Smooth J f) :
    Slab.Smooth J fun p : ℝ × E => (p.1,f p) := fun z hz => by
  obtain ⟨U,g,hU,hzU,hg,he⟩ := hf z hz
  exact ⟨U,fun p => (p.1,g p),hU,hzU,contDiff_fst.contDiffOn.prodMk hg,
    he.mono fun p hp => Prod.ext rfl hp⟩

end Provisional

namespace Selected
open Provisional

/-- The exterior data with the comparison of the normal record. -/
def Datum.exterior {P : Choices p} {q : Numbers} (Y : Datum.{u} P q) {Λ : ℝ}
    (E : ExteriorData P.toPreparation Y.input Y.threshold Λ Y.geometry.transported) :
    ExteriorData P.toPreparation Y.input Y.threshold (prefixConstant q.d)
      Y.geometry.transported where
  one_le := Y.compared.one_le
  limit := E.limit
  lapse := E.lapse
  comparison t ht x v := Y.compared (t,x) ⟨ht,mem_univ x⟩ v
  initial := E.initial
  J := E.J
  a := E.a
  δ := E.δ
  a_nonneg := E.a_nonneg
  δ_nonneg := E.δ_nonneg
  summable := E.summable
  tendsto := E.tendsto
  zeroth := E.zeroth
  higher := E.higher

/-- **Lemma** `st:fd152-4:prefix-inputs`. For the fixed preparation there is `a ∈ (0,1]` such that
every selected datum with `η ≤ a`, exterior data on the same fields and `1 - n ∈ C¹([0,S];E)` in the
sum norm has inputs `Y.inputs` on `[0,S]` with the sizes `(m,η,β)`, and a qualitative record with
the conclusions above. The round bases of the angular charts can be prescribed. -/
theorem prefix_inputs (P : Choices p) : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
    ∀ {q : Numbers} (Y : Datum.{u} P q) (hη : q.η ≤ 1), q.η ≤ a → ∀ {Λ : ℝ}
      (E : ExteriorData P.toPreparation Y.input Y.threshold Λ Y.geometry.transported)
      (hw : Y.LapsePath) (round : ∀ (_ : Sign) (θ : Sphere), AngularBasis θ),
        ∃ (K : ℝ) (R : (Y.inputs hη E hw).Qualitative (Λ := prefixConstant q.d) Y.compared),
          R.round = round ∧ PrefixConclusions R K := by
  obtain ⟨a,ha,H⟩ := tails P.toPreparation one_pos
  refine ⟨a,ha.1,ha.2,fun {q} Y hη hq Λ E hw round => ?_⟩
  let I := Y.inputs hη E hw
  obtain ⟨K,hK,hB,hC⟩ := H Y.input Y.threshold (Y.size_le_η.trans hq) (Y.exterior E) I.orientation
  have hT : Reflected I.transported := I.reflected
  have hU : UniformDatum I.transported (prefixConstant q.d) := I.uniformDatum Y.compared
  obtain ⟨R,hR,hb,hc⟩ := exists_commonRecord (h := hU) hT hK hC round
  refine ⟨K,R,hR,hK,hB,hc,fun σ θ => ⟨?_,?_⟩,fun t ht x θ => hT.phase hU ht x θ,hb,
    fun L θ hL t ht => hT.graph hU θ L.toLabelCharts hL ht,fun d₀ hd r hr => ?_⟩
  · exact smooth_lift (hc.smooth σ θ).1.inverse_smooth
  · exact smooth_lift (hc.smooth σ θ).2.inverse_smooth
  · have N : NormalRecord (I.restrict hr) d₀ := Y.normalRecord_prefix hd.1 hr
    exact ⟨N,QualitativeRecord.cut ((I.restrict hr).uniformDatum N.comparison)
      (I.restrict_agree hr) R fun _ _ => rfl,rfl,rfl,rfl,rfl⟩

end Selected
end Curvature.Strategy
