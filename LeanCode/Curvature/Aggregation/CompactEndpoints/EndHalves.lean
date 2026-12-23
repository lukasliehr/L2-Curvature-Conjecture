import Curvature.Aggregation.AngularProducts.Consequences
import Curvature.Aggregation.CompactEndpoints.SliceArrays
import Curvature.Aggregation.CompactEstimates.MeasurePairing
import Curvature.Aggregation.CompactSpatial.Adjoint
import Curvature.Aggregation.CompactSpatial.Expansion

/-!
# The two halves of the endpoint amplitude

For the endpoint part of Lemma `st:fd140-2:compact-estimates`. For a prepared pair the section field
and `|f| ≤ K_f e` bound `Θf` and `αf` on every section in `L²(dA_t)` by `K_f² η e`, so their caps on
the slice are at most `2π K_f² η √Λ W(k)`. The amplitude `div_{g_t}(ff'W/h)` is the sum of
`H(ω,ω') = ⟨∇f,W⟩f'/h + T ff'` and `H(ω',ω)`, where `T = tr Θ/h + 2sΘ(V,V)/h² + 2s(1+s)α·V/h²`. The
pairing of the second summand is the conjugate of the one of `H` for the opposite order of the
centres. Hence `|𝔖B_t|` is at most the sum of the two pairings of `H`.
-/

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal NNReal Real Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open CompactEndpoints (cap_product sliceFace slope_cap tensor_cap value_borel value_cap)
open CompactEstimates (RowPairing realArray realArray_borel shearTensor shear_cylinder shear_length
  slopeTensor slope_cylinder turnTensor turn_cylinder turn_length)
open CompactNormal (single symbol_cylinder)
open CompactSpatial (currentRate opposite_angles traceDivergence traceDivergence_eq)
open FIO.Face (thetaLength turnLength)
open GeometricRows (rowSymbol)
open Initial.Differentiate (unit)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Canonical (domain sinSq sumN)
open Optical.NormalData (Event)
open PreparedPair

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {κ : ProductConstants}

namespace CompactEndpoints

section Halves

variable {J : Time.Domain} {D : NormalSlab J Space Space} (P : SpherePhase D)
    (f : Event → Sphere → ℝ)

/-- The half `⟨∇f,W⟩f'/h + T ff'` of the amplitude `div_{g_t}(ff'W/h)`, with the derivatives of `f`
and of the normal at the first angle. -/
def faceHalf (q : Event) (θ θ' : Sphere) : ℝ :=
  diff J (fun p => f p θ) q ((0:ℝ),sumN P q θ θ') / sinSq P q θ θ' * f q θ' +
    f q θ * currentRate P q θ θ' * f q θ'

variable {P f}

/-- The amplitude is the sum of its halves in the two orders. -/
theorem faceHalf_sum (hf : P.JointFunction f) {q : Event} {θ θ' : Sphere}
    (h₀ : q ∈ domain P θ θ') :
    traceDivergence P f f q θ θ' = faceHalf P f q θ θ' + faceHalf P f q θ' θ := by
  obtain ⟨-,h₁,-,h₂⟩ := opposite_angles P (p := q) h₀.1.1 θ θ'
  rw [traceDivergence_eq hf hf h₀,faceHalf,faceHalf,h₁,h₂]
  ring

end Halves

end CompactEndpoints

open CompactEndpoints

namespace PairDatum

variable (d : PairDatum C κ) {t : ℝ}

/-! ### The slots of the normal derivatives -/

/-- `‖Θf‖_{L²(P)}` and `‖αf‖_{L²(P)}` are at most `K_f² η e` on every section `P` of a slice. -/
theorem section_slots (ht : t ∈ Icc 0 d.S) (z : ℝ) (θ : Sphere) :
    eLpNorm (fun x => Canonical.len d.X.charted.slab (t,x) (shearTensor d.X.charted d.f (t,x) θ)) 2
      (d.X.charted.area t z θ) ≤ ENNReal.ofReal (d.e * (κ.Kf ^ 2 * d.η)) ∧
    eLpNorm (fun x => Canonical.len d.X.charted.slab (t,x) (turnTensor d.X.charted d.f (t,x) θ)) 2
      (d.X.charted.area t z θ) ≤ ENNReal.ofReal (d.e * (κ.Kf ^ 2 * d.η)) := by
  have h₀ : 0 ≤ κ.Kf * d.e := mul_nonneg (zero_le_one.trans κ.one_le_Kf) d.sizes.2.2.1.le
  have h₁ := d.field.single.sections t ht z θ
  have key {F g : Space → ℝ} (hF : ∀ x, F x = |d.f (t,x) θ| * g x) (hg₀ : ∀ x, 0 ≤ g x)
      (hg : eLpNorm g 2 (d.X.charted.area t z θ) ≤ ENNReal.ofReal (κ.Kf * d.η)) :
      eLpNorm F 2 (d.X.charted.area t z θ) ≤ ENNReal.ofReal (d.e * (κ.Kf ^ 2 * d.η)) := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := κ.Kf * d.e) (g := g)
      (.of_forall fun x => ?_) 2).trans ?_
    · rw [hF,norm_mul,Real.norm_of_nonneg (abs_nonneg _)]
      exact mul_le_mul_of_nonneg_right (d.field.bounded d.pair.r (t,x) ht θ) (norm_nonneg _)
    · refine (mul_le_mul' le_rfl hg).trans_eq ?_
      rw [← ENNReal.ofReal_mul h₀]
      congr 1
      ring
  constructor
  · refine key (g := fun x => PrefixData.screenTurnLength d.X.phase θ (t,x)) (fun x => ?_)
      (fun x => PhaseSlab.size_nonneg _ _) (le_self_add.trans h₁)
    rw [shear_length (q := (t,x)) ht]
    refine congrArg (|d.f (t,x) θ| * ·) ?_
    exact (d.X.theta_length (q := (t,x)) ht θ).1.trans
      (d.X.turn_lengths θ (q := (t,x)) ht).1.symm
  · refine key (g := fun x => PrefixData.normalTurnLength d.X.phase θ (t,x)) (fun x => ?_)
      (fun x => Real.sqrt_nonneg _) (le_add_self.trans h₁)
    rw [turn_length (q := (t,x)) ht]
    refine congrArg (|d.f (t,x) θ| * ·) ?_
    exact Canonical.len_lower (D := d.X.charted.slab) (p := (t,x)) ht _

/-- The products of the caps of `∇f`, `Θf` and `αf` with the caps of `f'` on the two end slices. -/
theorem end_products (ht : t ∈ ({0,d.S} : Set ℝ)) (k l : ℕ) :
    ∫⁻ q, ‖d.record.A 0 d.record.frame 1 k
        (realArray d.record.frame (slopeTensor d.X.charted d.f)) q‖ₑ *
      ‖d.record.A 1 d.record.frame 1 l (fun q θ => single (d.f q θ)) q‖ₑ ∂sliceFace d.X.charted t ≤
        ENNReal.ofReal (d.record.D k * d.record.D l * d.record.E *
          (2 * π * κ.Kb * √d.Λ * κ.Kb)) ∧
    ∫⁻ q, ‖d.record.A 0 d.record.frame 1 k
        (realArray d.record.frame (shearTensor d.X.charted d.f)) q‖ₑ *
      ‖d.record.A 1 d.record.frame 1 l (fun q θ => single (d.f q θ)) q‖ₑ ∂sliceFace d.X.charted t ≤
        ENNReal.ofReal (d.record.D k * d.record.D l * d.record.E *
          (2 * π * (κ.Kf ^ 2 * d.η) * √d.Λ * κ.Kb)) ∧
    ∫⁻ q, ‖d.record.A 0 d.record.frame 1 k
        (realArray d.record.frame (turnTensor d.X.charted d.f)) q‖ₑ *
      ‖d.record.A 1 d.record.frame 1 l (fun q θ => single (d.f q θ)) q‖ₑ ∂sliceFace d.X.charted t ≤
        ENNReal.ofReal (d.record.D k * d.record.D l * d.record.E *
          (2 * π * (κ.Kf ^ 2 * d.η) * √d.Λ * κ.Kb)) := by
  have ht' := CompactNormal.end_time d.X.charted ht
  have hf := symbol_cylinder d.record.toGeometryPair
  have hb := zero_le_one.trans κ.toNormalConstants.one_le_Kb
  have hη : 0 ≤ κ.Kf ^ 2 * d.η := mul_nonneg (sq_nonneg _) d.spec.1.2.2.1.le
  have h' := fun l => value_cap d.record 1 l ht
  refine ⟨?_,?_,?_⟩
  · exact cap_product d.record.toGeometryPair d.record.frame ht'
      (realArray_borel _ (slope_cylinder hf)) (value_borel d.record) (by positivity)
        (fun k => slope_cap d.record 0 k ht') h' k l
  · exact cap_product d.record.toGeometryPair d.record.frame ht'
      (realArray_borel _ (shear_cylinder hf)) (value_borel d.record) (by positivity)
        (fun k => tensor_cap d.record.toGeometryPair d.record.frame ht' 0 k (shear_cylinder hf) hη
          fun z θ _ => (d.section_slots ht' z θ).1) h' k l
  · exact cap_product d.record.toGeometryPair d.record.frame ht'
      (realArray_borel _ (turn_cylinder hf)) (value_borel d.record) (by positivity)
        (fun k => tensor_cap d.record.toGeometryPair d.record.frame ht' 0 k (turn_cylinder hf) hη
          fun z θ _ => (d.section_slots ht' z θ).2) h' k l

/-! ### The two orders -/

/-- `|𝔖B_t|` is at most the sum of the pairings of the first half for the two orders. -/
theorem end_orders (ht : t ∈ Icc 0 d.S) {R R' : ℝ}
    (h : RowPairing d.record.toGeometryPair (sliceFace d.X.charted t) (faceHalf d.phase d.f) R)
    (h' : ‖d.swap.It t (rowSymbol (faceHalf d.phase d.f))‖ ≤ R') :
    |d.sym fun d => d.Bt d.f d.f t| ≤ R + R' := by
  obtain ⟨-,⟨-,hc⟩,-,hs⟩ := d.spatial_current
  haveI := (d.physical.2 t ht).1
  have hμ := (d.physical.2 t ht).2
  let B := rowSymbol (faceHalf d.phase d.f)
  have e (q : Event) (hq : q.1 ∈ Icc 0 d.S) (z : Space × Space) (hz : z ∈ d.caps) :
      rowSymbol (traceDivergence d.phase d.f d.f) q z = B q z + conj (B q z.swap) := by
    have h₁ := faceHalf_sum d.row_scalars.1 (d.row_domain hq hz).1
    change _ = rowSymbol _ q z + conj (rowSymbol _ q z.swap)
    simp only [rowSymbol,Complex.conj_ofReal,← Complex.ofReal_add]
    rw [h₁,add_div,Prod.fst_swap,Prod.snd_swap,mul_comm ‖z.2‖]
  have a₁ : d.Admissible (PairChoice.timeFace d.X t) B :=
    admissible_iff.mpr (CapInputs.pairing_prod hμ h.1).1
  have a₂ : d.Admissible (PairChoice.timeFace d.X t) fun q z => conj (B q z.swap) :=
    ((It_eq.1.mpr (hc.slice t ht)).add (a₁.smul (-1))).congr hμ fun q hq z hz => by
      rw [e q hq z hz]
      ring
  have h₁ : d.It t (rowSymbol (traceDivergence d.phase d.f d.f)) =
      d.It t B + d.It t fun q z => conj (B q z.swap) :=
    (It_congr fun x z hz => e (t,x) ht z hz).trans (It_add ht a₁ a₂)
  have h₂ : ‖d.It t fun q z => conj (B q z.swap)‖ ≤ R' := by
    refine Eq.trans_le ?_ h'
    rw [It_swap,RCLike.norm_conj]
  rw [hs t ht,abs_neg]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [h₁]
  exact (norm_add_le _ _).trans (add_le_add h.2 h₂)

end PairDatum
end Curvature.Aggregation
