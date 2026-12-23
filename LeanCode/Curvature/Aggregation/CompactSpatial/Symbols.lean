import Curvature.Aggregation.CompactSpatial.SumAdjoint
import Curvature.Aggregation.OrientedGram.PairFlux

/-!
# The symbols of the spatial current

For Lemma `st:fd140-2:compact-adjoint`. For a family `R` of scalars of two angles which is smooth in
the point and vanishes off a compact cylinder, the symbols `i(λa-λ'a')R/(λλ'q)`, `Div₄(RW/h)/(λλ')`
and `div_{g_t}(RW/h)/(λλ')` are jointly continuous on the closed slab times two closed annular caps
on which `h > 0`. So they are integrable against the Gram weights. The spatial adjoint for each pair
of frequencies and Fubini's theorem give the identities of the pairings on the slab and on every
slice. The scalars `𝒮 = Yf'+fY'` and `ff'` are such families.
-/

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff Manifold Topology
noncomputable section

namespace Curvature.Aggregation.CompactSpatial

open Angular (Space Sphere)
open CapInputs (pairDensity pairWeight pairing)
open GeometricRows (PairContinuous PairField angles_continuous field_N field_N' field_U field_V
  field_q field_s field_sinSq field_slice inverse_q inverse_sinSq pairDomain pairDomain_subset
  pair_congr rowSymbol rowSymbol_pair trace_continuous)
open Initial.Differentiate (unit)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Canonical
open Optical.NormalData (Event)
open Optical.PhaseSlab (sliceVolume slabVolume)
open OrientedGram (CapWeights PairSymbol capPairs density_weight derivative_off oscillation
  unit_continuousOn)
open PreparedPair (nullSlope slopeSum)
open Slab (side)

section Families

variable {J : Time.Domain} {D : NormalSlab J Space Space} (P : SpherePhase D)

/-! ### The families of scalars -/

section Scalars

variable {P} {F G : Event → Sphere → ℝ} (hF : P.JointFunction F) (hG : P.JointFunction G)
include hF

/-- `Y = LF+d F` is jointly smooth. -/
theorem joint_nullSlope : P.JointFunction (nullSlope P F) := fun χ hχ ψ hψ =>
  (Dispersive.Rays.joint_diff hF Dispersive.Rays.joint_L χ hχ ψ hψ).add
    ((Dispersive.Rays.joint_d χ hχ ψ hψ).mul (hF χ hχ ψ hψ))

include hG

theorem field_product : PairField J fun q θ θ' => F q θ * G q θ' :=
  (PairField.left hF).smul (.right hG)

/-- `𝒮 = YG'+FY'` is a smooth family. -/
theorem field_slopeSum : PairField J (slopeSum P F G) := by
  have h₁ := field_product (joint_nullSlope hF) hG
  have h₂ := field_product hF (joint_nullSlope hG)
  refine (h₁.sub (h₂.linear (-ContinuousLinearMap.id ℝ ℝ))).congr fun q _ θ θ' => ?_
  exact (sub_neg_eq_add _ _).symm

end Scalars

/-! ### The divergences -/

variable (R : Event → Sphere → Sphere → ℝ)

/-- `Div₄(RW/h)` for a family `R` of scalars of two angles. -/
def bulkDivergence (q : Event) (θ θ' : Sphere) : ℝ :=
  div4 D (fun p => (R p θ θ' / sinSq P p θ θ') • sumN P p θ θ') q

/-- `div_{g_t}(RW/h)` for a family `R` of scalars of two angles. -/
def faceDivergence (q : Event) (θ θ' : Sphere) : ℝ :=
  sliceDiv D (fun p => (R p θ θ' / sinSq P p θ θ') • sumN P p θ θ') q

/-- `T` and the same expression in the opposite order are continuous where `h > 0`. -/
theorem rate_continuous : PairContinuous P (currentRate P) ∧
    PairContinuous P fun q θ θ' => currentRate P q θ' θ := by
  have hA := pairDomain_subset P
  obtain ⟨t₁,t₂,a₁,a₂⟩ := angles_continuous P hA
  have hi := inverse_sinSq P
  have hs := (field_s P).value.mono hA
  have hg := (field_slice (D := D)).value.mono hA
  have hU := (field_U P).value.mono hA
  have hV := (field_V P).value.mono hA
  constructor
  · refine ContinuousOn.congr ((((trace_continuous (D := D) hA t₁).mul hi).add
      (((continuousOn_const (c := (2:ℝ))).mul hs |>.mul
        ((t₁.clm_apply hV).clm_apply hV)).mul (hi.pow 2))).add
      ((((continuousOn_const (c := (2:ℝ))).mul hs).mul ((continuousOn_const (c := (1:ℝ))).add hs)
        |>.mul ((hg.clm_apply a₁).clm_apply hV)).mul (hi.pow 2))) fun w _ => ?_
    simp only [currentRate,div_eq_mul_inv,Pi.add_apply,Pi.mul_apply,Pi.pow_apply,inv_pow]
  · refine ContinuousOn.congr ((((trace_continuous (D := D) hA t₂).mul hi).add
      (((continuousOn_const (c := (2:ℝ))).mul hs |>.mul
        ((t₂.clm_apply hU).clm_apply hU)).mul (hi.pow 2))).add
      ((((continuousOn_const (c := (2:ℝ))).mul hs).mul ((continuousOn_const (c := (1:ℝ))).add hs)
        |>.mul ((hg.clm_apply a₂).clm_apply hU)).mul (hi.pow 2))) fun w hw => ?_
    obtain ⟨b₁,b₂,b₃,-⟩ := opposite_angles P (p := w.1) (hA hw).1.1 w.2.1 w.2.2
    simp only [currentRate,div_eq_mul_inv,Pi.add_apply,Pi.mul_apply,Pi.pow_apply,inv_pow,
      b₁,b₂,b₃]

variable {R} {K₀ : Set Space} {Q : Set (Space × Space)} (hR : PairField J R) (hK : IsClosed K₀)
    (h₀ : ∀ q ∈ side J.carrier Space, q.2 ∉ K₀ → ∀ θ θ', R q θ θ' = 0)
    (hQ : ∀ z ∈ Q, z.1 ≠ 0 ∧ z.2 ≠ 0)
    (hd : ∀ q ∈ side J.carrier Space, ∀ z ∈ Q, q ∈ domain P (unit z.1) (unit z.2))
include hR hK h₀ hQ hd

/-- The symbols of the two divergences are pair symbols. -/
theorem divergence_pair : PairSymbol J K₀ Q (rowSymbol (bulkDivergence P R)) ∧
    PairSymbol J K₀ Q (rowSymbol (faceDivergence P R)) := by
  have hA := pairDomain_subset P
  have hi := inverse_sinSq P
  have hW : ContinuousOn (fun w : Event × (Sphere × Sphere) => ((0:ℝ),sumN P w.1 w.2.1 w.2.2))
      (pairDomain P) := continuousOn_const.prodMk
    (((field_N P).value.mono hA).add ((field_N' P).value.mono hA))
  have hl : PairField J fun q (_ _ : Sphere) => Real.log (D.n q) :=
    .outer fun q hq => (D.lapse_smoothWithin hq.1).log (D.positive q.1 hq.1 q.2).ne'
  obtain ⟨r₁,r₂⟩ := rate_continuous P
  have hv := hR.value.mono hA
  have hr (q : Event) (hq : q ∈ side J.carrier Space) (hq' : q.2 ∉ K₀) (θ θ' : Sphere) :
      diff J (fun p => R p θ θ') q ((0:ℝ),sumN P q θ θ') = 0 :=
    DFunLike.congr_fun (derivative_off (f := fun p => R p θ θ') hK
      (fun p hp hp' => h₀ p hp hp' θ θ') hq hq') _
  have c₁ : PairContinuous P fun q θ θ' =>
      (diff J (fun p => R p θ θ') q ((0:ℝ),sumN P q θ θ') +
        R q θ θ' * diff J (fun q => Real.log (D.n q)) q ((0:ℝ),sumN P q θ θ')) /
          sinSq P q θ θ' + R q θ θ' * (currentRate P q θ θ' + currentRate P q θ' θ) :=
    ((((hR.along hA hW).add (hv.mul (hl.along hA hW))).mul hi).add (hv.mul (r₁.add r₂))).congr
      fun w _ => by simp only [div_eq_mul_inv,Pi.add_apply,Pi.mul_apply]
  have c₂ : PairContinuous P fun q θ θ' =>
      diff J (fun p => R p θ θ') q ((0:ℝ),sumN P q θ θ') / sinSq P q θ θ' +
        R q θ θ' * (currentRate P q θ θ' + currentRate P q θ' θ) :=
    (((hR.along hA hW).mul hi).add (hv.mul (r₁.add r₂))).congr
      fun w _ => by simp only [div_eq_mul_inv,Pi.add_apply,Pi.mul_apply]
  have hs (θ θ' : Sphere) : RegularOn Space J 1 (fun p => R p θ θ') (domain P θ θ') :=
    regular_of_smooth (Buffer.function_of_contDiff (hR.smooth θ θ')) 1 _
  constructor
  · refine pair_congr (rowSymbol_pair hQ hd c₁ fun q hq hq' θ θ' => ?_) fun q hq z hz => ?_
    · rw [hr q hq hq',h₀ q hq hq',zero_mul,zero_mul,add_zero,add_zero,zero_div]
    · rw [rowSymbol,rowSymbol,bulkDivergence,
        div4_current P (mem_univ _) (mem_univ _) (hd q hq z hz) (hs _ _)]
  · refine pair_congr (rowSymbol_pair hQ hd c₂ fun q hq hq' θ θ' => ?_) fun q hq z hz => ?_
    · rw [hr q hq hq',h₀ q hq hq',zero_mul,zero_div,add_zero]
    · rw [rowSymbol,rowSymbol,faceDivergence,
        sliceDiv_current P (mem_univ _) (mem_univ _) (hd q hq z hz) (hs _ _)]

/-! ### The sum of the two orders -/

omit hR hK h₀ hQ hd in
variable (R) in
/-- The symbol `i(λa-λ'a')R/(λλ'q)` of the sum of the two orders. -/
def sumSymbol (q : Event) (z : Space × Space) : ℂ :=
  sumCoefficient P (fun p => R p (unit z.1) (unit z.2)) (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ q /
    ((‖z.1‖ * ‖z.2‖ : ℝ) : ℂ)

omit hK in
theorem sumSymbol_pair : PairSymbol J K₀ Q (sumSymbol P R) := by
  have hA := pairDomain_subset P
  have hb : PairField J fun q θ (_ : Sphere) => P.b q θ := .left PhaseSlab.joint_b
  have hb' : PairField J fun q (_ : Sphere) θ' => P.b q θ' := .right PhaseSlab.joint_b
  have a₁ : PairContinuous P fun q θ θ' => a P q θ / Canonical.q P q θ θ' * R q θ θ' :=
    ((((hb.value.mono hA).inv₀ fun w hw => (P.b_pos (hA hw).1.1 (mem_univ _)).ne').mul
      (inverse_q P)).mul (hR.value.mono hA)).congr fun w _ => by
        simp only [a,div_eq_mul_inv,Pi.mul_apply,Pi.inv_apply]
  have a₂ : PairContinuous P fun q θ θ' => a P q θ' / Canonical.q P q θ θ' * R q θ θ' :=
    ((((hb'.value.mono hA).inv₀ fun w hw => (P.b_pos (hA hw).1.1 (mem_univ _)).ne').mul
      (inverse_q P)).mul (hR.value.mono hA)).congr fun w _ => by
        simp only [a,div_eq_mul_inv,Pi.mul_apply,Pi.inv_apply]
  have b₁ := rowSymbol_pair (K₀ := K₀) hQ hd a₁ fun q hq hq' θ θ' => by
    rw [h₀ q hq hq',mul_zero]
  have b₂ := rowSymbol_pair (K₀ := K₀) hQ hd a₂ fun q hq hq' θ θ' => by
    rw [h₀ q hq hq',mul_zero]
  have n₁ : ContinuousOn (fun p : Event × (Space × Space) => ((‖p.2.1‖ : ℝ) : ℂ))
      (side J.carrier Space ×ˢ Q) := by fun_prop
  have n₂ : ContinuousOn (fun p : Event × (Space × Space) => ((‖p.2.2‖ : ℝ) : ℂ))
      (side J.carrier Space ×ˢ Q) := by fun_prop
  have e (q : Event) (z : Space × Space) : sumSymbol P R q z = Complex.I *
      (rowSymbol (fun q θ θ' => a P q θ / Canonical.q P q θ θ' * R q θ θ') q z * (‖z.1‖ : ℝ) -
        rowSymbol (fun q θ θ' => a P q θ' / Canonical.q P q θ θ' * R q θ θ') q z *
          (‖z.2‖ : ℝ)) := by
    rw [sumSymbol,sumCoefficient,rowSymbol,rowSymbol]
    push_cast
    ring
  refine ⟨?_,fun q hq hq' z hz => ?_⟩
  · exact (continuousOn_const.mul ((b₁.continuous.mul n₁).sub (b₂.continuous.mul n₂))).congr
      fun w _ => e w.1 w.2
  · rw [e,b₁.off q hq hq' z hz,b₂.off q hq hq' z hz,zero_mul,zero_mul,sub_zero,mul_zero]

omit hR hK h₀ hQ hd in
variable (R) in
/-- The symbol `c₊R` of one order. -/
def orderedSymbol (q : Event) (z : Space × Space) : ℂ :=
  cPlus P q (unit z.1) (unit z.2) ‖z.2‖ * (R q (unit z.1) (unit z.2) : ℂ)

omit hR hK h₀ in
/-- For a symmetric `R` the symbol of one order and the conjugate of the symbol of the opposite
order with exchanged frequencies add up to `i(λa-λ'a')R/(λλ'q)`. -/
theorem ordered_sum (hs : ∀ q θ θ', R q θ' θ = R q θ θ') {q : Event}
    (hq : q ∈ side J.carrier Space) {z : Space × Space} (hz : z ∈ Q) :
    orderedSymbol P R q z + conj (orderedSymbol P R q z.swap) = sumSymbol P R q z := by
  have h₁ : Canonical.q P q (unit z.2) (unit z.1) = Canonical.q P q (unit z.1) (unit z.2) :=
    congrArg (· - 1) (opposite_angles P (p := q) hq.1 (unit z.1) (unit z.2)).1
  have h₂ : (Canonical.q P q (unit z.1) (unit z.2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (domain_range P (hd q hq z hz).2).2.2
  have h₃ : ((‖z.1‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hQ z hz).1)
  have h₄ : ((‖z.2‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hQ z hz).2)
  have h₅ : conj (orderedSymbol P R q z.swap) = -Complex.I * (a P q (unit z.2) : ℂ) /
      ((‖z.1‖ * Canonical.q P q (unit z.1) (unit z.2) : ℝ) : ℂ) *
        (R q (unit z.1) (unit z.2) : ℂ) := by
    change conj (cPlus P q (unit z.2) (unit z.1) ‖z.1‖ * (R q (unit z.2) (unit z.1) : ℂ)) = _
    rw [cPlus,h₁,hs,map_mul,map_div₀,map_mul,Complex.conj_I,Complex.conj_ofReal,
      Complex.conj_ofReal,Complex.conj_ofReal]
  rw [h₅,orderedSymbol,cPlus,sumSymbol,sumCoefficient]
  push_cast
  field_simp
  ring

end Families

end Curvature.Aggregation.CompactSpatial
