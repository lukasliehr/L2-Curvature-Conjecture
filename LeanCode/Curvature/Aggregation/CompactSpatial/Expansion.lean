import Curvature.Aggregation.CompactSpatial.Symbols

/-!
# The rows of the spatial current

The product rule for the two amplitudes of Lemma `st:fd140-2:compact-adjoint`, for use in
`st:fd140-2:compact-estimates`. With `W = N+N'`, `𝒮 = Yg'+fY'` and
`T = tr Θ/h + 2sΘ(V,V)/h² + 2s(1+s)α·V/h²`, on the set `h > 0`,
`Div₄(𝒮W/h) = (W(Y)g'+Y W(g')+W(f)Y'+f W(Y')+𝒮 W(log n))/h + 𝒮(T+T')` and
`div_{g_t}(fg'W/h) = (W(f)g'+f W(g'))/h + fg'(T+T')`.
-/

open Filter Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Aggregation.CompactSpatial

open Angular (Space Sphere)
open GeometricRows (PairField)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Canonical
open Optical.NormalData (Event)
open PreparedPair (nullSlope slopeSum)
open Slab (side)

variable {J : Time.Domain} {D : NormalSlab J Space Space} {P : SpherePhase D}
    {f g : Event → Sphere → ℝ} (hf : P.JointFunction f) (hg : P.JointFunction g)
include hf hg

/-- The Leibniz rule for a product of functions of the two angles. -/
theorem product_slope {q : Event} (hq : q.1 ∈ J.carrier) (θ θ' : Sphere) (v : ℝ × Space) :
    diff J (fun p => f p θ * g p θ') q v =
      diff J (fun p => f p θ) q v * g q θ' + f q θ * diff J (fun p => g p θ') q v := by
  have h := PairField.rule (.mul ℝ ℝ) (PairField.left (P := P) hf) (PairField.right (P := P) hg)
    (q := q) ⟨hq,mem_univ _⟩ θ θ' v
  refine h.trans ?_
  simp only [ContinuousLinearMap.mul_apply']
  ring

variable {q : Event} {θ θ' : Sphere} (h₀ : q ∈ domain P θ θ')
include h₀

/-- The rows of `Div₄(𝒮W/h)`. The derivatives of `Y` and `Y'` are along the spatial field `W`. -/
theorem transportDivergence_eq : transportDivergence P f g q θ θ' =
    (diff J (fun p => nullSlope P f p θ) q ((0:ℝ),sumN P q θ θ') * g q θ' +
        nullSlope P f q θ * diff J (fun p => g p θ') q ((0:ℝ),sumN P q θ θ') +
        diff J (fun p => f p θ) q ((0:ℝ),sumN P q θ θ') * nullSlope P g q θ' +
        f q θ * diff J (fun p => nullSlope P g p θ') q ((0:ℝ),sumN P q θ θ') +
        slopeSum P f g q θ θ' *
          diff J (fun p => Real.log (D.n p)) q ((0:ℝ),sumN P q θ θ')) / sinSq P q θ θ' +
      slopeSum P f g q θ θ' * (currentRate P q θ θ' + currentRate P q θ' θ) := by
  have hq : q.1 ∈ J.carrier := h₀.1.1
  have r₁ : PairField J fun p θ θ' => nullSlope P f p θ * g p θ' :=
    field_product (joint_nullSlope hf) hg
  have r₂ : PairField J fun p θ θ' => f p θ * nullSlope P g p θ' :=
    field_product hf (joint_nullSlope hg)
  have h₁ : diff J (fun p => slopeSum P f g p θ θ') q ((0:ℝ),sumN P q θ θ') =
      diff J (fun p => nullSlope P f p θ * g p θ') q ((0:ℝ),sumN P q θ θ') +
        diff J (fun p => f p θ * nullSlope P g p θ') q ((0:ℝ),sumN P q θ θ') :=
    DFunLike.congr_fun ((OrientedGram.point_differentiable ⟨hq,mem_univ _⟩
      (r₁.smooth θ θ')).hasFDerivWithinAt.add (OrientedGram.point_differentiable
        ⟨hq,mem_univ _⟩ (r₂.smooth θ θ')).hasFDerivWithinAt |>.fderivWithin
          (Buffer.side_unique J q ⟨hq,mem_univ _⟩)) ((0:ℝ),sumN P q θ θ')
  rw [transportDivergence,div4_current P (mem_univ _) (mem_univ _) h₀ (regular_of_smooth
    (Buffer.function_of_contDiff ((field_slopeSum hf hg).smooth θ θ')) 1 _),h₁,
    product_slope (joint_nullSlope hf) hg hq,product_slope hf (joint_nullSlope hg) hq]
  ring

/-- The rows of `div_{g_t}(fg'W/h)`. -/
theorem traceDivergence_eq : traceDivergence P f g q θ θ' =
    (diff J (fun p => f p θ) q ((0:ℝ),sumN P q θ θ') * g q θ' +
        f q θ * diff J (fun p => g p θ') q ((0:ℝ),sumN P q θ θ')) / sinSq P q θ θ' +
      f q θ * g q θ' * (currentRate P q θ θ' + currentRate P q θ' θ) := by
  rw [traceDivergence,sliceDiv_current (R := fun p => f p θ * g p θ') P (mem_univ _) (mem_univ _)
    h₀ (regular_of_smooth (Buffer.function_of_contDiff ((field_product hf hg).smooth θ θ')) 1 _),
    product_slope hf hg h₀.1.1]

end Curvature.Aggregation.CompactSpatial
