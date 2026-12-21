import Curvature.Registration.TiltedK.Norms
import Curvature.Registration.MatchedData.Slice

/-!
# Reference second form on variable-time graphs

Lemma 32.24 (`st:fd034-2:tilted-k`). The reference hypotheses alone
give the graph estimate on every ball inside the terminal radius.
The vertical evaluation is the actual inverse chart on the reference
solution. The height is required to be Borel only on the indicated ball.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold

noncomputable section

namespace Curvature.Registration.CapReference

open Harmonic (X volumeMeasure)
open Temporal (Leaf)
open Scalar (Target)
open Sobolev (axis)
open TiltedK (times)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [T2Space M] [SecondCountableTopology M]
    {p : CapParameters} {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {τ : M → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J τ s)] [∀ s : J, IsManifold S ∞ (Leaf J τ s)]
    (R : CapReference p I g J τ)

variable [MeasurableSpace M] [BorelSpace M]

theorem tilted_k (hs : p.σ = -1) (hb : R.Bounded) {r : ℝ} (hr : r ≤ p.R)
    {f : X → ℝ} (hm : Measurable ((ball (0:X) r).restrict f))
    (hf : ∀ x ∈ ball (0:X) r, f x ∈ Icc (-(1/2)) 0) :
    MemLp (fun x => R.q (R.y.invFun (Einstein.point (f x) x))) 4
      (volume.restrict (ball (0:X) r)) ∧
    lpNorm (fun x => R.q (R.y.invFun (Einstein.point (f x) x))) 4
      (volume.restrict (ball (0:X) r)) ≤ p.K₄ * p.η := by
  refine R.estimate_of_charts hs hb hr ?_ hm hf
  intro t ht
  have ht' : t ∈ J.carrier := by
    rw [R.interval,CapParameters.unit,hs,uIcc_of_ge (by norm_num)]
    exact ⟨le_trans (by norm_num) ht.1,ht.2⟩
  let a : J := ⟨t,ht'⟩
  have ha : a.val ∈ times := ht
  refine ⟨a,R.sliceCoordinates hs a ha,ball_subset_ball hr,?_,?_⟩
  · exact fun _ hx => R.slice_apply hs a ha (ball_subset_ball hr hx)
  · exact fun _ hx => R.slice_compare hs a ha (ball_subset_ball hr hx)

end Curvature.Registration.CapReference
