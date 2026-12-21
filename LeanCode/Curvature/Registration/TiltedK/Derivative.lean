import Curvature.Registration.TiltedK.Derivative.Pairing
import Curvature.Registration.MatchedData.Bounds
import Curvature.Measure.Coarea.ConnectionIdentities
import Curvature.Geometry.BorelNorm

/-!
# Fourth power of the spatial second-form length

Lemma 32.24 (`st:fd034-2:tilted-k`). Differentiate the square of the
Lorentzian contraction. This avoids differentiation of a square root at
zero. Only the specified time column and the lapse upper bound enter
the pointwise inequality.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.CapReference

open Harmonic (X)
open Temporal (Leaf)
open Tensor TiltedK

local notation "S" => 𝓘(ℝ,X)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [T2Space M] [SecondCountableTopology M]
    {p : CapParameters} {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {τ : M → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J τ s)] [∀ s : J, IsManifold S ∞ (Leaf J τ s)]
    (R : CapReference p I g J τ)

include R in
theorem normal_continuous (a : M) :
    ContinuousOn (fun x => chartD I a x (normal I g τ x)) (extChartAt I a).source := by
  intro x hx
  obtain ⟨Y,U,hY⟩ := R.metric.smooth_normal R.clock R.timelike x a hx
  have hc := (continuousAt_extChartAt' hx)
  have he : (fun x => chartD I a x (normal I g τ x)) =ᶠ[𝓝 x] Y ∘ (extChartAt I a) := by
    filter_upwards [(isOpen_extChartAt_source a).eventually_mem hx,
      hc.eventually (hY.isOpen.eventually_mem hY.mem)] with z hz hu
    exact (hY.eval hz hu).symm
  exact (((hY.smooth.continuousOn.continuousAt (hY.isOpen.mem_nhds hY.mem)).comp hc).congr he.symm)
    |>.continuousWithinAt

theorem q_continuous : Continuous R.q :=
  R.metric.continuous_observerNorm_regular (j := id) (T := normal I g τ) continuous_id
    (fun x => normal_unit (R.timelike x)) R.normal_continuous
    (extendedSecond_regular I R.metric τ R.atlas R.clock R.timelike (finBasis ℝ E))

theorem w_continuous : Continuous R.w := by
  let hr := extendedSecond_regular I R.metric τ R.atlas R.clock R.timelike (finBasis ℝ E)
  have he : R.w = _ := funext (dkLength_eq I R.metric τ R.atlas R.timelike hr)
  rw [he]
  exact R.metric.continuous_observerNorm_regular (j := id) (T := normal I g τ) continuous_id
    (fun x => normal_unit (R.timelike x)) R.normal_continuous
    (Cap.regular_derivative R.atlas R.metric.toSmoothMetric hr)

theorem q_nonneg (x : M) : 0 ≤ R.q x := Real.sqrt_nonneg _
theorem w_nonneg (x : M) : 0 ≤ R.w x := Real.sqrt_nonneg _

theorem q_four_derivative (x : M) :
    MDifferentiableAt I 𝓘(ℝ,ℝ) (fun y => R.q y ^ 4) x ∧
    |mvfderiv I (fun y => R.q y ^ 4) x (lapse I g τ x • normal I g τ x)| ≤
      4 * R.q x ^ 3 * R.w x := by
  let H := R.metric.toSmoothMetric
  let K := extendedSecondField I R.metric τ
  let hK := extendedSecond_regular I R.metric τ R.atlas R.clock R.timelike (finBasis ℝ E)
  have hK' : Coarea.RegularTensor I (finBasis ℝ E) 1 K := by
    intro a y hy i j
    obtain ⟨u,D,ho,hx,hc,he⟩ := hK a y hy i j
    exact ⟨u,D,ho,hx,hc.of_le (by simp),he⟩
  let f (z : M) := metricPair (H.flat z) 0 2 (K z) (K z)
  have hq (y : M) : R.q y ^ 2 = f y := length_sq R.metric (R.timelike y)
  have he : (fun y => R.q y ^ 4) = f * f := by
    funext y
    rw [Pi.mul_apply,← hq]
    ring
  obtain ⟨hd,hv⟩ := Coarea.Connection.pairing_jet R.atlas H hK' hK' x
  have hf : MDifferentiableAt I 𝓘(ℝ,ℝ) f x := hd
  rw [he]
  refine ⟨hf.mul hf,?_⟩
  let T := normal I g τ x
  let D := Cap.derivative R.atlas H hK x
  let G := insert 0 T D
  let a := metricPair (H.flat x) 0 2 (K x) G
  have h₁ : mvfderiv I f x T = a + a := by
    have hh := hv T
    rw [Coarea.Connection.cov_smooth R.atlas H hK,← (spatial_pair R.metric (R.timelike x) G).1] at hh
    exact hh
  have h₂ : |a| ≤ R.q x * R.w x := by
    have hh := (spatial_pair R.metric (R.timelike x) G).2
    exact hh.trans (mul_le_mul_of_nonneg_left
      ((inserted_le R.metric (normal_unit (R.timelike x)) D).trans_eq
        (dkLength_eq I R.metric τ R.atlas R.timelike hK x).symm) (R.q_nonneg x))
  rw [mvfderiv_mul hf hf,map_smul,add_apply,smul_apply,smul_eq_mul,h₁,← hq,smul_eq_mul,
    show ∀ u v : ℝ, u^2 * (v + v) + u^2 * (v + v) = 4 * u^2 * v from by intros; ring,
    abs_mul,abs_of_pos (lapse_pos (R.timelike x)),abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 4 * R.q x ^ 2)]
  calc
    _ ≤ 4 * R.q x ^ 2 * |a| := mul_le_of_le_one_left (by positivity) (R.lapse_bounds x).2
    _ ≤ 4 * R.q x ^ 2 * (R.q x * R.w x) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := by ring

end Curvature.Registration.CapReference
