import Curvature.Green.Energy.Integrability
import Mathlib.MeasureTheory.Function.Holder

/-!
# Integration by parts for the energy closure

For a fixed compact smooth covector the two integrals depend
continuously on the energy element by the L² inner product and
the dual L⁶ pairing. The equality on compact smooth functions
therefore gives the identity on the whole Hilbert space.

See `st:green:conventions`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold Bundle
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Green.Energy

open Harmonic (X volumeMeasure)
open Hilbert Hilbert.ManifoldEnergy

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {g : BilinearField I M} {hg : IsRiemannian I g} {S : ℝ} {q : Covector M}
    (h : SobolevBound hg S)

theorem test_parts (t : tests M) (hq : CompactCovector q) :
    (∫ x, pair g (covector (test h t)) q x ∂volumeMeasure hg) =
      -(∫ x, (test h t).value x * delta hg q x ∂volumeMeasure hg) := by
  have hc : IsCompact (tsupport t.val ∩ vectorSupport (sharp g q)) :=
    (hq.sharp_compact hg).inter_left (isClosed_tsupport _)
  have he := (hg.toSmoothMetric.global_parts (EuclideanSpace.basisFun (Fin 3) ℝ)
    ((hq.smooth.sharp_smooth hg).of_le (by simp)) ((smooth t).of_le (by simp)) hc).2.2
  have h₁ : (fun x => pair g (covector (test h t)) q x) =ᵐ[volumeMeasure hg]
      (fun x => mvfderiv I t.val x (sharp g q x)) := by
    filter_upwards [test_covector h t] with x hx
    rw [pair,hx]
    rfl
  have h₂ : (fun x => (test h t).value x * delta hg q x) =ᵐ[volumeMeasure hg]
      (fun x => t.val x * delta hg q x) := (test_value h t).mul EventuallyEq.rfl
  rw [integral_congr_ae h₁,integral_congr_ae h₂]
  exact (neg_neg _).symm.trans (congrArg Neg.neg he.symm)

theorem pair_continuous (hq : CompactCovector q) :
    Continuous (fun u : Space h => ∫ x, pair g (covector u) q x ∂volumeMeasure hg) := by
  have hm := coords_mem hg hq
  let L := EnergySpace.differentialL (data hg (frame hg) h)
  have hc : Continuous (fun u : Space h => ⟪L u,hm.toLp _⟫) :=
    L.continuous.inner continuous_const
  apply hc.congr
  intro u
  rw [(inner_pairing (f := L u) EventuallyEq.rfl hm.coeFn_toLp.symm).2.1]
  exact integral_congr_ae (.of_forall fun x => (pointwise_pair u q x).symm)

theorem delta_continuous (hq : CompactCovector q) :
    Continuous (fun u : Space h => ∫ x, u.value x * delta hg q x ∂volumeMeasure hg) := by
  letI : Fact (1 ≤ (6/5 : ℝ≥0∞)) :=
    ⟨(ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inr (by simp))).mpr (by norm_num)⟩
  letI : ENNReal.HolderConjugate (6/5) 6 :=
    ENNReal.HolderConjugate.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have hm := hq.delta_mem hg (6/5)
  let L := (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volumeMeasure hg) (6/5) 6 (hm.toLp _)
  let J := EnergySpace.valueL (data hg (frame hg) h)
  apply (L.continuous.comp J.continuous).congr
  intro u
  rw [Function.comp_apply]
  unfold L
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp] with x hx
  change (hm.toLp _) x * u.value x = u.value x * delta hg q x
  rw [hx,mul_comm]

/-- The global parts identity in `st:green:conventions` (6), including
absolute integrability on both sides. -/
theorem parts (u : Space h) (hq : CompactCovector q) :
    Integrable (pair g (covector u) q) (volumeMeasure hg) ∧
    Integrable (fun x => u.value x * delta hg q x) (volumeMeasure hg) ∧
    (∫ x, pair g (covector u) q x ∂volumeMeasure hg) =
      -(∫ x, u.value x * delta hg q x ∂volumeMeasure hg) := by
  refine ⟨(pair_bounds u hq).1,(delta_bounds u hq).1,?_⟩
  exact congrFun ((test_dense h).equalizer (pair_continuous h hq)
    (delta_continuous h hq).neg (funext fun t => test_parts h t hq)) u

theorem parts_of_ae (u : Space h) {f : M → ℝ} {b : Covector M}
    (hf : ⇑u.value =ᵐ[volumeMeasure hg] f)
    (hb : ∀ᵐ x ∂volumeMeasure hg, covector u x = b x) (hq : CompactCovector q) :
    Integrable (pair g b q) (volumeMeasure hg) ∧
    Integrable (fun x => f x * delta hg q x) (volumeMeasure hg) ∧
    (∫ x, pair g b q x ∂volumeMeasure hg) =
      -(∫ x, f x * delta hg q x ∂volumeMeasure hg) := by
  obtain ⟨hi,hj,he⟩ := parts h u hq
  have h₁ : pair g (covector u) q =ᵐ[volumeMeasure hg] pair g b q := by
    filter_upwards [hb] with x hx
    rw [pair,pair,hx]
  have h₂ : (fun x => u.value x * delta hg q x) =ᵐ[volumeMeasure hg]
      (fun x => f x * delta hg q x) := hf.mul EventuallyEq.rfl
  rw [integral_congr_ae h₁,integral_congr_ae h₂] at he
  exact ⟨hi.congr h₁,hj.congr h₂,he⟩

end Curvature.Green.Energy
