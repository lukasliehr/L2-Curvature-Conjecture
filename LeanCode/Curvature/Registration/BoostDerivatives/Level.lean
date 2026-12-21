import Curvature.Registration.BoostDerivatives.Leaf
import Curvature.Registration.BoostDerivatives.Observer

/-!
# Three measurements in one level frame

For `st:fd034-2:boost-derivatives`, use one frame for the restricted
logarithmic lapse, the second form, and the differential of any
ambient scalar. The second form has the same length after extending
both slots by zero in the normal direction.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Registration.Boost

open DivCurl
open Harmonic (X)

local notation "S" => 𝓘(ℝ,X)
variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace X N] {I : ModelWithCorners ℝ E H}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N]
    {g : BilinearField I M} {t : M → ℝ} {j : N → M} {p : N} {s : ℝ}

def logLength (hs : IsRiemannian S (inducedField S I j g)) (t : M → ℝ) (p : N) : ℝ :=
  hs.tensorNorm ((Tensor.oneFormEquiv _).symm
    (mvfderiv S (Real.log ∘ lapse I g t ∘ j) p).toLinearMap)

def secondLength (hg : IsLorentzian I g) (hs : IsRiemannian S (inducedField S I j g))
    (t : M → ℝ) (p : N) : ℝ :=
  hs.tensorNorm (Tensor.ofFormField (Hypersurface.secondForm S I hg.toSmoothMetric j
    (fun z => normal I g t (j z))) p)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem logLength_eq (hs : IsRiemannian S (inducedField S I j g)) (t : M → ℝ) (p : N) :
    let a := gradient S (inducedField S I j g) (Real.log ∘ lapse I g t ∘ j) p
    logLength hs t p = √(inducedField S I j g p a a) := by
  obtain ⟨b⟩ := DivCurl.frame_nonempty hs (by simp) p
  exact (scalar_length hs _ b).trans (gradient_length hs _ b)

theorem level_lengths (hg : IsLorentzian I g) (hd : finrank ℝ E = 4) (ht : SmoothScalar I t)
    (htime : ∀ q, clockSquare I g t q < 0) (hj : MDifferentiableAt S I j p)
    (hc : ∀ q, t (j q) = s) (hs : IsRiemannian S (inducedField S I j g)) :
    ∃ B : ClockFrame I g t (j p),
      B.length (mvfderiv I (Real.log ∘ lapse I g t) (j p)).toLinearMap = logLength hs t p ∧
      blockNorm (B.second (hg.vectorDerivative (normal I g t) (j p)).toLinearMap) =
        secondLength hg hs t p ∧
      ∀ u : M → ℝ, MDifferentiableAt I 𝓘(ℝ,ℝ) u (j p) →
        B.length (mvfderiv I u (j p)).toLinearMap = hs.differentialNorm (u ∘ j) p := by
  obtain ⟨b⟩ := DivCurl.frame_nonempty hs (by simp) p
  obtain ⟨B,hB⟩ := leaf_frame hg hd ht (htime _) hj hc hs b
  have hn : SmoothScalar I (Real.log ∘ lapse I g t) :=
    (hg.smooth_lapse ht htime).log fun q => lapse_pos (htime q)
  refine ⟨B,?_,leaf_second hg ht htime hj hs b hB,fun _ hu => leaf_differential hs b hB hj hu⟩
  exact (leaf_differential hs b hB hj (hn.mdifferentiable _)).trans (scalar_length hs _ b).symm

theorem observer_second_leaf (hg : IsLorentzian I g) (hd : finrank ℝ E = 4)
    (ht : SmoothScalar I t) (htime : ∀ q, clockSquare I g t q < 0)
    (hj : MDifferentiableAt S I j p) (hc : ∀ q, t (j q) = s)
    (hs : IsRiemannian S (inducedField S I j g)) :
    hg.observerNorm (normal_unit (htime (j p))) (extendedSecondField I hg t (j p)) =
      secondLength hg hs t p := by
  obtain ⟨B,_,hk,_⟩ := level_lengths hg hd ht htime hj hc hs
  exact (observer_second hg hd (htime _) B).trans hk

end Curvature.Registration.Boost
