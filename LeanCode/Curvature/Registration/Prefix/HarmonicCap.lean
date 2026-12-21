import Curvature.Registration.Family.Member
import Curvature.Registration.Family.Physical
import Curvature.Terminal.Bounds

/-!
# The harmonic test on a registered cap

Lemma `st:fd195-2:harmonic-cap`. Use the original terminal inclusion
at the harmonic scale. The assigned extension is indexed by the very
same two Cartesian fields. Local finiteness follows on the compactly
contained patch independently of the size on the whole leaf.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration

open Harmonic (X laplacian volumeMeasure)
open Extension.Classical (Choices Setup)
local notation "S" => 𝓘(ℝ,X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ
attribute [local instance] Temporal.Space.leaf_countable

namespace StripWindow
variable {K v₀ : ℝ} (W : StripWindow K v₀)

theorem harmonic_complete : W.harmonicCap.spatial.LengthComplete :=
  MaximalSlab.complete_scale (W.dev.space.slab.slice_metric W.b) W.harmonicScale_pos
    W.harmonicCap.spatial (W.dev.complete W.b)

def unscaledObserver (t : W.J) (k : ℕ) :=
  W.dev.space.observerLength t (W.dev.space.curvatureJet t k)

theorem patch_scale (V : Set (W.Original W.b)) (hm : MeasurableSet V) (k : ℕ) :
    W.harmonicCap.spatial.scalarLp b₀ 2 V (W.harmonicCap.WLength k) =
      ENNReal.ofReal (W.harmonicScale ^ ((k:ℝ)+1/2)) *
        eLpNorm (W.unscaledObserver W.b k) 2 ((W.dev.volume W.b).restrict V) := by
  let h := W.dev.space.spacelike W.b
  have H := (Scaling.curvature_norms h b₀ W.harmonicScale_pos k V).1
  rw [IsLorentzian.observerL2_eq_eLpNorm,IsLorentzian.observerL2_eq_eLpNorm] at H
  refine Eq.trans ?_ H
  let γ := W.harmonicCap.spatial
  have hs : MeasurableSet (α := γ.spatialSpace b₀) V := γ.spatialVolume_borel b₀ hm
  change eLpNorm (W.harmonicCap.WLength k) 2 ((γ.spatialVolume b₀).restrict V) =
    eLpNorm (W.harmonicCap.WLength k) 2 ((volumeMeasure γ).restrict V)
  refine (eLpNorm_indicator_eq_eLpNorm_restrict (α := γ.spatialSpace b₀)
    (μ := γ.spatialVolume b₀) (p := 2) (f := W.harmonicCap.WLength k) hs).symm.trans ?_
  exact (eLpNorm_completion_eq (μ := volumeMeasure γ)
    ((W.harmonicCap.continuous_WLength k).aestronglyMeasurable.indicator hm) 2).trans
      (eLpNorm_indicator_eq_eLpNorm_restrict hm)

end StripWindow

namespace Family.Base

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η} (I : Base W F A)

def V := Terminal.patch I.y 3
def H (p : ℕ) := Terminal.jetSize W.harmonicCap I.y p

def joinedPair : Terminal.Domain s cStar η :=
  ⟨joined I.cap.data,⟨I.cap.data,rfl⟩,I.cap.weighted⟩

theorem terminal_eq :
    Terminal.terminal A.normalized I.joinedPair = I.cap.B := rfl

theorem test_target : closedBall (0:X) 3 ⊆ I.y.target :=
  (closedBall_subset_closedBall (by norm_num : (3:ℝ) ≤ 4)).trans I.cap.target

theorem produces : Terminal.Produces W.harmonicCap I.y I.joinedPair := by
  refine ⟨I.cap.data,rfl,?_,?_⟩
  · rw [Terminal.metric,W.harmonic_forms.1]
    exact I.cap.input_first
  · rw [Terminal.second,W.harmonic_forms.2]
    exact I.cap.input_second

theorem harmonic_test {p : ℕ} (hp : 1 ≤ p) : Terminal.Setting W.harmonicCap I.y p η := by
  refine ⟨I.cap.matching.smooth,I.test_target,?_,hp,A.size.1,?_⟩
  · intro i x hx
    exact I.cap.harmonic i x hx
  · rw [Cap.terminal_size]
    exact I.cap.small_three

theorem H_finite (p : ℕ) : I.H p < ⊤ := by
  unfold H Terminal.jetSize
  exact ENNReal.sum_lt_top.mpr fun k _ => Terminal.ambientSize_finite W.harmonicCap I.y I.test_target k

theorem H_eq (p : ℕ) : I.H p =
    ∑ k ∈ Finset.range (p+1), ENNReal.ofReal (W.harmonicScale ^ ((k:ℝ)+1/2)) *
      eLpNorm (W.unscaledObserver W.b k) 2 ((W.dev.volume W.b).restrict I.V) := by
  unfold H Terminal.jetSize
  refine Finset.sum_congr rfl fun k _ => ?_
  exact W.patch_scale I.V (I.open_patch 3).measurableSet k

theorem harmonic_cap (p : ℕ) : I.H p ≤
    ∑ k ∈ Finset.range (p+1), ENNReal.ofReal (W.r ^ ((k:ℝ)+1/2)) *
      W.dev.space.observerSize W.b k := by
  rw [I.H_eq]
  have hr : W.harmonicScale ≤ W.r := by unfold StripWindow.harmonicScale; linarith [W.scale]
  exact Finset.sum_le_sum fun k _ => mul_le_mul'
    (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow W.harmonicScale_pos.le hr (by positivity)))
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

end Family.Base
end Curvature.Registration
