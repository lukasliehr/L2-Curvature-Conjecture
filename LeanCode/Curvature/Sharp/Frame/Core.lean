import Curvature.Sharp.Frame.Tests
import Curvature.Sharp.Frame.TestBounds.Basic
import Curvature.Sobolev.RealSobolev

/-!
# Comparing the two compact cores

The geometric Hilbert norm is computed from the area measure,
with orthonormalization on the derivative slot. The Euclidean
test has the same physical representative on the unweighted plane.
-/

open Filter MeasureTheory Set Module Bundle Manifold
open scoped ENNReal ContDiff Topology InnerProductSpace Real Bundle Manifold
noncomputable section

namespace Curvature.Sharp.Frame
open Sobolev (L2Class axis)
open Heat.Plane (Comparable)

attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 750000
namespace Leaf
variable {K : ℝ} {M : ℝ≥0∞} (L : Leaf K M)
variable {r : ℕ}
open Sobolev (Complexified)
open Sobolev.Complexified (embed ofPair)

open Sobolev (Hs)
open scoped Distributions SchwartzMap

theorem gradient_lift_norm (f : Test r) :
    ‖L.gradient₁ r (L.lift f)‖ = (eLpNorm (L.gradLength f) 2 L.P.μ).toReal := by
  let B := L.bundle r
  let v := B.testDeriv (L.test f)
  change ‖B.formTestClass L.P v‖ = _
  refine (B.covector_norm L.P (B.form_test_mem L.P 2 v)).trans ?_
  refine congrArg ENNReal.toReal (congrArg (fun w : X → ℝ => eLpNorm w 2 L.P.μ) ?_)
  funext x
  have he : v.val x = fun i => embed (L.derivative f x (axis i)) :=
    funext fun i => L.derivative_test f x i
  rw [he]
  rfl

theorem lift_norm (f : Test r) : ‖L.lift f‖ = L.testNorm f := by
  have hv : ‖L.include₁ r (L.lift f)‖ = (eLpNorm f 2 L.P.μ).toReal := by
    rw [Lp.norm_def,eLpNorm_congr_ae (L.lift_ae f)]
  rw [testNorm,← hv,← L.gradient_lift_norm,← L.graph_norm]
  exact (Real.sqrt_sq (norm_nonneg (L.lift f))).symm

def euclidean (f : Test r) : Hs.realSpace 1 2 (ListSpace r) :=
  (L.test_realizes f.contDiff f.hasCompactSupport).choose

theorem euclidean_ae (f : Test r) :
    ⇑(Hs.realPhysical zero_le_one (L.euclidean f)) =ᵐ[volume] f :=
  (L.test_realizes f.contDiff f.hasCompactSupport).choose_spec

theorem euclidean_value (f : Test r) :
    Hs.realPhysical zero_le_one (L.euclidean f) = L.read r (L.include₁ r (L.lift f)) :=
  Lp.ext ((L.euclidean_ae f).trans (L.read_lift f).symm)

theorem euclidean_sub (f g : Test r) :
    L.euclidean (f-g) = L.euclidean f - L.euclidean g := by
  apply Hs.realPhysical_injective zero_le_one
  rw [map_sub]
  apply Lp.ext
  exact (L.euclidean_ae (f-g)).trans (((L.euclidean_ae f).sub (L.euclidean_ae g)).symm.trans
    (Lp.coeFn_sub _ _).symm)

theorem euclidean_schwartz (f : 𝓢(X,ListSpace r)) (hf : HasCompactSupport f) :
    L.euclidean (r := r) ⟨f,f.smooth ⊤,hf,Set.subset_univ _⟩ = Hs.ofRealSchwartz 1 f := by
  apply Hs.realPhysical_injective zero_le_one
  rw [Hs.realPhysical_ofSchwartz]
  exact Lp.ext ((L.euclidean_ae _).trans (f.coeFn_toLp 2).symm)

theorem euclidean_dense (v : Hs.realSpace 1 2 (ListSpace r)) :
    ∃ f : ℕ → Test r, Tendsto (fun n => L.euclidean (f n)) atTop (𝓝 v) := by
  have h : DenseRange (L.euclidean (r := r)) := by
    refine (Hs.dense_real_compact (d := 2) (E := ListSpace r) 1).mono ?_
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨_,L.euclidean_schwartz f hf⟩
  obtain ⟨g,hg,ht⟩ := mem_closure_iff_seq_limit.mp (h v)
  choose f he using hg
  exact ⟨f,ht.congr fun n => (he n).symm⟩

end Leaf
end Curvature.Sharp.Frame
