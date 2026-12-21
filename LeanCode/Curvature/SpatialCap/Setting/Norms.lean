import Curvature.SpatialCap.Setting.Commutator
import Curvature.SpatialCap.Setting.Screen

/-!
# The two first-order sum norms

Definition 128.1 (`st:spatial-cap:setting`). On a slice, use the
sum of the three separate directional norms. A cut retains the
derivatives of the original field even along a level with interior.
On the graph, use the Hilbert–Schmidt norm of the restricted
differential with the inverse of the induced metric.
-/

open Filter MeasureTheory Metric Module Set
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.SpatialCap
open Bel (ChartPoint ChartSpace ChartSmooth)
open Harmonic (X)
open ScalarRegion (column areaWeight timeAxis)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)

open TopologicalSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : Parameters} {C : Cylinder p}

def hilbertSchmidt (G : Chart.Form X) (D : X →L[ℝ] E) :=
  √(∑ i, ∑ j, (matrix G)⁻¹ i j * ⟪D (axis i),D (axis j)⟫)

namespace Cylinder

variable (C : Cylinder p) {s : ℝ} {U : Opens X} {f : X → E} {D : X → X →L[ℝ] E}

def sliceH1 (s : ℝ) (U : Set X) (f : X → E) (D : X → X →L[ℝ] E) :=
  eLpNorm f 2 ((C.μ s).restrict U) +
    ∑ i : Fin 3, eLpNorm (fun x => D x (C.e i.succ (s,x)).2) 2 ((C.μ s).restrict U)

def weak (U : Opens X) (f : X → E) (D : X → X →L[ℝ] E) : Prop :=
  Sobolev.HasWeakGradient U f (fun x => WithLp.toLp 2 (fun i : Fin 3 => D x (axis i)))

theorem weak_unique [CompleteSpace E] {D' : X → X →L[ℝ] E}
    (h : weak U f D) (h' : weak U f D') (s : ℝ) :
    C.sliceH1 s U f D = C.sliceH1 s U f D' := by
  have hh : D =ᵐ[volume.restrict U] D' := by
    filter_upwards [Sobolev.HasWeakGradient.unique h h'] with x hx
    have he (i : Fin 3) : D x (axis i) = D' x (axis i) := congrArg (fun y => y i) hx
    apply ContinuousLinearMap.ext
    intro v
    rw [← Sobolev.sum_coord_axis v]
    simp only [map_sum,map_smul,he]
  have hh' : D =ᵐ[(C.μ s).restrict U] D' :=
    (withDensity_absolutelyContinuous _ _).restrict _ |>.ae_le hh
  unfold sliceH1
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => eLpNorm_congr_ae ?_)
  exact hh'.mono fun _ he => DFunLike.congr_fun he _

theorem horizontal_derivative {u : ChartPoint → E} (hu : ContDiffOn ℝ 1 u p.K)
    {x : X} (hz : (s,x) ∈ p.K) (i : Fin 3) :
    fderiv ℝ (fun y => u (s,y)) x (C.e i.succ (s,x)).2 = C.d i u (s,x) := by
  let j : X → ChartPoint := fun y => (s,y)
  have hj : HasFDerivAt j (ContinuousLinearMap.inr ℝ ℝ X) x :=
    (hasFDerivAt_const (𝕜 := ℝ) s x).prodMk (hasFDerivAt_id _)
  have h := (hu.differentiableOn one_ne_zero _ hz).hasFDerivWithinAt.comp_hasFDerivAt x hj
    (eventually_of_mem (isOpen_ball.mem_nhds hz.2) fun _ hx => ⟨hz.1,hx⟩)
  refine (DFunLike.congr_fun h.fderiv _).trans ?_
  exact congrArg (fderivWithin ℝ u p.K (s,x)) (Prod.ext (C.spatial hz i).symm rfl)

end Cylinder

namespace Region

variable (R : Region C)

def cutH1 (s : ℝ) (u : ChartPoint → E) :=
  eLpNorm (fun x => u (s,x)) 2 ((C.μ s).restrict (R.cut s)) +
    ∑ i : Fin 3, eLpNorm (fun x => C.d i u (s,x)) 2 ((C.μ s).restrict (R.cut s))

def graphH1 (u : ChartPoint → E) :=
  eLpNorm (u ∘ R.graph) 2 R.μU +
    eLpNorm (fun x => hilbertSchmidt (R.metric x) (fderiv ℝ (u ∘ R.graph) x)) 2 R.μU

theorem cut_measurable (s : ℝ) : MeasurableSet (R.cut s) :=
  R.compact.measurableSet.preimage (measurable_const.prodMk measurable_id)

theorem cut_eq (s : ℝ) {u : ChartPoint → E} (hu : ContDiffOn ℝ 1 u p.K) :
    R.cutH1 s u = C.sliceH1 s (R.cut s) (fun x => u (s,x))
      (fderiv ℝ (fun x => u (s,x))) := by
  unfold cutH1 Cylinder.sliceH1
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => eLpNorm_congr_ae ?_)
  filter_upwards [ae_restrict_mem (R.cut_measurable s)] with x hx
  exact (C.horizontal_derivative hu hx.1.1 i).symm

end Region
end Curvature.SpatialCap
