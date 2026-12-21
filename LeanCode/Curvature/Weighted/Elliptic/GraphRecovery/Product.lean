import Curvature.Weighted.Elliptic.GraphRecovery.Cutoff
import Curvature.Weighted.Elliptic.GraphRecovery.Radius
import Curvature.Weighted.Elliptic.Conjugation.Identity
import Curvature.Weighted.Elliptic.Forward.Partition

/-!
# The localized equation in a fixed chart

For `st:fm016-3:graph-recovery`, retain the drift acting on the
original function. After adding the localized source, the leading
second derivative cancels. Only low derivatives of the function
and the smooth cutoff remain.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Weighted.Elliptic
open Harmonic (metricMatrix)
open Harmonic.MetricChange (jac changed)
open Extension.Ball.Density (D₁)
open RicciCoordinates (Mat)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
open Extension.Ball.Density (D₂)
open Green (covectorLength)
open Sobolev (axis)
open Mixed (unitIndex)

namespace CoreAtlas
variable (A : CoreAtlas M) (q : A.Index) {u : M → ℝ}

theorem piece_hessian_off (hu : LocalScalar 2 u) :
    hessian ⊤ (A.scalarPiece u q) =ᵐ[volume.restrict (A.zone q)ᶜ] 0 := by
  let V : Region := ⟨(A.zone q)ᶜ,(A.closed_image q).isOpen_compl⟩
  have hz : A.scalarPiece u q =ᵐ[vol V] 0 :=
    (ae_restrict_mem V.isOpen.measurableSet).mono fun _ hx => A.piece_off q _ hx
  have h (i j) := (A.scalarPiece_local hu q).vanish le_top hz
    (α := unitIndex i + unitIndex j) (by simp)
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (h i)] with x hx
  exact PiLp.ext fun i => PiLp.ext (hx i)

def localValue (u : M → ℝ) := u ∘ (A.chart q).symm
def localGradient (u : M → ℝ) := gradient (target (A.chart q)) (A.localValue q u)
def localHessian (u : M → ℝ) := hessian (target (A.chart q)) (A.localValue q u)

theorem piece_hessian (hu : LocalScalar 2 u) :
    ∀ᵐ x ∂volume.restrict (A.chart q).target, ∀ i j,
      hessian ⊤ (A.scalarPiece u q) x i j =
        A.η q x * A.localHessian q u x i j +
        D₁ (A.η q) x j * A.localGradient q u x i +
        D₁ (A.η q) x i * A.localGradient q u x j + D₂ (A.η q) x j i * A.localValue q u x := by
  let c := A.chart q
  let Ω := target c
  have he : A.scalarPiece u q =ᵐ[vol Ω] fun x => A.η q x • A.localValue q u x := by
    filter_upwards [ae_restrict_mem c.open_target.measurableSet] with x hx
    rw [A.scalarPiece_on q u hx,A.η_chart q hx]
    rfl
  have hs := (hu c (A.atlas q)).weak_product (A.η_smooth q).contDiffOn
  have h (i j) : (fun x => hessian ⊤ (A.scalarPiece u q) x i j) =ᵐ[vol Ω]
      fun x => A.η q x * A.localHessian q u x i j +
        D₁ (A.η q) x j * A.localGradient q u x i +
        D₁ (A.η q) x i * A.localGradient q u x j + D₂ (A.η q) x j i * A.localValue q u x := by
    have hz := A.scalarPiece_local hu q
    refine (hz.derivative_restrict (le_top : Ω ≤ ⊤) (α := unitIndex i + unitIndex j)
      (by simp)).symm.trans ?_
    refine ((hz.restrict le_top).derivative_congr he ⟨unitIndex i + unitIndex j,mem_indices.mpr (by simp)⟩).trans
      ((hs.2.2 i j).trans (.of_forall fun x => ?_))
    dsimp only
    rw [Extension.Ball.Density.H_apply (A.η_smooth q).contDiffAt]
    rfl
  exact ae_all_iff.mpr fun i => ae_all_iff.mpr (h i)

end CoreAtlas

namespace AtlasData
variable (A : AtlasData hg) (q : A.Index) {u V : M → ℝ}

def leading (u : M → ℝ) (x : X) :=
  ∑ i, ∑ j, A.inverseField q x i j * hessian ⊤ (A.scalarPiece u q) x i j

theorem leading_off (hu : LocalScalar 2 u) :
    A.leading q u =ᵐ[volume.restrict (A.zone q)ᶜ] 0 := by
  filter_upwards [A.piece_hessian_off q hu] with x hx
  simp [leading,hx]

theorem leading_measurable (hu : LocalScalar 2 u) : AEStronglyMeasurable (A.leading q u) volume := by
  have hh := (A.scalarPiece_local hu q).hessian_local.aestronglyMeasurable
  rw [vol_top] at hh
  have hi (i j) : AEStronglyMeasurable (fun x => A.inverseField q x i j)
      (volume.restrict (A.zone q)) :=
    ((RicciCoordinates.coord_regular (A.inverse_regular q) i j).continuousOn.mono
      (A.image_target q)).aestronglyMeasurable (A.closed_image q).measurableSet
  have hh' (i j : Fin 3) : AEStronglyMeasurable (fun x => hessian ⊤ (A.scalarPiece u q) x i j)
      (volume.restrict (A.zone q)) :=
    (PiLp.continuous_apply 2 _ j).comp_aestronglyMeasurable
      ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable hh.restrict)
  have hc : MeasurableSet (A.zone q) := (A.closed_image q).measurableSet
  have ht : AEStronglyMeasurable (A.leading q u) (volume.restrict (A.zone q)) :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hi i j).mul (hh' i j)
  refine ((aestronglyMeasurable_indicator_iff hc).mpr ht).congr ?_
  filter_upwards [(ae_restrict_iff' hc.compl).mp (A.leading_off q hu)] with x hx
  by_cases h : x ∈ A.zone q
  · exact indicator_of_mem h _
  · exact (indicator_of_notMem h _).trans (hx h).symm

def remainder (V u : M → ℝ) := A.leading q u + A.scalarPiece (operator hg V u) q

theorem remainder_eq (V : M → ℝ) (hu : LocalScalar 2 u) :
    let G := metricMatrix (A.chart q) g
    ∀ᵐ x ∂volume.restrict (A.chart q).target,
      A.remainder q V u x =
        A.η q x * (A.localValue q V x * A.localValue q u x) +
        A.η q x * (∑ k, drift G x k * A.localGradient q u x k) +
        (∑ i, ∑ j, A.inverseField q x i j *
          (D₁ (A.η q) x j * A.localGradient q u x i +
            D₁ (A.η q) x i * A.localGradient q u x j +
              D₂ (A.η q) x j i * A.localValue q u x)) := by
  intro G
  let Ω := target (A.chart q)
  filter_upwards [ae_restrict_mem (A.chart q).open_target.measurableSet,A.piece_hessian q hu,
    operator_chart_any hg (V := V) hu (A.chart q) (A.atlas q)] with x hx hh he
  change operator hg V u ((A.chart q).symm x) =
    -Geometric.laplace Ω G (A.localValue q u) x + A.localValue q V x * A.localValue q u x at he
  rw [remainder,Pi.add_apply,A.scalarPiece_on q _ hx,← A.η_chart q hx,he,laplace_drift]
  have h : A.leading q u x =
      A.η q x * (∑ i, ∑ j, A.inverseField q x i j * A.localHessian q u x i j) +
      (∑ i, ∑ j, A.inverseField q x i j * (D₁ (A.η q) x j * A.localGradient q u x i +
        D₁ (A.η q) x i * A.localGradient q u x j + D₂ (A.η q) x j i * A.localValue q u x)) := by
    simp only [leading,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hh]
    ring
  rw [h]
  dsimp only [inverseField,CoreAtlas.localHessian,CoreAtlas.localGradient,G,Ω]
  ring

end AtlasData
end Curvature.Weighted.Elliptic
