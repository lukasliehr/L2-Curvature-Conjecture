import Curvature.Einstein.BottomConstraints.Slices
import Curvature.Geometry.Temporal.Interior.Model
import Curvature.Geometry.Temporal.Parametrization
import Curvature.Harmonic.SmallCarrier.Model

/-!
# Cartesian ambient space for a physical column

For `st:fd094-1:comparison` make the closed slab a time cut of a
metric on the entire four-dimensional coordinate space. The flat
clock and the charts on its level subtypes do not depend on the
choice of the metric extension.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Exterior.Column

open Einstein (X SpatialVector Sym point spacetime spacePart)
open Einstein.BottomConstraints (NormalExtension ambient)
open Temporal (Leaf inclusion)

local notation "D₄" => 𝓘(ℝ,X)
local notation "S₃" => 𝓘(ℝ,SpatialVector)

def times : Time.Domain where
  carrier := univ
  connected := ordConnected_univ
  proper := ⟨0,mem_univ _,1,mem_univ _,zero_lt_one⟩

def clock (z : X) : ℝ := z 0

def labels : ℝ × SpatialVector → X := spacetime

abbrev ambientMetric {S : ℝ} {n : X → ℝ} {g : X → Sym 3} (A : NormalExtension S univ n g) :
    BilinearField D₄ X := Temporal.Interior.field (ambient A.N A.G)

@[simp] theorem labels_apply (t : ℝ) (x : SpatialVector) : labels (t,x) = point t x := rfl

theorem clock_smooth : ContMDiff D₄ 𝓘(ℝ,ℝ) ∞ clock :=
  (EuclideanSpace.proj 0 : X →L[ℝ] ℝ).contDiff.contMDiff

theorem clock_scalar : SmoothScalar D₄ clock := by
  intro p a _
  refine ⟨clock,univ,isOpen_univ,mem_univ _,(contMDiff_iff_contDiff.mp clock_smooth).contDiffOn,
    fun z _ _ => ?_⟩
  rw [extChartAt_model_space_eq_id]
  rfl

theorem clock_derivative (z v : X) :
    mvfderiv D₄ clock z v = v 0 := by
  let L : X →L[ℝ] ℝ := EuclideanSpace.proj 0
  change mfderiv D₄ 𝓘(ℝ,ℝ) L z v = _
  rw [mfderiv_eq_fderiv,L.fderiv]
  rfl

def fibre (s : times) : Leaf times clock s ≃ₜ SpatialVector where
  toFun p := spacePart p.val
  invFun x := ⟨point s.val x,rfl⟩
  left_inv p := Subtype.ext (by
    change point s.val (spacePart p.val) = p.val
    exact (congrArg (fun t => point t (spacePart p.val)) p.property.symm).trans
      (Einstein.point_spacePart _))
  right_inv x := Einstein.spacePart_point s.val x
  continuous_toFun := Einstein.CanonicalData.spatialOut.continuous.comp continuous_subtype_val
  continuous_invFun :=
    (spacetime.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _

@[implicit_reducible] def charts : ∀ s : times, ChartedSpace SpatialVector (Leaf times clock s) :=
  fun s => Harmonic.SmallCarrier.inducedCharts (fibre s)

attribute [local instance] charts

theorem leafManifold : ∀ s : times, IsManifold S₃ ∞ (Leaf times clock s) :=
  fun s => Harmonic.SmallCarrier.inducedManifold (fibre s)

def identify (s : times) : SpatialVector ≃ₘ^∞⟮S₃,S₃⟯ Leaf times clock s :=
  (Harmonic.SmallCarrier.inducedDiffeomorph (fibre s)).symm

theorem identify_apply (s : times) (x : SpatialVector) :
    (identify s x).val = point s.val x := rfl

theorem inclusion_eq (s : times) :
    inclusion times clock s = point s.val ∘ (identify s).symm :=
  funext fun p => Subtype.ext_iff.mp ((identify s).apply_symm_apply p).symm

end Curvature.Exterior.Column
