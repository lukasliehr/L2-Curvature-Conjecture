import Curvature.Einstein.State.Wave
import Curvature.Einstein.CanonicalSlab.Data
import Curvature.Einstein.CanonicalWave
import Curvature.Hypersurface.Contractions

/-!
# The canonical zero slice as a signed hypersurface

For `st:fm029-7:canonical-slab`, the spacelike embedding is the
actual coordinate inclusion. Its unit normal is ∂₀ along the entire
zero slice. The ambient derivative of that field along the inclusion
gives exactly the prescribed signed second form.
-/

open Filter MeasureTheory Set Module Matrix
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.CanonicalSlab
open Sobolev (axis)
open CanonicalData (g₀ g₁ sliceIn patch pairing)
open Iteration (openSlab isOpen_openSlab)

structure Initial (T : ℝ) (h k : ConstraintFields.Field) (g : X → Sym 4) : Prop where
  time : 0 < T
  data : ConstraintFields.Patch univ h k
  solution : Einstein.Solves (openSlab T) reducedSource g
  initial : HasData (openSlab T) g (g₀ h) (g₁ h k)

private theorem form_pair {n : ℕ} (A : Mat n) (u v : Wave.Eucl n) :
    RicciCoordinates.form A u v = u.ofLp ⬝ᵥ A *ᵥ v.ofLp := by
  rw [RicciCoordinates.form_apply]
  simp only [dotProduct,mulVec,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem metric_pair (g : X → Sym 4) (x u v : X) :
    Einstein.metric g x u v = pairing (g x) u v := form_pair _ _ _

namespace Initial

variable {T : ℝ} {h k : ConstraintFields.Field} {g : X → Sym 4} (P : Initial T h k g)
include P

def interval (P : Initial T h k g) : Time.Domain where
  carrier := Ioo (-T) T
  connected := ordConnected_Ioo
  proper := by
    have := P.time
    exact ⟨0,⟨by linarith,by linarith⟩,T/2,⟨by linarith,by linarith⟩,by linarith⟩

theorem zero : (0:ℝ) ∈ P.interval.carrier := ⟨neg_neg_of_pos P.time,P.time⟩

theorem mem (x : SpatialVector) : point 0 x ∈ openSlab T := P.zero

theorem patch_eq : patch P.interval univ = openSlab T := by
  rw [patch,preimage_univ,inter_univ]
  rfl

theorem smooth : ContDiffOn ℝ 1 g (patch P.interval univ) := by
  rw [P.patch_eq]
  exact P.solution.smooth.of_le (by simp)

theorem data_eq : HasData (patch P.interval univ) g (g₀ h) (g₁ h k) := by
  rw [P.patch_eq]
  exact P.initial

theorem inverse (x : SpatialVector) :
    (g (point 0 x)).val⁻¹ = block (-1) 0 0 (h x)⁻¹ :=
  ((canonicalPatch P.data).initial P.zero P.data_eq (mem_univ x)).2.1

theorem metric_on : Chart.IsMetricOn (Einstein.metric g) (openSlab T) :=
  Einstein.isMetricOn (isOpen_openSlab _) P.solution.smooth P.solution.values

theorem unit (x : SpatialVector) :
    Einstein.metric g (point 0 x) (axis 0) (axis 0) = -1 := by
  rw [metric_pair]
  exact ((canonicalPatch P.data).reference P.zero P.data_eq (mem_univ x)).1

theorem normal (x v : SpatialVector) :
    Einstein.metric g (point 0 x) (axis 0) (sliceIn v) = 0 := by
  rw [← (RicciCoordinates.basis 3).sum_repr v,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [show RicciCoordinates.basis 3 i = axis i from RicciCoordinates.basis_apply i,
    map_smul,CanonicalData.sliceIn_axis,map_smul,metric_pair,
    ((canonicalPatch P.data).reference P.zero P.data_eq (mem_univ x)).2 i,smul_zero]

theorem induced (x v w : SpatialVector) :
    RicciCoordinates.field h x v w = Einstein.metric g (point 0 x) (sliceIn v) (sliceIn w) := by
  rw [metric_pair,CanonicalData.sliceIn_apply,CanonicalData.sliceIn_apply,
    (canonicalPatch P.data).induced P.zero P.data_eq (mem_univ x)]
  exact form_pair _ _ _

def surface (P : Initial T h k g) : Hypersurface.Slice SpatialVector X where
  U := univ
  V := openSlab T
  L := sliceIn
  g := Einstein.metric g
  h := RicciCoordinates.field h
  N := fun _ => axis 0
  ε := -1
  sign := by norm_num
  codim := by simp [SpatialVector,X,Sobolev.Domain]
  ambient := P.metric_on
  metric := P.data.chart
  maps := fun x _ => P.mem x
  injective := CanonicalData.slice_injective
  positive := by
    intro x hx v hv
    rw [P.induced,metric_pair]
    exact (canonicalPatch P.data).spacelike P.zero P.data_eq hx v hv
  smooth := contDiffOn_const
  unit := fun x _ => P.unit x
  normal := fun x _ => P.normal x
  induced := fun x _ => P.induced x

theorem normal_deriv (x : SpatialVector) (i : Fin 3) :
    P.surface.normalD x (axis i) =
      WithLp.toLp 2 (CanonicalData.derivativeNormal (patch P.interval univ) g x i) := by
  rw [Hypersurface.Slice.normalD_apply,Hypersurface.Slice.along]
  dsimp only [surface]
  rw [fderiv_const_apply,_root_.zero_apply,zero_add,CanonicalData.sliceIn_axis,CanonicalData.sliceIn_apply]
  ext j
  change Chart.christoffel (Einstein.metric g) (point 0 x) (axis i.succ) (axis 0) j =
    CanonicalData.derivativeNormal (patch P.interval univ) g x i j
  rw [(canonicalPatch P.data).derivativeNormal_initial P.zero P.data_eq (mem_univ x) i j,
    P.patch_eq,jetWithin_eq ((isOpen_openSlab _).interior_eq.symm ▸ P.mem x),
    christoffel_eq (isOpen_openSlab _) P.solution.smooth P.solution.values (P.mem x)]

theorem second (x : SpatialVector) (i j : Fin 3) :
    P.surface.b x (axis i) (axis j) = k x i j := by
  rw [Hypersurface.Slice.b_apply,P.normal_deriv]
  change -1 * Einstein.metric g (point 0 x) _ (sliceIn (axis j)) = _
  rw [neg_one_mul,metric_pair,CanonicalData.sliceIn_axis,
    ← (canonicalPatch P.data).secondForm_initial P.zero P.smooth P.data_eq (mem_univ x)]
  rfl

theorem form_eq : P.surface.b = RicciCoordinates.field k := by
  funext x
  apply ContinuousLinearMap.coe_injective
  apply (RicciCoordinates.basis 3).ext
  intro i
  apply ContinuousLinearMap.coe_injective
  apply (RicciCoordinates.basis 3).ext
  intro j
  simp only [RicciCoordinates.basis_apply]
  exact (P.second x i j).trans (RicciCoordinates.form_axis _ i j).symm

end Initial
end Curvature.Einstein.CanonicalSlab
