import Curvature.Optical.Bootstrap.Resolvent.Comparison
import Curvature.Optical.Bootstrap.Energy
import Curvature.Optical.Planar.Norms

/-!
# Jointly Borel tensors from parallel lists

For `st:a16-sharp:main`, invert the prescribed frame on the closed
strip. Extend the resulting tensor by zero elsewhere. Its coordinates
are finite sums of smooth frame coefficients times the input list,
so no regularity of that list beyond measurability is required.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.SharpEstimate

open Sharp (X Cutoff slab)
open Sharp.Frame (basis components components_append ListSpace Word SlabField Smooth)
open Heat (Profiles)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {q : ℕ} {z : PlaneEvent}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

local notation "D" => Planar.strip s
local notation "V" => ListSpace (0+q)
local notation "e" => A.planar.e (Prod.fst z) (Prod.snd z)

open scoped Classical in
def inverseFrame (q : ℕ) (z : PlaneEvent) : ListSpace (0+q) →ₗ[ℝ] Tensor X 0 q :=
  if z ∈ D then (components (A.planar.e z.1 z.2) 0 q).symm.toLinearMap else 0

def decode (u : PlaneEvent → V) : SlabField 0 q := fun z => inverseFrame A q z (u z)

theorem inverseFrame_apply (hz : z ∈ D) (v : V) :
    components e 0 q (inverseFrame A q z v) = v := by
  rw [inverseFrame,if_pos hz]
  exact LinearEquiv.apply_symm_apply _ _

theorem decode_entries (u : PlaneEvent → V) (hz : z ∈ D) :
    A.planar.entries (decode A u) z = u z :=
  inverseFrame_apply A hz _

theorem decode_list (u : PlaneEvent → V) (hz : z ∈ D) :
    A.setting.list (decode A u) z = u z :=
  decode_entries A u hz

theorem decode_ae (u : PlaneEvent → V) : A.planar.entries (decode A u) =ᵐ[slab s] u :=
  (RaySup.mem_strip s).mono fun _ hz => decode_entries A u hz

theorem decode_mem {u : PlaneEvent → V} (hu : MemLp u 2 (slab s)) :
    MemLp (A.planar.entries (decode A u)) 2 (slab s) :=
  hu.ae_eq (decode_ae A u).symm

theorem inverseFrame_smooth (v : V) : Smooth s (fun z => inverseFrame A q z v) := by
  intro I J
  simp_rw [fun z : PlaneEvent => Tensor.components_transition
    (A.planar.e z.1 z.2) basis (inverseFrame A q z v) I J]
  refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
  refine ((contDiffOn_prod fun _ _ => A.planar.smooth_transition _ _).mul
    (contDiffOn_prod fun _ _ => A.planar.smooth_dual _ _)).mul ?_
  refine (contDiffOn_const (c := v (Fin.append i j))).congr ?_
  intro z hz
  rw [← components_append,inverseFrame_apply A hz]

def coordinate (I : Word 0) (J : Word q) (z : PlaneEvent) : V →ₗ[ℝ] ℝ :=
  ((LinearMap.proj (I,J)).comp (Tensor.components basis 0 q).toLinearMap).comp (inverseFrame A q z)

theorem coordinate_smooth (I : Word 0) (J : Word q) (v : V) :
    ContDiffOn ℝ ∞ (fun z => coordinate A I J z v) D :=
  inverseFrame_smooth A v I J

theorem coordinate_measurable (I : Word 0) (J : Word q) (v : V) :
    Measurable (fun z => coordinate A I J z v) := by
  classical
  have he : ContinuousOn (fun z => coordinate A I J z v) Dᶜ := by
    refine (continuousOn_const (c := (0:ℝ))).congr ?_
    intro z hz
    change Tensor.components basis 0 q (inverseFrame A q z v) (I,J) = 0
    rw [inverseFrame,if_neg hz,LinearMap.zero_apply,map_zero,Pi.zero_apply]
  simpa only [piecewise_same] using
    (coordinate_smooth A I J v).continuousOn.measurable_piecewise he
      (measurableSet_Icc.prod MeasurableSet.univ)

theorem expand (L : V →ₗ[ℝ] ℝ) (v : V) :
    ∑ i, L (EuclideanSpace.basisFun (Word (0+q)) ℝ i) • v i = L v := by
  let b := EuclideanSpace.basisFun (Word (0+q)) ℝ
  have he := congrArg L (b.sum_repr v)
  rw [map_sum] at he
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
  rw [map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  rfl

theorem decode_coordinate {u : PlaneEvent → V} (hu : StronglyMeasurable u)
    (I : Word 0) (J : Word q) :
    Measurable (fun z => Tensor.components basis 0 q (decode A u z) (I,J)) := by
  change Measurable (fun z => coordinate A I J z (u z))
  rw [← funext (fun z => expand (coordinate A I J z) (u z))]
  exact Finset.measurable_fun_sum _ fun i _ =>
    (coordinate_measurable A I J _).smul ((PiLp.continuous_apply 2 _ i).measurable.comp hu.measurable)

theorem decode_strong {u : PlaneEvent → V} (hu : StronglyMeasurable u) :
    StronglyMeasurable (fun z => components basis 0 q (decode A u z)) := by
  have hm : Measurable (fun z => (components basis 0 q (decode A u z)).ofLp) :=
    measurable_pi_lambda _ fun w => decode_coordinate A hu
      ((Sharp.Frame.words 0 q).symm w).1 ((Sharp.Frame.words 0 q).symm w).2
  exact ((WithLp.measurable_toLp 2 _).comp hm).stronglyMeasurable

theorem decode_borel {u : PlaneEvent → V} (hu : StronglyMeasurable u) :
    Sharp.Interface.Borel (Sharp.Frame.Slab.field (T := s) (decode A u)) :=
  fun ij => (decode_coordinate A hu ij.1 ij.2).comp (Planar.Bands.restrict_measure s).measurable

end Curvature.Optical.Bootstrap.SharpEstimate
