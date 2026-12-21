import Curvature.Sequence.ControlledCover.Formula

/-!
# Continuity of the first covariant derivative

Apply the local frame expansion to a smooth tangent direction.
Each term is continuous by the scalar C¹ chain rule and the smooth
connection on a frame vector. In coordinates, testing constant
directions suffices for continuity in the finite-dimensional source.

See `st:higher-transfer:cover`.
-/

open Filter MeasureTheory Set Bundle FiberBundle Manifold IsManifold Module
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Sequence
open Harmonic (X)

local notation "I" => 𝓘(ℝ, X)
local notation "T" => TangentSpace I
local notation "R" => 𝓘(ℝ, ℝ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {V : M → Type*} [TopologicalSpace (TotalSpace B V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle B V] [VectorBundle ℝ B V]
    {D : CovariantDerivative I B V} {Z : ∀ x, V x} {U : Set M} {p : M}

namespace COne

variable [ContMDiffVectorBundle ∞ B V I] [FiniteDimensional ℝ B]
    (hd : Current.SmoothConnection D)
    (hZ : ContMDiff I ((I).prod 𝓘(ℝ,B)) 1 (T% Z))

include hd hZ

set_option backward.isDefEq.respectTransparency false in
theorem along_continuous {Y : ∀ q : M, T q} (ho : IsOpen U)
    (hY : ContMDiffOn I (I).tangent ∞ (T% Y) U) :
    ContinuousOn (fun x => TotalSpace.mk' B x (D Z x (Y x))) U := by
  intro p hp
  let e := trivializationAt B V p
  let b := finBasis ℝ B
  let A := U ∩ e.baseSet
  have ha : IsOpen A := ho.inter e.open_baseSet
  have hm : p ∈ A := ⟨hp,mem_baseSet_trivializationAt B V p⟩
  let s := e.localFrame b
  let f := fun i => LinearMap.piApply (e.localFrame_coeff I b i) Z
  let df (i : Fin (finrank ℝ B)) (x : M) := mvfderiv I (f i) x (Y x)
  have hc (i) : ContMDiffOn I R 1 (f i) A :=
    contMDiffOn_localFrame_coeff (e := e) b ha inter_subset_right hZ.contMDiffOn i
  have hf (i) : ContMDiffOn I R 0 (df i) A := contMDiffOn_zero_iff.mpr
    (scalar_continuous ha (hc i) (hY.continuousOn.mono inter_subset_left))
  have hs (i) : ContMDiffOn I ((I).prod 𝓘(ℝ,B)) ∞ (T% (s i)) A :=
    ((e.isLocalFrameOn_localFrame_baseSet I ∞ b).contMDiffOn i).mono inter_subset_right
  let F (i) := f i • Current.along D Y (s i) + df i • s i
  have hF (i) : ContMDiffOn I ((I).prod 𝓘(ℝ,B)) 0 (T% (F i)) A := by
    have H := Current.smooth_along D (hd A ha) (hs i) (hY.mono inter_subset_left)
    exact (((hc i).of_le zero_le_one).smul_section (H.of_le bot_le)).add_section
      ((hf i).smul_section ((hs i).of_le bot_le))
  have hsum := ContMDiffOn.sum_section (t := F) (s := Finset.univ) (fun i _ => hF i)
  apply ContinuousAt.continuousWithinAt
  refine (hsum.continuousOn.continuousAt (ha.mem_nhds hm)).congr_of_eventuallyEq ?_
  filter_upwards [ha.eventually_mem hm] with x hx
  apply congrArg (TotalSpace.mk' B x)
  rw [local_formula D hZ e b hx.2,sum_apply]
  exact Finset.sum_congr rfl fun _ _ => rfl

set_option backward.isDefEq.respectTransparency false in
theorem derivative_continuous :
    Continuous (fun x => TotalSpace.mk' (X →L[ℝ] B) x (D Z x)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  rw [continuousAt_hom_bundle (RingHom.id ℝ)]
  refine ⟨continuousAt_id,continuousAt_clm_apply.mpr fun v => ?_⟩
  let e := trivializationAt X (fun x : M => T x) p
  let c := trivializationAt B V p
  let Y : ∀ x : M, T x := fun x => e.symmL ℝ x v
  have hY : ContMDiffOn I (I).tangent ∞ (T% Y) e.baseSet := by
    rw [e.contMDiffOn_section_baseSet_iff]
    refine (contMDiffOn_const (c := v)).congr fun x hx => ?_
    exact (e.continuousLinearMapAt_apply_of_mem ℝ hx _).symm.trans
      (e.continuousLinearMapAt_symmL hx v)
  have hh := (along_continuous hd hZ e.open_baseSet hY).continuousAt
    (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt X (fun x : M => T x) p))
  have h := (FiberBundle.continuousAt_totalSpace B _).mp hh
  refine h.2.congr_of_eventuallyEq ?_
  filter_upwards [c.open_baseSet.eventually_mem (mem_baseSet_trivializationAt B V p)] with x hx
  exact c.continuousLinearMapAt_apply_of_mem ℝ hx _

end COne
end Curvature.Sequence
