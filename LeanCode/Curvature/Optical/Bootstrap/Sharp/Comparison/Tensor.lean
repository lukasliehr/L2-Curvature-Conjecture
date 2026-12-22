import Curvature.Optical.Bootstrap.Sharp.Comparison.Energy
import Curvature.Optical.Bootstrap.Joint

/-!
# Tensor representatives of the differentiated lists

For `st:a16-sharp:main`, insert the derivative index before the
old word and invert the frame. On a smooth original field this
returns the actual covariant gradient of the lapse-weighted field.
The same map transports the weak time equation on arbitrary lists.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.SharpEstimate

open Sharp (X Cutoff slab)
open Sharp.Frame (basis components ListSpace SlabField Slab Smooth)
open Heat (Profiles)
open Sobolev (Gradient axis)
open Resolvent (gradientWords gradientEnergy)
open Massive.EnergySpace (unframe)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {r : ℕ} {z : PlaneEvent}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

local notation "W" => Gradient 2 (ListSpace (0+r))
local notation "e" => A.planar.e (Prod.fst z) (Prod.snd z)

def physical (P : PlaneEvent → W) : SlabField 0 (r+1) :=
  decode A (q := r+1) (gradientWords (0+r) ∘ P)

theorem physical_entries (P : PlaneEvent → W) :
    EqOn (A.planar.entries (physical A P)) (gradientWords (0+r) ∘ P) (Planar.strip s) :=
  fun _ hz => decode_entries A (q := r+1) _ hz

theorem physical_borel {P : PlaneEvent → W} (hp : StronglyMeasurable P) :
    Sharp.Interface.Borel (Slab.field (T := s) (physical A P)) :=
  decode_borel A (q := r+1) ((gradientWords (0+r)).continuous.comp_stronglyMeasurable hp)

theorem physical_strong {P : PlaneEvent → W} (hp : StronglyMeasurable P) :
    StronglyMeasurable (fun z => components basis 0 (r+1) (physical A P z)) :=
  decode_strong A (q := r+1) ((gradientWords (0+r)).continuous.comp_stronglyMeasurable hp)

theorem physical_gradient {U : SlabField 0 r} (hu : Smooth s U) (hz : z ∈ Planar.strip s) :
    physical A (Resolvent.gradient A (A.setting.list U)) z =
      A.setting.gradient (A.setting.n • U) hz.1 z.2 := by
  let L := A.family.leaf ⟨z.1,hz.1⟩
  let F : SlabField 0 r := A.setting.n • U
  have hf : Smooth s F := by
    intro I J
    simp only [F,Pi.smul_apply',map_smul,Pi.smul_apply,smul_eq_mul]
    exact A.setting.n_smooth.mul (hu I J)
  have he : A.setting.n • A.setting.list U = A.setting.list F := by
    funext y
    simp only [F,Hodge.Setting.list,Pi.smul_apply',map_smul]
  suffices h : ∀ i, Tensor.insert 0 (basis i) (physical A (Resolvent.gradient A (A.setting.list U)) z) =
      Tensor.insert 0 (basis i) (A.setting.gradient (A.setting.n • U) hz.1 z.2) by
    apply (Tensor.components basis 0 (r+1)).injective
    funext ij
    have ht := congrArg (fun T => Tensor.components basis 0 r T (ij.1,Fin.tail ij.2)) (h (ij.2 0))
    simpa only [Tensor.insert_basis,Fin.cons_self_tail] using ht
  intro i
  rw [physical,derivative_slot A _ hz,Hodge.Geometry.gradient,SectionCurl.spatial_insert]
  apply (components e 0 r).injective
  rw [inverseFrame_apply A hz,Resolvent.gradient,he]
  have hd := L.spatial_apply (hf.slice hz.1) z.2 (basis i)
  refine Eq.trans ?_ hd.symm
  rw [← CutTrace.coefficient_axis A.setting hz i,map_sum]
  change (∑ j, A.family.g z (axis i) (A.family.e z.1 z.2 j) •
    Massive.FaceTraces.Inputs.grad A.setting (A.setting.list F) z j) = _
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,CutTrace.coefficient,Energy.basis_axis]
  rfl

variable {F : PlaneEvent → ListSpace (0+r)} {P G : PlaneEvent → Gradient 2 (ListSpace (0+r))}

theorem physical_time (d : Joint.Decomposition A F P G) :
    Planar.WeakTime s A.planar.B (physical A P)
      (physical A (Resolvent.gradient A F) - physical A G) := by
  let J := (gradientWords (0+r)).toContinuousLinearEquiv.toContinuousLinearMap
  have hw : Hodge.WeakTime s (gradientWords (0+r) ∘ P)
      (gradientWords (0+r) ∘ (Resolvent.gradient A F - G)) :=
    Sobolev.HasWeakDeriv.postcomp d.weak J
  have he : physical A (Resolvent.gradient A F) - physical A G =
      physical A (Resolvent.gradient A F - G) := by
    funext y
    simp only [physical,decode,Function.comp_apply,Pi.sub_apply,map_sub]
  rw [he]
  exact weak_time A (q := r+1) hw

end Curvature.Optical.Bootstrap.SharpEstimate
