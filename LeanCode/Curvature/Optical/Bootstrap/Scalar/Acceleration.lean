import Curvature.Optical.Bootstrap.Scalar.Pair.Curvature
import Curvature.Optical.Bootstrap.Scalar.Acceleration.Entries
import Curvature.Optical.Bootstrap.Scalar.Acceleration.Norms
import Curvature.Optical.Bootstrap.Scalar.Acceleration.Spatial
import Curvature.Optical.Planar.Weak.Moving

/-!
# Weak time decomposition of the acceleration gradient

For step 3 of `st:fd112-2:scalar`, use the chosen Borel scalar
potential and its correction in the parallel-frame formula. Assemble
the four scalar test identities into a full tensor list and restore
the derivative index as the first slot.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.Scalar

open Sharp (X Cutoff slab)
open Sharp.Frame (ListSpace Word)
open Sobolev (L2Class Hs Gradient HasWeakDeriv)
open Heat (Profiles)
open Heat.Parameter (Time)
open Potential (parallelFrame)
open Resolvent (gradientWords gradientWords_apply)

variable {C : Cutoff} {p : Profiles} {K₀ h η s B : ℝ} {A : SmallFace C p K₀ h η s}
    {W : Time s → Hs.realSpace 1 2 X} {D : Time s → L2Class 2 X}
    {w₀ : Hs.realSpace (1/2) 2 X} {E : Time s → Hs.realSpace (1/2) 2 X}
    {w d e : PlaneEvent → X} (H : GraphPair.Solution A B W D w₀ E w d e)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 450000

private theorem gradient_entry (g : Gradient 2 (ListSpace 1)) (i j : Fin 2) :
    gradientWords 1 g ![i,j] = g i ![j] := by
  rw [show ![i,j] = (Fin.cons i ![j] : Word 2) from by funext k; fin_cases k <;> rfl]
  exact gradientWords_apply _ _ _

local notation "F" => A.setting.list A.setting.kappaBar

include H

theorem acceleration_words :
    Hodge.WeakTime s (gradientWords 1 ∘ primitive A w)
      (gradientWords 1 ∘ (Resolvent.gradient A F - error A e)) := by
  apply Planar.weak_list
  intro l
  have hl : l = ![l 0,l 1] := by funext k; fin_cases k <;> rfl
  have h := (parallelFrame A.broad).weak (potential_data H) (l 0) (l 1)
  refine h.congr ?_ ?_
  · filter_upwards with z
    rw [Function.comp_apply,hl,gradient_entry,primitive_entry]
    rfl
  rw [← Sharp.slab_open]
  filter_upwards [RaySup.mem_strip s] with z hz
  rw [Function.comp_apply,hl,gradient_entry,Pi.sub_apply,Pi.sub_apply,PiLp.sub_apply,PiLp.sub_apply,
    spatial_entry A hz,error_entry]
  rfl

theorem acceleration :
    Hodge.WeakTime s (primitive A w) (Resolvent.gradient A F - error A e) := by
  have he (u : Gradient 2 (ListSpace 1)) : pack (gradientWords 1 u) = u :=
    (gradientWords 1).symm_apply_apply _
  exact ((acceleration_words H).postcomp pack).congr
    (.of_forall fun _ => he _) (.of_forall fun _ => he _)

end Curvature.Optical.Bootstrap.Scalar
