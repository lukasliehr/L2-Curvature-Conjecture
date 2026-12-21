import Curvature.Parabolic.Fourier.Components.Arrays
import Curvature.Parabolic.Fourier.Basic

/-!
# Assembly and disassembly in the exact Hilbert norm

There is no loss from counting coordinates when the input carries
the Euclidean square-sum norm. The continuous representative and
projection statements use the same maps as the norm equalities.
-/

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal Real Topology InnerProductSpace SchwartzMap LineDeriv BoundedContinuousFunction
noncomputable section

namespace Curvature.Parabolic
open Sobolev (Complexified Hs Domain weight weight_pos axis)
open Sobolev.Complexified (realPart embed ofPair)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {s : ℝ} {d : ℕ} {ι : Type*} [Fintype ι]
local notation "Arr" => EuclideanSpace ℝ ι


def assemble (s : ℝ) (d : ℕ) (ι : Type*) [Fintype ι] :
    (ι → Hs.realSpace s d ℝ) →L[ℝ] Hs.realSpace s d (EuclideanSpace ℝ ι) :=
  ∑ i, (map s d (slot i)).comp (ContinuousLinearMap.proj i)

theorem disassemble_assemble (s : ℝ) (d : ℕ) (ι : Type*) [Fintype ι]
    (f : ι → Hs.realSpace s d ℝ) : disassemble s d ι (assemble s d ι f) = f := by
  classical
  funext j
  rw [assemble,sum_apply,map_sum,Finset.sum_apply]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,slot_disassemble]
  simp

theorem assemble_disassemble (s : ℝ) (d : ℕ) (ι : Type*) [Fintype ι]
    (f : Hs.realSpace s d (EuclideanSpace ℝ ι)) : assemble s d ι (disassemble s d ι f) = f :=
  disassemble_injective _ _ _ (disassemble_assemble ..)

theorem assemble_norm_sq (s : ℝ) (d : ℕ) (ι : Type*) [Fintype ι]
    (f : ι → Hs.realSpace s d ℝ) :
    ‖assemble s d ι f‖^2 = ∑ i, ‖f i‖^2 := by
  rw [disassemble_norm_sq,disassemble_assemble]

theorem assemble_value (hs : (d:ℝ)/2 < s) (ι : Type*) [Fintype ι]
    (f : ι → Hs.realSpace s d ℝ) (x : Domain d) (i : ι) :
    Hs.realRepresentative (assemble s d ι f) x i = Hs.realRepresentative (f i) x := by
  rw [← disassemble_value hs,disassemble_assemble]

theorem disassemble_norm_le (f : Hs.realSpace s d Arr) (i : ι) :
    ‖disassemble s d ι f i‖ ≤ ‖f‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [disassemble_norm_sq s d ι f]
  exact Finset.single_le_sum (f := fun j => ‖disassemble s d ι f j‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

def assemblyEquiv (s : ℝ) (d : ℕ) (ι : Type*) [Fintype ι] :
    PiLp 2 (fun _ : ι => Hs.realSpace s d ℝ) ≃ₗᵢ[ℝ] Hs.realSpace s d (EuclideanSpace ℝ ι) where
  toFun f := assemble s d ι f.ofLp
  invFun u := WithLp.toLp 2 (disassemble s d ι u)
  left_inv f := by simp only [disassemble_assemble,WithLp.toLp_ofLp]
  right_inv u := assemble_disassemble ..
  map_add' f g := map_add _ _ _
  map_smul' c f := map_smul _ _ _
  norm_map' f := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖assemble s d ι f.ofLp‖^2 = ‖f‖^2
    rw [assemble_norm_sq,PiLp.norm_sq_eq_of_L2]

theorem disassemble_lower {s t : ℝ} (h : s ≤ t)
    (u : Hs.realSpace t d Arr) (i : ι) :
    disassemble s d ι (realLower h d Arr u) i = realLower h d ℝ (disassemble t d ι u i) := by
  apply Subtype.ext
  apply Hs.frequency_ext
  refine (disassemble_frequency _ i).trans
    (EventuallyEq.trans ?_ ((realLower_frequency h _).trans (disassemble_frequency u i)).symm)
  exact (realLower_frequency h u).mono fun _ hz => congrArg (Components.lift (EuclideanSpace.proj i)) hz

theorem assemble_lower {s t : ℝ} (h : s ≤ t) (u : ι → Hs.realSpace t d ℝ) :
    realLower h d Arr (assemble t d ι u) = assemble s d ι (fun i => realLower h d ℝ (u i)) := by
  apply disassemble_injective
  funext i
  rw [disassemble_lower,disassemble_assemble,disassemble_assemble]

end Curvature.Parabolic
