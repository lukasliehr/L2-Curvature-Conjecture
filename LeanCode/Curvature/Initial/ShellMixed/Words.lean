import Curvature.Initial.ShellAngular.Basic
import Curvature.Initial.InverseJets
import Curvature.Parabolic.Interior.Mixed

/-!
# Separating parameter slots from the ordered space and time derivatives
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ShellMixed
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ strip)
open Parabolic.Interior (Event Q Elliptic)
open Parabolic.Interior.Mixed (Letter Word jet)
open Sobolev (directional axis)
open OverlapCylinder (ℓ ell_pos)
open Local.Rotation (Index)
open InverseJets (Target Slot space marked Restricted)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

def axisST (i : Letter) : Target := (0,Parabolic.Interior.Mixed.direction i)
def axisP (i : Fin 2) : Target := (axis i,0)

theorem separate (l : List InverseJets.Slot) :
    ∃ (s : Word) (p : List (Fin 2)), (l.map space).Perm (s.map axisST ++ p.map axisP) ∧
      s.length + p.length = l.length ∧ p.length = (l.map marked).sum := by
  induction l with
  | nil => exact ⟨[],[],List.Perm.refl _,rfl,rfl⟩
  | cons i l ih =>
    obtain ⟨s,p,hp,hn,hm⟩ := ih
    rcases i with i|_|i
    · refine ⟨s,i::p,((hp.cons (axisP i)).trans List.perm_middle.symm),?_,?_⟩
      · simp only [List.length_cons]; omega
      simp only [List.map_cons,List.sum_cons,marked,List.length_cons]; omega
    · refine ⟨none::s,p,hp.cons (axisST none),?_,?_⟩
      · simp only [List.length_cons]; omega
      simpa only [List.map_cons,List.sum_cons,marked,zero_add] using hm
    · refine ⟨some i::s,p,hp.cons (axisST (some i)),?_,?_⟩
      · simp only [List.length_cons]; omega
      simpa only [List.map_cons,List.sum_cons,marked,zero_add] using hm

theorem ordered {Ω : Set Target} {u : Target → ℝ} {y : Target} (ho : IsOpen Ω)
    (hu : ContDiffOn ℝ ∞ u Ω) (hy : y ∈ Ω) {n : ℕ} (a : Fin n → InverseJets.Slot) :
    ∃ (s : Word) (p : List (Fin 2)), s.length + p.length = n ∧
      p.length = ∑ i, marked (a i) ∧
      iteratedFDeriv ℝ n u y (space ∘ a) =
        directional (s.map axisST ++ p.map axisP) u y := by
  obtain ⟨s,p,hp,hn,hm⟩ := separate (List.ofFn a)
  rw [List.length_ofFn] at hn
  rw [List.map_ofFn,Function.comp_def,Fin.sum_ofFn] at hm
  rw [List.map_ofFn] at hp
  have hh : ContDiffOn ℝ n u Ω :=
    hu.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
  have he := Sobolev.directional_eq_iteratedFDeriv ho hh le_rfl (space ∘ a) hy
  exact ⟨s,p,hn,hm,he.symm.trans (Sobolev.directional_perm ho hh
    (by rw [List.length_ofFn]) hp hy)⟩

end Curvature.Initial.ShellMixed
