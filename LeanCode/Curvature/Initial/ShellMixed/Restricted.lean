import Curvature.Initial.ShellMixed.Slices
import Curvature.Initial.ShellEquation.Slices

/-!
# The height jet with at most two parameter slots in any order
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

open ShellEquation (Ω Λ prod_open)
open ShellAngular (family r v second)

variable {η d CL CG : ℝ} {g k : Field} (U : Strip.Uniform η d CL CG g k)
    (i : Index) {a : Plane} {z : Event}

theorem order_two (ha : a ∈ Λ) (hz : z ∈ Ω) (j l : Fin 2) (s : Word) :
    jet s (fun y => directional [axis l, axis j] (r U i y) a) z =
      jet s (second U i a j l) z := by
  apply jet_congr
  exact (ShellEquation.second_eq U i ha j l).eventuallyEq_of_mem (ShellEquation.opened.mem_nhds hz)

theorem restricted (ha : a ∈ Λ) (hz : z ∈ Ω)
    {n : ℕ} {B : ℝ}
    (h₀ : ∀ s : Word, s.length ≤ n → |jet s (fun y => r U i y a) z| ≤ B)
    (h₁ : ∀ j, ∀ s : Word, s.length ≤ n → |jet s (v U i a j) z| ≤ B)
    (h₂ : ∀ j l, ∀ s : Word, s.length ≤ n → |jet s (second U i a j l) z| ≤ B) :
    Restricted (iteratedFDeriv ℝ n (family U i).value (a,z)) B := by
  intro b hb
  have hh : ContDiffOn ℝ ∞ (family U i).value (Λ ×ˢ Ω) :=
    (family U i).regularity.1.mono fun _ hy => ⟨hy.1,Ioo_subset_Icc_self hy.2.1,hy.2.2⟩
  have hy : (a,z) ∈ Λ ×ˢ Ω := ⟨ha,hz⟩
  obtain ⟨s,p,hlen,hcnt,he⟩ := ordered prod_open hh hy b
  rw [he,slices prod_open hh _ _ hy]
  simp_rw [← ShellAngular.r_value]
  have hs : s.length ≤ n := by omega
  have hp := hcnt.trans_le hb
  rcases p with _|⟨j,_|⟨l,_|⟨m,p⟩⟩⟩
  · exact h₀ s hs
  · exact h₁ j s hs
  · rw [show [j,l].map axis = [axis j,axis l] from rfl,order_two U i ha hz l j s]
    exact h₂ l j s hs
  · simp only [List.length_cons] at hp
    omega

end Curvature.Initial.ShellMixed
