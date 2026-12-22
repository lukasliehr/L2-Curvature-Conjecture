import Curvature.Initial.ShellEquation.Charts
import Curvature.Initial.ShellAngular.Chain

/-!
# Smooth parameter slices and commuting derivatives

Use the open product of the rotation ball with the time and space
strip. Permuting two constant directions on this product commutes a
parameter derivative with a time or horizontal derivative.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ShellEquation
open Parabolic.Graph (Field Ambient Label Plane Φ point pointMap slope strip)
open Parabolic.Interior (Event D dt)
open Parabolic.Interior.Mixed (MatrixField principal drift)
open Local.Rotation (Index)
open Local (rotate)
open RotationCharts (Q)
open Strip (Uniform)
open Sobolev (axis directional)
open ShellAngular (family r v)
open OverlapCoefficients (Domain chartA chartF)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {η d CL CG : ℝ} {g k : Field} {i : Index} {l : Plane} {x : Event}

abbrev Family := Plane → Event → ℝ

def Smooth (u : Family) := ContDiffOn ℝ ∞ (Function.uncurry u) (Λ ×ˢ Ω)

def param (j : Fin 2) (u : Family) (l : Plane) (x : Event) :=
  fderiv ℝ (fun m => u m x) l (axis j)

def space (q : Event) (u : Family) (l : Plane) (x : Event) := fderiv ℝ (u l) x q

def base (U : Uniform η d CL CG g k) (i : Index) (l : Plane) (x : Event) :=
  r U i x l

theorem smooth_base (U : Uniform η d CL CG g k) (i : Index) : Smooth (base U i) := by
  refine ((family U i).regularity.1.mono
    (show Λ ×ˢ Ω ⊆ Parabolic.Pointwise.strip (-2) 2 (family U i).Λ from
      fun _ hz => ⟨hz.1,Ioo_subset_Icc_self hz.2.1,hz.2.2⟩)).congr ?_
  exact fun z _ => ShellAngular.r_value U i z.2 z.1

theorem prod_open : IsOpen (Λ ×ˢ Ω) := open_chart.prod opened

namespace Smooth
variable {u : Family} (h : Smooth u)
include h

theorem event (hl : l ∈ Λ) : ContDiffOn ℝ ∞ (u l) Ω :=
  ContDiffOn.comp (g := Function.uncurry u) (f := fun z => (l,z)) (show ContDiffOn ℝ ∞ (Function.uncurry u) (Λ ×ˢ Ω) from h)
    (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨hl,hx⟩)

theorem angle (hx : x ∈ Ω) : ContDiffOn ℝ ∞ (fun l => u l x) Λ :=
  ContDiffOn.comp (g := Function.uncurry u) (f := fun m => (m,x)) (show ContDiffOn ℝ ∞ (Function.uncurry u) (Λ ×ˢ Ω) from h)
    (contDiffOn_id.prodMk contDiffOn_const) (fun _ hl => ⟨hl,hx⟩)

theorem diff {z : Plane × Event} (hz : z ∈ Λ ×ˢ Ω) :
    DifferentiableAt ℝ (Function.uncurry u) z :=
  ((show ContDiffOn ℝ ∞ (Function.uncurry u) (Λ ×ˢ Ω) from h).contDiffAt
    (prod_open.mem_nhds hz)).differentiableAt (by simp)

theorem par_eq (j : Fin 2) :
    EqOn (Function.uncurry (param j u)) (directional [(axis j,0)] (Function.uncurry u))
      (Λ ×ˢ Ω) := by
  intro z hz
  exact DFunLike.congr_fun ((h.diff hz).hasFDerivAt.comp z.1
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)).fderiv (axis j)

theorem space_eq (q : Event) :
    EqOn (Function.uncurry (space q u)) (directional [(0,q)] (Function.uncurry u))
      (Λ ×ˢ Ω) := by
  intro z hz
  exact DFunLike.congr_fun ((h.diff hz).hasFDerivAt.comp z.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)).fderiv q

theorem derivative (q : Plane × Event) :
    ContDiffOn ℝ ∞ (directional [q] (Function.uncurry u)) (Λ ×ˢ Ω) :=
  (ContDiffOn.fderiv_of_isOpen h prod_open (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply
    contDiffOn_const

theorem par (j : Fin 2) : Smooth (param j u) :=
  (h.derivative (axis j,0)).congr (h.par_eq j)

theorem event_partial (q : Event) : Smooth (space q u) :=
  (h.derivative (0,q)).congr (h.space_eq q)

theorem commute (j : Fin 2) (q : Event) (hl : l ∈ Λ) (hx : x ∈ Ω) :
    param j (space q u) l x = space q (param j u) l x := by
  have hh : (l,x) ∈ Λ ×ˢ Ω := ⟨hl,hx⟩
  have he := (h.space_eq q).eventuallyEq_of_mem (prod_open.mem_nhds hh)
  have he' := (h.par_eq j).eventuallyEq_of_mem (prod_open.mem_nhds hh)
  have hs : ContDiffOn ℝ (2 : ℕ) (Function.uncurry u) (Λ ×ˢ Ω) :=
    ContDiffOn.of_le h (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
  have hm := Sobolev.directional_perm prod_open hs (by simp)
    (List.Perm.swap ((0:Plane),q) (axis j,(0:Event)) []) hh
  exact ((h.event_partial q).par_eq j hh).trans
    ((DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) (axis j,0)).trans
      (hm.trans ((DFunLike.congr_fun (he'.fderiv_eq (𝕜 := ℝ)) (0,q)).symm.trans
        ((h.par j).space_eq q hh).symm)))

end Smooth

theorem second_eq (U : Uniform η d CL CG g k) (i : Index) (hl : l ∈ Λ) (j k' : Fin 2) :
    EqOn (param k' (param j (base U i)) l) (ShellAngular.second U i l j k') Ω := by
  intro x hx
  have hh := ((smooth_base U i).angle hx).contDiffAt (open_chart.mem_nhds hl)
  exact ShellAngular.derivative hh (axis k') (axis j)

end Curvature.Initial.ShellEquation
