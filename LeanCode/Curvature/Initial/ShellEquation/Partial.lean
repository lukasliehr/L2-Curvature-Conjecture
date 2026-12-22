import Curvature.Initial.ShellEquation.Slices
import Curvature.Initial.ShellComposition.Smooth

/-!
# Parameter derivatives of scalar products, sums and graph jets

In the second pass through the equation a first variation is
itself a smooth family. The directional identities below include
both the time slot and every ordered Hessian entry.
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

open Parabolic.Interior.Mixed (Letter Word jet)
open ShellComposition (J)
variable {j m : Fin 2} {u : Family} {h : Event → ℝ}

structure Partial (l : Plane) (j : Fin 2) (f : Plane → ℝ) (v : ℝ) : Prop where
  diff : DifferentiableAt ℝ f l
  eq : fderiv ℝ f l (axis j) = v

namespace Partial
variable {f g : Plane → ℝ} {a b : ℝ}

theorem congr (hf : Partial l j f a) (he : f =ᶠ[𝓝 l] g) : Partial l j g a :=
  ⟨hf.diff.congr_of_eventuallyEq he.symm, by rw [he.symm.fderiv_eq,hf.eq]⟩

theorem unique (hf : Partial l j f a) (hg : Partial l j g b)
    (he : f =ᶠ[𝓝 l] g) : a = b :=
  ((hf.congr he).eq.symm.trans hg.eq)

theorem replace (hf : Partial l j f a) (he : a = b) : Partial l j f b :=
  ⟨hf.diff,hf.eq.trans he⟩

theorem add (hf : Partial l j f a) (hg : Partial l j g b) :
    Partial l j (fun y => f y + g y) (a+b) := by
  refine ⟨hf.diff.add hg.diff,?_⟩
  rw [fderiv_fun_add hf.diff hg.diff,_root_.add_apply,hf.eq,hg.eq]

theorem mul (hf : Partial l j f a) (hg : Partial l j g b) :
    Partial l j (fun y => f y * g y) (a * g l + f l * b) := by
  refine ⟨hf.diff.mul hg.diff,?_⟩
  change fderiv ℝ (f*g) l (axis j) = _
  rw [fderiv_mul hf.diff hg.diff,_root_.add_apply,_root_.smul_apply,_root_.smul_apply,
    hf.eq,hg.eq,smul_eq_mul,smul_eq_mul]
  ring

theorem sum {ι : Type} [Fintype ι] {f : ι → Plane → ℝ} {a : ι → ℝ}
    (h : ∀ i, Partial l j (f i) (a i)) :
    Partial l j (fun y => ∑ i, f i y) (∑ i, a i) := by
  refine ⟨DifferentiableAt.fun_sum fun i _ => (h i).diff,?_⟩
  rw [fderiv_fun_sum (fun i _ => (h i).diff),_root_.sum_apply]
  exact Finset.sum_congr rfl fun i _ => (h i).eq

end Partial

structure Variation (u : Family) (v : Event → ℝ) (l : Plane) (j : Fin 2) : Prop where
  regular : Smooth u
  inside : l ∈ Λ
  value : EqOn (param j u l) v Ω

namespace Variation
variable (hU : Variation u h l j)
include hU

theorem smooth : ContDiffOn ℝ ∞ h Ω :=
  ((hU.regular.par j).event hU.inside).congr hU.value.symm

theorem derivative (hx : x ∈ Ω) : Partial l j (fun y => u y x) (h x) :=
  ⟨((hU.regular.angle hx).contDiffAt (open_chart.mem_nhds hU.inside)).differentiableAt
    (by simp),hU.value hx⟩

theorem space_derivative (q : Event) : Variation (space q u) (fun x => fderiv ℝ h x q) l j := by
  refine ⟨hU.regular.event_partial q,hU.inside,fun x hx => ?_⟩
  exact (hU.regular.commute j q hU.inside hx).trans (DFunLike.congr_fun
    ((hU.value.eventuallyEq_of_mem (opened.mem_nhds hx)).fderiv_eq (𝕜 := ℝ)) q)

theorem time (hx : x ∈ Ω) : Partial l j (fun y => dt (u y) x) (dt h x) :=
  (hU.space_derivative (1,0)).derivative hx

theorem gradient (hx : x ∈ Ω) (a : Fin 2) : Partial l j (fun y => D (u y) x a) (D h x a) := by
  rw [Parabolic.Interior.Mixed.first_eq opened hU.smooth hx]
  refine ((hU.space_derivative (0,axis a)).derivative hx).congr ?_
  filter_upwards [open_chart.mem_nhds hU.inside] with m hm
  exact (Parabolic.Interior.Mixed.first_eq opened (hU.regular.event hm) hx a).symm

theorem component (hx : x ∈ Ω) (o : Letter) : Partial l j (fun y => J o (u y) x) (J o h x) := by
  cases o with
  | none => exact hU.derivative hx
  | some a => exact hU.gradient hx a

theorem hessian (hx : x ∈ Ω) (a b : Fin 2) :
    Partial l j (fun y => D (D (u y)) x a b) (D (D h) x a b) := by
  rw [Parabolic.Interior.Mixed.second_eq opened hU.smooth hx]
  refine (((hU.space_derivative (0,axis b)).space_derivative (0,axis a)).derivative hx).congr ?_
  filter_upwards [open_chart.mem_nhds hU.inside] with m hm
  exact (Parabolic.Interior.Mixed.second_eq opened (hU.regular.event hm) hx a b).symm

end Variation
end Curvature.Initial.ShellEquation
