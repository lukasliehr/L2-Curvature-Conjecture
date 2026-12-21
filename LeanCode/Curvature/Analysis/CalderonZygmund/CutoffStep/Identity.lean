import Curvature.Analysis.CalderonZygmund.CutoffStep.Algebra

/-!
# Freezing the localized gradient

For `st:cz-b:cutoff-step`, a symmetric array plus a product-rule
error is a genuine weak derivative on the whole space. The curl
only sees this error. Keep its nine contributions as whole columns
of the frozen Hessian.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ.CutoffStep
open Sobolev (Domain L2Class pairing axis)
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace
open Frozen (Data trace curl Rows)

variable {A : Mat 3 ℝ} {lam Λ : ℝ} (h : Data A lam Λ)

def contribution (E : X → Hessian) (a : Fin 3 × Fin 3) (x : X) :=
  column a.1 a.2 (h.action (fun y => curl A a.1 a.2 (E y)) x)

def correction (E : X → Hessian) : X → Hessian :=
  h.action (fun x => trace A (E x)) - E + ∑ a, contribution h E a

theorem columns (E : X → Hessian) (i j : Fin 3) (x : X) :
    (∑ a, contribution h E a) x (i,j) =
      ∑ k, h.action (fun y => curl A k j (E y)) x (i,k) := by
  let L : Hessian →L[ℂ] ℂ := EuclideanSpace.proj (i,j)
  rw [Finset.sum_apply]
  change L (∑ a, contribution h E a x) = _
  rw [map_sum,Fintype.sum_prod_type]
  simp [L,contribution,column]

theorem identity {v : Fin 3 → X → ℂ} {B E : X → Hessian}
    (hv : ∀ i, MemLp (v i) 2 volume) (hb : MemLp B 2 volume) (he : MemLp E 2 volume)
    (hd : Rows v (B+E)) (hs : ∀ x i j, B x (i,j) = B x (j,i)) :
    B =ᵐ[volume] h.action (fun x => trace A (B x)) + correction h E := by
  have ht : (fun y => trace A ((B+E) y)) =
      (fun y => trace A (B y)) + (fun y => trace A (E y)) :=
    funext fun _ => Frozen.trace_add _ _ _
  have hc (k j) : (fun y => curl A k j ((B+E) y)) = fun y => curl A k j (E y) := by
    funext y
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Pi.add_apply,PiLp.add_apply,hs y l j,add_sub_add_left_eq_sub]
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr
      (h.divergence hv (hb.add he) hd i)),
      h.action_add (Frozen.trace_mem A hb) (Frozen.trace_mem A he)] with x hx hx'
  apply PiLp.ext
  rintro ⟨i,j⟩
  have hh := hx i j
  simp only [ht,hc,hx'] at hh
  simp only [Pi.add_apply,PiLp.add_apply] at hh
  simp only [correction,Pi.add_apply,Pi.sub_apply,PiLp.add_apply,PiLp.sub_apply,columns]
  exact (eq_sub_of_add_eq hh).trans (by abel)

end Curvature.Elliptic.CZ.CutoffStep
