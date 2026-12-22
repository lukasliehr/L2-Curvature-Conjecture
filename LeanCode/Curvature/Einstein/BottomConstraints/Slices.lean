import Curvature.Einstein.BottomConstraints.Block

/-!
# Second form along each spatial inclusion

For `st:fd029-7:bottom-constraints` the point map has spatial
differential equal to the linear inclusion at every time. The
normal is differentiated on the slice itself, and the connection
can be computed in any ambient metric extension.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.BottomConstraints

open CanonicalData (sliceIn sliceIn_axis)
open Sobolev (axis)

variable {s t : ℝ} {U : Set SpatialVector} {n : X → ℝ} {g : X → Sym 3} {x : SpatialVector}

theorem inclusion_derivative (t : ℝ) (x : SpatialVector) : HasFDerivAt (point t) sliceIn x := by
  have he : point t = fun y => point t 0 + sliceIn y := by
    funext y
    ext i
    cases i using Fin.cases <;> simp
  rw [he]
  exact sliceIn.hasFDerivAt.const_add _

namespace NormalExtension

variable (A : NormalExtension s U n g)

theorem normal_derivative (d : Data s U n g) (ht : t ∈ Icc 0 s) (hx : x ∈ U)
    (hv : point t x ∈ A.V) :
    fderiv ℝ (normal n ∘ point t) x = (fderiv ℝ (normal A.N) (point t x)).comp sliceIn := by
  have he : normal n ∘ point t =ᶠ[𝓝 x] normal A.N ∘ point t := by
    filter_upwards [d.openSet.mem_nhds hx,(inclusion_derivative t x).continuousAt
      (A.openSet.mem_nhds hv)] with y hy hy'
    simp only [Function.comp_apply,normal,A.lapse_eq ⟨mem_domain.mpr ⟨ht,hy⟩,hy'⟩]
  have hs : ContDiffOn ℝ ∞ (normal A.N) A.V :=
    (A.lapse.inv fun y hy => (A.positive y hy).ne').smul contDiffOn_const
  have hd := (hs.contDiffAt (A.openSet.mem_nhds hv)).differentiableAt (by simp)
  exact he.fderiv_eq.trans (hd.hasFDerivAt.comp x (inclusion_derivative t x)).fderiv

theorem second_slice (d : Data s U n g) (ht : t ∈ Icc 0 s) (hx : x ∈ U)
    (hv : point t x ∈ A.V) (i j : Fin 3) :
    second (domain s U) n g (point t x) i j =
      -ambient n g (point t x) (fderiv ℝ (normal n ∘ point t) x (axis i) +
        Chart.christoffel (ambient A.N A.G) (point t x) (axis i.succ)
          (normal n (point t x))) (axis j.succ) := by
  have hz : point t x ∈ domain s U ∩ A.V := ⟨mem_domain.mpr ⟨ht,hx⟩,hv⟩
  have hn : normal A.N (point t x) = normal n (point t x) := by
    rw [normal,normal,A.lapse_eq hz]
  rw [A.normal_derivative d ht hx hv,ContinuousLinearMap.comp_apply,sliceIn_axis,
    A.second_eq d hz,A.agree hz,hn]

end NormalExtension

theorem Data.second_form (d : Data s U n g) {V : Set X} {m : X → Chart.Form X}
    (hm : Chart.IsMetricOn m V) (he : EqOn m (ambient n g) (domain s U ∩ V))
    (ht : t ∈ Icc 0 s) (hx : x ∈ U) (hv : point t x ∈ V) (i j : Fin 3) :
    second (domain s U) n g (point t x) i j =
      -m (point t x) (fderiv ℝ (normal n ∘ point t) x (axis i) +
        Chart.christoffel m (point t x) (axis i.succ) (normal n (point t x))) (axis j.succ) := by
  have hz := mem_domain.mpr (And.intro ht hx)
  obtain ⟨A,ha⟩ := d.extension hz
  have hc : EqOn (Chart.christoffel m) (Chart.christoffel (ambient A.N A.G))
      (domain s U ∩ (V ∩ A.V)) :=
    hm.christoffel_eqOn A.metric (d.unique.inter (hm.isOpen.inter A.openSet))
      (fun _ h => h.2.1) (fun _ h => h.2.2)
      (fun _ h => (he ⟨h.1,h.2.1⟩).trans (A.agree ⟨h.1,h.2.2⟩).symm)
  rw [hc ⟨hz,hv,ha⟩,he ⟨hz,hv⟩]
  exact A.second_slice d ht hx ha i j

end Curvature.Einstein.BottomConstraints
