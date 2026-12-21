import Curvature.Einstein.ConeUniqueness.Domain
import Curvature.Einstein.Frozen.Classical

/-!
# Reduction before reflecting time

For `st:a3-end-wave:cones`, store the derivative in the original time
coordinate in the velocity row. The open-side mixed derivative identity
continues to a face by symmetry of the second within-derivative.
-/

open Filter Module Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Cone
open Wave (Eucl Point)
open Sobolev (axis)

open Frozen (State)

abbrev Inputs (q : ℕ) := Eucl q × (Fin 4 → Eucl q)
abbrev Lower (q : ℕ) := Inputs q →L[ℝ] Eucl q

def dₐ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set X) (u : X → E) (i : Fin 4) (x : X) := fderivWithin ℝ u D x (axis i)

def inputs {q : ℕ} (D : Set X) (u : X → Eucl q) (x : X) : Inputs q :=
  (u x,fun i => dₐ D u i x)

def read (q : ℕ) : State q →L[ℝ] Inputs q :=
  (Frozen.component 0).prod (ContinuousLinearMap.pi fun i => Frozen.component i.succ)

def store (q : ℕ) : Inputs q →L[ℝ] State q :=
  (Frozen.packL q).comp ((ContinuousLinearMap.fst ℝ _ _).prod
    (((ContinuousLinearMap.proj 0).prod
      (ContinuousLinearMap.pi fun i : Fin 3 => ContinuousLinearMap.proj i.succ)).comp
        (ContinuousLinearMap.snd ℝ _ _)))

def encode (q : ℕ) : Eucl q →L[ℝ] State q :=
  (Frozen.packL q).comp ((0 : Eucl q →L[ℝ] Eucl q).prod
    ((-ContinuousLinearMap.id ℝ (Eucl q)).prod (0 : Eucl q →L[ℝ] Fin 3 → Eucl q)))

variable {q : ℕ}

theorem store_apply (U : Inputs q) : store q U = Frozen.jet U.1 U.2 := rfl
theorem encode_apply (u : Eucl q) : encode q u = Frozen.source u := rfl

theorem read_store (U : Inputs q) : read q (store q U) = U := by
  refine Prod.ext (Frozen.component_u ..) ?_
  funext i
  cases i using Fin.cases with
  | zero => exact Frozen.component_v ..
  | succ j => exact Frozen.component_w _ _ _ j

def state (D : Set X) (u : X → Eucl q) (x : X) : State q :=
  store q (inputs D u x)

def waveOp (D : Set X) (g : X → Sym 4) (u : X → Eucl q) (x : X) : Eucl q :=
  ∑ i, ∑ j, (g x).val⁻¹ i j • dₐ D (dₐ D u j) i x

variable {D : Set X} {g : X → Sym 4} {u : X → Eucl q} {x : X}
    (hu : UniqueDiffOn ℝ D) (hc : D ⊆ closure (interior D)) (hs : ContDiffOn ℝ ∞ u D)

theorem dₐ_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ ∞ f D) (i : Fin 4) :
    ContDiffOn ℝ ∞ (dₐ D f i) D :=
  (hf.fderivWithin hD (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffOn_const

include hu hs

theorem inputs_smooth : ContDiffOn ℝ ∞ (inputs D u) D :=
  hs.prodMk (contDiffOn_pi.mpr (dₐ_smooth hu hs))

theorem state_smooth : ContDiffOn ℝ ∞ (state D u) D :=
  (store q).contDiff.comp_contDiffOn (inputs_smooth hu hs)

theorem state_deriv (hx : x ∈ D) (i : Fin 4) :
    dₐ D (state D u) i x =
      Frozen.jet (dₐ D u i x) (fun j => dₐ D (dₐ D u j) i x) := by
  have hd := (hs.differentiableOn (by simp) _ hx).hasFDerivWithinAt
  have he := hasFDerivWithinAt_pi.mpr fun j =>
    ((dₐ_smooth hu hs j).differentiableOn (by simp) _ hx).hasFDerivWithinAt
  have hh := ((store q).hasFDerivAt.comp_hasFDerivWithinAt x (hd.prodMk he)).fderivWithin (hu _ hx)
  exact DFunLike.congr_fun hh (axis i)

theorem second (hx : x ∈ D) (i j : Fin 4) :
    dₐ D (dₐ D u j) i x = fderivWithin ℝ (fderivWithin ℝ u D) D x (axis i) (axis j) := by
  have hd := ((hs.fderivWithin hu (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).differentiableOn
    (by simp) _ hx).hasFDerivWithinAt
  unfold dₐ
  rw [(hd.clm_apply (hasFDerivWithinAt_const (axis j) x D)).fderivWithin (hu _ hx)]
  simp

include hc

theorem second_comm (hx : x ∈ D) (i j : Fin 4) :
    dₐ D (dₐ D u j) i x = dₐ D (dₐ D u i) j x := by
  rw [second hu hs hx,second hu hs hx]
  exact ((hs x hx).isSymmSndFDerivWithinAt
    (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2) hu (hc hx) hx).eq _ _

theorem first_order (g : X → Sym 4) (hx : x ∈ D) :
    Frozen.firstOrder (g x).val (state D u x) (fun i => dₐ D (state D u) i x) =
      encode q (waveOp D g u x) := by
  simp_rw [state_deriv hu hs hx]
  exact Frozen.reduction (symm (g x)) (u x) (fun i => dₐ D u i x)
    (fun i j => dₐ D (dₐ D u j) i x) (fun j => second_comm hu hc hs hx _ _)

end Curvature.Einstein.Cone
