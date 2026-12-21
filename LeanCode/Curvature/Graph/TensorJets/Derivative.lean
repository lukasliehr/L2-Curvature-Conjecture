import Curvature.Graph.TensorJets.Basic

/-!
# Ordinary derivatives of homogeneous contractions

Taking a coordinate derivative raises the weight by one. The inverse
rule produces two inverse factors and a single first metric jet.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Graph.TensorJets
open Chart (Lin Form IsMetricOn)
open Sobolev (axis)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} {F : Family V}

def δ (i : Fin 4) (F : Family V) : Family V := fun g x => fderiv ℝ (F g) x (axis i)

namespace Formula

theorem inverse_rule (i : Fin 4) : Formula 1 (δ i inverse) := by
  refine (inv.comp ((coord [i]).comp inv)).neg.congr ?_
  intro g U hg x hx
  exact ContinuousLinearMap.ext fun α => hg.inverse_deriv hx (axis i) α

theorem step (hf : Formula n F) (i : Fin 4) : Formula (n+1) (δ i F) := by
  induction hf with
  | coord l => exact coord (i::l)
  | inv => exact inverse_rule i
  | zero n =>
    refine (zero (n+1)).congr ?_
    intro g U hg x hx
    simp [δ]
  | add hf hg ih₁ ih₂ =>
    refine (ih₁.add ih₂).congr ?_
    intro g U h x hx
    rw [δ,fderiv_fun_add (hf.diff h hx) (hg.diff h hx)]
    rfl
  | map hf L ih =>
    refine (ih.map L).congr ?_
    intro g U h x hx
    exact DFunLike.congr_fun (L.hasFDerivAt.comp x (hf.diff h hx).hasFDerivAt).fderiv (axis i)
  | @bilinear V W Y _ _ _ _ _ _ n m F H hf hh B ih₁ ih₂ =>
    have hu := hf.bilinear ih₂ B
    have hv := ih₁.bilinear hh B
    rw [show n+(m+1) = n+m+1 by omega] at hu
    rw [show n+1+m = n+m+1 by omega] at hv
    refine (hu.add hv).congr ?_
    intro g U h x hx
    exact DFunLike.congr_fun (B.hasFDerivAt_of_bilinear (hf.diff h hx).hasFDerivAt
      (hh.diff h hx).hasFDerivAt).fderiv (axis i)
  | @congr _ _ _ _ F G _ he ih =>
    refine ih.congr ?_
    intro g U h x hx
    have hh : G g =ᶠ[𝓝 x] F g := eventually_of_mem (h.isOpen.mem_nhds hx) (he h)
    exact DFunLike.congr_fun hh.fderiv_eq (axis i)

theorem derivative (hf : Formula n F) : Formula (n+1) (fun g => fderiv ℝ (F g)) := by
  let L (i : Fin 4) := ContinuousLinearMap.smulRightL ℝ X V (EuclideanSpace.proj i)
  have he (i : Fin 4) : Formula (n+1) (fun g x => L i (δ i F g x)) :=
    (hf.step i).map (L i)
  refine (sum Finset.univ he).congr ?_
  intro g U h x hx
  ext1 v
  rw [sum_apply]
  conv_lhs => rw [← Sobolev.sum_coord_axis v,map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

end Formula
end Curvature.Graph.TensorJets
