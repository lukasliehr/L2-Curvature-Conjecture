import Curvature.Optical.Hodge.Codazzi.Weighted

/-!
# Fixed coordinate formulas for the two Codazzi expressions

Convert the moving-basis contraction into a trace in the fixed
coordinate basis. In the time derivative of ζ, its connection term
cancels the algebraic action of K. These two observations allow
passage to either cap without extending the chosen orthonormal basis.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.Hodge.Geometry

open ClosedData
open Sharp (X)
open Sharp.Frame (basis Basis₂)
open SectionCurl.Commutator (D T D_time nablaK)
open Tensor (oneFormEquiv)
open Tensor.WeightedContractions (permute permute_apply)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (G : Geometry s E M) {z : ℝ × X} {e : Basis₂}

local notation "C" => ClosedData.cylinder 0 s X
local notation "J₀" => Time.Domain.closedInterval G.d.lt

/-- Keeping the last argument free in the divergence, then subtracting
the derivative with that argument in its first slot. -/
private def contracted (F : Tensor X 0 3) (v : X) : Tensor X 0 2 :=
  Tensor.insert 0 v (permute ((Equiv.swap 0 1).trans (Equiv.swap 1 2)) F - F)

private theorem contracted_apply (F : Tensor X 0 3) (v a b : X) :
    bilinear (contracted F v) a b = value F ![a,b,v] - value F ![v,a,b] := by
  rw [contracted,bilinear_apply,value_insert]
  simp only [value,← Tensor.covariant_apply,map_sub,permute_apply]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem gradient_apply (hz : z ∈ C) (a b c : X) :
    value (G.gradient G.K hz.1 z.2) ![a,b,c] = bilinear (G.spatial G.K hz.1 z.2 a) b c := by
  rw [spatial,bilinear_apply,← SectionCurl.spatial_insert,value_insert]
  rfl

def curlComponent (v : X) (z : ℝ × X) :=
  ∑ i, ∑ j, G.P.G z i j * (nablaK J₀ G.γ z (basis i) (basis j) v -
    nablaK J₀ G.γ z v (basis i) (basis j))

theorem curl_component (hz : z ∈ C) (he : Observer.OrthoFrame (G.γ z).toBilinForm e) (v : X) :
    G.curlTrace G.K hz e v = G.curlComponent v z := by
  let F := contracted (G.gradient G.K hz.1 z.2) v
  have ht := G.tr_eq hz he (fun _ => F)
  have hc : G.tr (fun _ => F) z = G.curlTrace G.K hz e v := by
    rw [ht]
    simp only [F,contracted_apply,G.gradient_apply hz,curlTrace]
  have hi : Matrix.of (fun i j => G.flat z (basis i) (basis j)) = G.gram z := by
    ext i j
    rw [Matrix.of_apply,G.gram_apply,G.flat_apply hz]
  rw [← hc,tr,SectionCurl.tau_components basis _ (G.flat_symm hz),hi,curlComponent]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show F = _ from rfl,contracted_apply,G.gradient_apply hz,G.gradient_apply hz,
    G.P.nablaK_eq hz.1,G.P.nablaK_eq hz.1]
  rfl

theorem action_K (hz : z ∈ C) (u : X) :
    oneFormEquiv X (G.dot G.K G.zeta z) u = oneFormEquiv X (G.zeta z) (G.A z u) := by
  obtain ⟨e,he⟩ := G.ortho hz
  rw [G.dot_eq hz he]
  conv_rhs => rw [← e.sum_repr (G.A z u)]
  simp only [map_sum,map_smul,smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← he.coord,ContinuousLinearMap.toBilinForm_apply,G.P.A_apply (G.on_face hz)]

def torsionComponent (i : Fin 2) (z : ℝ × X) :=
  D J₀ T (fun y => oneFormEquiv X (G.zeta y) (basis i)) z +
    G.traceK z * oneFormEquiv X (G.kappaBar z) (basis i)

theorem one_smooth {F : Sharp.Frame.SlabField 0 1} (hF : Sharp.Frame.Smooth s F) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun z => oneFormEquiv X (F z) (basis i)) C := by
  exact (hF Fin.elim0 (fun _ => i)).congr fun z _ =>
    (Tensor.oneForm_component basis (F z) Fin.elim0 (fun _ => i)).symm

theorem torsion_component (hz : z ∈ C) (i : Fin 2) :
    oneFormEquiv X (G.torsionQ z) (basis i) = G.torsionComponent i z := by
  have hd := (D_time (J := J₀) (one_smooth G.zeta_smooth i) hz).derivWithin
    (uniqueDiffOn_Icc G.d.lt z.1 hz.1)
  erw [G.torsionQ_apply,G.action_K hz,Dt,G.P.Dt_dual,hd,sub_add_cancel,G.tr_K hz]
  rfl

end Curvature.Optical.Hodge.Geometry
