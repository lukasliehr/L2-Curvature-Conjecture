import Curvature.Einstein.Reduced

/-!
# Ricci expansion on open coordinate sets

Lemma 27.12 (`st:einstein-a:ricci`), parts (1)–(4). The geometric
trace uses the same slot convention as the existing coordinate Ricci
identity. The connection term in the covariant gauge derivative has
a minus sign, so it contributes positively to the reduced source.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Einstein
open Sobolev (axis)

open scoped Matrix.Norms.Frobenius in
private theorem hess_germ {x : X} {g f : X → Mat 4} (a b : Fin 4)
    (he : RicciCoordinates.part b g =ᶠ[𝓝 x] f) :
    RicciCoordinates.hess g x a b = RicciCoordinates.grad f x a := by
  exact DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) (axis a)

open scoped Matrix.Norms.L2Operator

def Γ (g : X → Sym 4) (k i j : Fin 4) (x : X) := christoffel (g x) (jet g x) k i j

variable {g : X → Sym 4} {U : Set X} {x : X}
    (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (hd : MapsTo g U regular)

include ho hg

theorem christoffel_germ (hx : x ∈ U) (k i j : Fin 4) :
    RicciCoordinates.Γ (fun y => (g y).val) k i j =ᶠ[𝓝 x] Γ g k i j := by
  filter_upwards [ho.mem_nhds hx] with y hy
  rw [RicciCoordinates.Γ,jetArray_eq ((hg.contDiffAt (ho.mem_nhds hy)).differentiableAt
    (by simp))]
  rfl

theorem gauge_germ (hx : x ∈ U) (j : Fin 4) :
    RicciCoordinates.gauge (fun y => (g y).val) j =ᶠ[𝓝 x] C g j := by
  filter_upwards [ho.mem_nhds hx] with y hy
  rw [RicciCoordinates.gauge,jetArray_eq ((hg.contDiffAt (ho.mem_nhds hy)).differentiableAt
    (by simp))]
  rfl

theorem second_jet (hx : x ∈ U) (a b : Fin 4) :
    RicciCoordinates.hess (fun y => (g y).val) x a b =
      (fderiv ℝ (fun y => jet g y b) x (axis a)).val := by
  have he : RicciCoordinates.part b (fun y => (g y).val) =ᶠ[𝓝 x] fun y => (jet g y b).val := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact congrFun (jetArray_eq ((hg.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp))) b
  have h := (jet_smooth ho hg b).contDiffAt (ho.mem_nhds hx)
  exact (hess_germ a b he).trans (congrFun (jetArray_eq (h.differentiableAt (by simp))) a)

include hd

theorem ricci_connection (hx : x ∈ U) (i j : Fin 4) :
    Chart.ricci (metric g) x (axis i) (axis j) =
      (∑ k, fderiv ℝ (Γ g k i j) x (axis k)) -
      (∑ k, fderiv ℝ (Γ g k i k) x (axis j)) +
      (∑ k, ∑ a, Γ g k k a x * Γ g a i j x) -
      (∑ k, ∑ a, Γ g k j a x * Γ g a i k x) := by
  have hm := metric₂ ho hg hd
  refine (RicciCoordinates.ricci_chart hm (raw_smooth hg) hx i j).symm.trans ?_
  rw [hm.ricci_alternate hx]
  simp only [RicciCoordinates.part,(christoffel_germ ho hg hx _ _ _).fderiv_eq,
    (christoffel_germ ho hg hx _ _ _).eq_of_nhds]
  rfl

theorem ricci_expansion (hx : x ∈ U) (i j : Fin 4) :
    Chart.ricci (metric g) x (axis i) (axis j) =
      -(1/2:ℝ) * wave g x i j +
      (1/2:ℝ) * (fderiv ℝ (C g j) x (axis i) + fderiv ℝ (C g i) x (axis j)) +
      (P (g x) (jet g x)).val i j := by
  have hm := metric₂ ho hg hd
  refine (RicciCoordinates.ricci_chart hm (raw_smooth hg) hx i j).symm.trans ?_
  rw [hm.ricci_formula hx]
  simp only [RicciCoordinates.part,(gauge_germ ho hg hx _).fderiv_eq,second_jet ho hg hx,
    jetArray_eq ((hg.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)),wave,P_apply]
  rfl

theorem reduced_identity (hx : x ∈ U) (i j : Fin 4) :
    Chart.ricci (metric g) x (axis i) (axis j) -
      (1/2:ℝ) * (nablaC g x i j + nablaC g x j i) =
    -(1/2:ℝ) * (wave g x i j - (reducedSource (g x) (jet g x)).val i j) := by
  rw [ricci_expansion ho hg hd hx,nablaC,nablaC,reducedSource_apply]
  simp only [C,christoffel_symm (g x) (jet g x) _ j i]
  ring

theorem reducedAt_iff (hx : x ∈ U) :
    reducedAt g x ↔ ∀ i j, wave g x i j = (reducedSource (g x) (jet g x)).val i j := by
  simp only [reducedAt,reduced_identity ho hg hd hx,mul_eq_zero,sub_eq_zero]
  norm_num

theorem reduced_equation_iff :
    (∀ x ∈ U, reducedAt g x) ↔ Equation U reducedSource g := by
  rw [equation_open ho]
  exact forall_congr' fun _ => forall_congr' fun hx => reducedAt_iff ho hg hd hx

end Curvature.Einstein
