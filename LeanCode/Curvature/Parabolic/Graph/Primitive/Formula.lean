import Curvature.Parabolic.Graph.Primitive.Trace
import Curvature.Parabolic.Graph.Primitive.Derivatives
import Curvature.Parabolic.SmoothGraph.Arguments
import Curvature.Parabolic.Coefficients.Substitution
import Curvature.Parabolic.Principal

/-!
# Smooth substitution on the seven graph entries

In `sc:parabolic:geometric-reduction` the jet uses the height
and two displacement derivatives. Keep all four ordered second
derivatives for the trace and the matrix contraction.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff InnerProductSpace
noncomputable section

namespace Curvature.Parabolic.Graph.Primitive
open Sobolev (Domain Hs axis)
open Sobolev.Product (H4)
open Composition (X Z)
open Coefficients (Packed matrixH scalarH lap Q)
open SmoothGraph (Args Seven Input arguments region)
open SmoothGraph.Spatial (Orbit dh)
local notation "rep" => Hs.realRepresentative
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 3072
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 650000

def jet7 (z : Seven) : H4 Z :=
  assemble 4 2 (Fin 3) (Fin.cons z.1 z.2.1)

def hessian7 (z : Seven) : H4 Mat :=
  assemble 4 2 (Fin 2 × Fin 2) (fun ij => z.2.2 ij.1 ij.2)

theorem jet7_smooth : ContDiff ℝ ∞ jet7 := by
  apply (assemble 4 2 (Fin 3)).contDiff.comp
  apply contDiff_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero => exact contDiff_fst
  | succ i => exact (contDiff_apply ℝ (H 4) i).comp contDiff_snd.fst

theorem hessian7_smooth : ContDiff ℝ ∞ hessian7 :=
  (assemble 4 2 (Fin 2 × Fin 2)).contDiff.comp (contDiff_pi.mpr fun ij =>
    (contDiff_apply_apply ℝ (H 4) ij.1 ij.2).comp contDiff_snd.snd)

abbrev Substitution (E : Type*) := ((E × X) × ℝ) × H4 Z → H4 Packed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Λ : Set E} {T : ℝ} {U : Input E T} {p : E × X}

def formula (G : Substitution E) (z : Args E) : H 4 :=
  let c := G ((z.1,z.2.1),jet7 z.2.2)
  let D := hessian7 z.2.2
  tr D + matrixDot (matrixH c) D + scalarH c

theorem formula_smooth {G : Substitution E}
    (hG : ContDiffOn ℝ ∞ G (((Λ ×ˢ ball 0 1) ×ˢ univ) ×ˢ univ)) :
    ContDiffOn ℝ ∞ (formula G) (region Λ) := by
  have hc : ContDiffOn ℝ ∞ (fun z : Args E => G ((z.1,z.2.1),jet7 z.2.2)) (region Λ) :=
    hG.comp ((contDiffOn_fst.prodMk contDiffOn_snd.fst).prodMk
      (jet7_smooth.comp_contDiffOn contDiffOn_snd.snd))
      (fun z hz => ⟨⟨hz.1,mem_univ _⟩,mem_univ _⟩)
  have hd : ContDiffOn ℝ ∞ (fun z : Args E => hessian7 z.2.2) (region Λ) :=
    hessian7_smooth.comp_contDiffOn contDiffOn_snd.snd
  exact ((tr.contDiff.comp_contDiffOn hd).add ((matrixDot.contDiff.comp_contDiffOn
    (matrixH.contDiff.comp_contDiffOn hc)).clm_apply hd)).add
      (scalarH.contDiff.comp_contDiffOn hc)

theorem formula_eq (G : Substitution E) (hu : Orbit Λ U) (ho : IsOpen Λ)
    (hp : p ∈ Λ ×ˢ ball 0 1) (t : Icc 0 T) {u : H 5} {v : H 6}
    (hu' : realLower (by norm_num : (4:ℝ) ≤ 5) 2 ℝ u = U p t)
    (hv : realLower (by norm_num : (5:ℝ) ≤ 6) 2 ℝ v = u) :
    formula G (arguments U p t) =
      lap v + principal (matrixH (G ((p,t.val),Q u))) v + scalarH (G ((p,t.val),Q u)) := by
  have hv' : realLower (by norm_num : (4:ℝ) ≤ 6) 2 ℝ v = U p t := by
    rw [← hu',← hv,realLower_trans]
  have hj : jet7 (arguments U p t).2.2 = Q u := hu.jet_eq ho hp t hu'
  have hd : hessian7 (arguments U p t).2.2 = D2Of (by norm_num : (4:ℝ)+2 ≤ 6) v :=
    hu.hessian_eq ho hp t hv'
  unfold formula
  rw [hj,hd]
  dsimp only
  rw [tr_hessian,principal_apply]
  rfl

theorem formula_value (G : Substitution E) (hu : Orbit Λ U) (ho : IsOpen Λ)
    (hp : p ∈ Λ ×ˢ ball 0 1) (t : Icc 0 T) {u : H 5}
    (hu' : realLower (by norm_num : (4:ℝ) ≤ 5) 2 ℝ u = U p t) (x : X) :
    rep (formula G (arguments U p t)) x =
      (∑ i, fderiv ℝ (fderiv ℝ (rep u)) x (axis i) (axis i)) +
      (∑ i, ∑ j, rep (G ((p,t.val),Q u)) x (.inl (i,j)) *
        fderiv ℝ (fderiv ℝ (rep u)) x (axis i) (axis j)) +
      rep (G ((p,t.val),Q u)) x (.inr ()) := by
  let D := fun ij : Fin 2 × Fin 2 => dh ij.1 (dh ij.2 U) p t
  let c := G ((p,t.val),Q u)
  have he : rep (U p t) = rep u := by rw [← hu',realLower_value (by norm_num)]
  have he' (i j) : rep (D (i,j)) x = fderiv ℝ (fderiv ℝ (rep u)) x (axis i) (axis j) :=
    by rw [← he]; exact hu.d2h_value ho hp t x i j
  have hj : jet7 (arguments U p t).2.2 = Q u := hu.jet_eq ho hp t hu'
  unfold formula
  rw [hj]
  change rep (tr (assemble 4 2 _ D) + matrixDot (matrixH c) (assemble 4 2 _ D) + scalarH c) x = _
  rw [Product.add,Product.add,Coefficients.scalarH_apply,tr_assemble,Product.add,
    he',he',Fin.sum_univ_two,matrixDot_apply,PiLp.inner_apply,Fintype.sum_prod_type]
  congr 2
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [Coefficients.matrixH_apply,assemble_value (by norm_num),he',Real.inner_apply,mul_comm]

end Curvature.Parabolic.Graph.Primitive
