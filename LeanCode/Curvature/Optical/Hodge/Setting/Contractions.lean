import Curvature.Optical.Hodge.Setting.Forms

/-!
# Section contractions and trace subtraction

Definition `st:hodge:setting`(3). All component formulas hold in
any orthonormal basis, with no orientation condition.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.Hodge.Geometry

open ClosedData
open Sharp (X)
open Sharp.Frame (basis Basis₂ SlabField)
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (G : Geometry s E M) {z : ℝ × X} {e : Basis₂}

local notation "D" => cylinder 0 s X

theorem metric_apply (z : ℝ × X) (x y : X) : bilinear (G.metric z) x y = G.γ z x y :=
  bilinear_ofBilinear _ _ _

theorem ortho (hz : z ∈ D) :
    ∃ e : Basis₂, Observer.OrthoFrame (G.γ z).toBilinForm e :=
  exists_ortho_frame (G.P.γ_symm (G.on_face hz)) (G.P.γ_pos (G.on_face hz))
    finrank_euclideanSpace_fin

theorem ortho_matrix (hz : z ∈ D) (he : Observer.OrthoFrame (G.γ z).toBilinForm e) :
    Matrix.of (fun i j => G.flat z (e i) (e j)) = 1 := by
  ext i j
  rw [Matrix.of_apply,G.flat_apply hz,Matrix.one_apply]
  exact he i j

theorem tr_eq (hz : z ∈ D) (he : Observer.OrthoFrame (G.γ z).toBilinForm e)
    (F : SlabField 0 2) :
    G.tr F z = ∑ i, bilinear (F z) (e i) (e i) := by
  rw [tr,SectionCurl.tau_components e _ (G.flat_symm hz),G.ortho_matrix hz he]
  simp [Matrix.one_apply]

theorem dot_eq (hz : z ∈ D) (he : Observer.OrthoFrame (G.γ z).toBilinForm e)
    (F : SlabField 0 2) (f : SlabField 0 1) (u : X) :
    oneFormEquiv X (G.dot F f z) u =
      ∑ i, bilinear (F z) u (e i) * oneFormEquiv X (f z) (e i) := by
  have H (j) : oneFormEquiv X (G.dot F f z) (e j) =
      ∑ i, bilinear (F z) (e j) (e i) * oneFormEquiv X (f z) (e i) := by
    rw [dot,SectionCurl.dot_components e _ (G.flat_symm hz),G.ortho_matrix hz he]
    simp [Matrix.one_apply,ite_mul]
  rw [← e.sum_repr u]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,H,smul_eq_mul,
    Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

theorem pair_eq (hz : z ∈ D) (he : Observer.OrthoFrame (G.γ z).toBilinForm e)
    (F H : SlabField 0 2) :
    G.pair F H z = ∑ i, ∑ j, bilinear (F z) (e i) (e j) * bilinear (H z) (e i) (e j) := by
  have h (i j) : G.flat z (e i) (e j) = if i = j then 1 else 0 :=
    (G.flat_apply hz _ _).trans (he i j)
  rw [pair,Tensor.metricPair_ortho (b := e) h]
  let w : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) := (finTwoArrowEquiv _).symm
  rw [Fintype.sum_prod_type, Fintype.sum_subsingleton _ Fin.elim0,← w.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Tensor.components_eq_evaluate,Subsingleton.elim (e.dualBasis ∘ Fin.elim0) Fin.elim0]
  exact congrArg₂ (· * ·) (value_two _ _) (value_two _ _)

theorem h_apply (z : ℝ × X) (u v : X) :
    bilinear (G.h z) u v = bilinear (G.χ z) u v - 1/2 * G.τ z * G.γ z u v := by
  rw [← G.metric_apply]
  simp only [h,bilinear_apply,value,map_sub,map_smul,smul_eq_mul]

theorem h_symm (hz : z ∈ D) (u v : X) :
    bilinear (G.h z) u v = bilinear (G.h z) v u := by
  rw [G.h_apply,G.h_apply,G.P.γ_symm (G.on_face hz),χ,G.P.χ_symm (G.on_face hz)]

theorem tr_h (hz : z ∈ D) : G.tr G.h z = 0 := by
  obtain ⟨e,he⟩ := G.ortho hz
  have hγ (i) : G.γ z (e i) (e i) = 1 := (he i i).trans (if_pos rfl)
  rw [G.tr_eq hz he]
  simp only [h_apply,hγ,mul_one,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,τ,← G.tr_eq hz he]
  ring

theorem tr_K (hz : z ∈ D) : G.tr G.K z = G.n z * G.τ z := by
  obtain ⟨e,he⟩ := G.ortho hz
  rw [G.tr_eq hz he,τ,G.tr_eq hz he,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => SectionCurl.K_apply _ _ _ _

end Curvature.Optical.Hodge.Geometry
