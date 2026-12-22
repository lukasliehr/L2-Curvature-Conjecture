import Curvature.Optical.Hodge.Operators.Block

/-!
# Symbols and the differentiated bundle

Definition `st:fd110-1:blocks`. The added covector is the first
slot of the input. Its rotation acts alongside that on the original
bundle. In the contraction the added slot is left in place.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X)
open Sobolev (Gradient)

namespace Block

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] (D : Block W)

abbrev Extra (W : Type*) [NormedAddCommGroup W] := Gradient 2 W

def insert (ξ : X) : W →L[ℂ] Gradient 2 W :=
  LinearMap.toContinuousLinearMap {
    toFun u := WithLp.toLp 2 fun i => ξ i • u
    map_add' u v := by
      apply PiLp.ext
      intro i
      exact smul_add (ξ i) u v
    map_smul' c u := by
      apply PiLp.ext
      intro i
      exact smul_comm (ξ i) c u }

theorem insert_apply (ξ : X) (u : W) (i : Fin 2) : insert ξ u i = ξ i • u := rfl

def symbol (ξ : X) : W →L[ℂ] W := D.A.comp (insert ξ)

theorem symbol_apply (ξ : X) (u : W) : D.symbol ξ u = D.A (insert ξ u) := rfl

def extraRotation : Extra W →L[ℂ] Extra W :=
  LinearMap.toContinuousLinearMap {
    toFun u := WithLp.toLp 2 fun i => D.S (u i) - ∑ j, turn j i • u j
    map_add' u v := by
      apply PiLp.ext
      intro i
      simp only [PiLp.add_apply,map_add,smul_add,Finset.sum_add_distrib]
      abel
    map_smul' c u := by
      apply PiLp.ext
      intro i
      simp only [PiLp.smul_apply,map_smul,RingHom.id_apply,smul_sub,Finset.smul_sum,smul_comm _ c] }

def extraContraction : Gradient 2 (Extra W) →L[ℂ] Extra W :=
  LinearMap.toContinuousLinearMap {
    toFun g := WithLp.toLp 2 fun j => D.A (WithLp.toLp 2 fun i => g i j)
    map_add' g h := by
      apply PiLp.ext
      intro j
      exact map_add D.A (WithLp.toLp 2 fun i => g i j) (WithLp.toLp 2 fun i => h i j)
    map_smul' c g := by
      apply PiLp.ext
      intro j
      exact map_smul D.A c (WithLp.toLp 2 fun i => g i j) }

def extra : Block (Extra W) := ⟨D.extraRotation,D.extraContraction⟩

theorem extra_S (u : Extra W) (i : Fin 2) :
    D.extra.S u i = D.S (u i) - ∑ j, turn j i • u j := rfl

theorem extra_A (g : Gradient 2 (Extra W)) (j : Fin 2) :
    D.extra.A g j = D.A (WithLp.toLp 2 fun i => g i j) := rfl

theorem extra_symbol (ξ : X) (u : Extra W) (j : Fin 2) :
    D.extra.symbol ξ u j = D.symbol ξ (u j) := rfl

theorem extra_grad (L : Coordinates) {u : X → Extra W} {x : X} (hu : DifferentiableAt ℝ u x)
    (i j : Fin 2) :
    D.extra.grad L u x i j =
      D.grad L (fun y => u y j) x i - ∑ a, L.omega x (L.e x i) a j • u x a := by
  let T : Extra W →L[ℝ] W := PiLp.proj 2 (fun _ : Fin 2 => W) j
  have he : fderiv ℝ (fun y => u y j) x (L.e x i) = fderiv ℝ u x (L.e x i) j := by
    change fderiv ℝ (T ∘ u) x (L.e x i) = _
    rw [fderiv_comp _ T.differentiableAt hu,T.fderiv,ContinuousLinearMap.comp_apply]
    rfl
  rw [grad_apply,grad_apply,PiLp.add_apply,PiLp.smul_apply,extra_S,he,
    smul_sub,Finset.smul_sum,← add_sub_assoc]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by rw [omega_eq L,mul_smul,spin]

theorem extra_expr (L : Coordinates) (u : X → Extra W) (x : X) (j : Fin 2) :
    D.extra.expr L u x j = D.A (WithLp.toLp 2 fun i => D.extra.grad L u x i j) := rfl

end Block
end Curvature.Optical.Massive
