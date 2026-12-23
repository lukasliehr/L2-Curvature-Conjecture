import Curvature.Introduction.Size.Jets
import Curvature.Strategy.NormalGraph.SecondForm

/-!
# The derivative of the second form of a leaf in the adapted frame

For `st:strategyoftheproof:normal-distortion:low-norms`. The covariant derivative of the second
form along a leaf is evaluated on the smooth tangential frame, whose own derivatives are the
rotation entries of the spatial connection. This gives `|∇k| ≤ |∂A| + 2√2|A|²` on every level.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Strategy.NormalGraph
open DivCurl (arrayNorm arrayNorm_nonneg blockNorm threeNorm tensorBlock tensorThree)
open Harmonic (X)
open Tensor (ofFormField covariantDerivative covAlong oneFormEquiv insert)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

/-- The components of a three-tensor by insertion of the basis vectors. -/
theorem three_insert {V : Type*} [AddCommGroup V] [Module ℝ V] (b : Basis (Fin 3) ℝ V)
    (T : Tensor V 0 3) (l i k : Fin 3) :
    tensorThree b T l i k = oneFormEquiv V (insert 0 (b i) (insert 0 (b l) T)) (b k) := by
  have h := Tensor.oneForm_component b (insert 0 (b i) (insert 0 (b l) T)) Fin.elim0 ![k]
  rw [Tensor.insert_basis,Tensor.insert_basis] at h
  exact h

section Forms

variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N]
    {h κ : BilinearField S₃ N} (hh : IsRiemannian S₃ h) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : Basis ι ℝ X}

/-- The derivative of a two-tensor evaluated on smooth fields. -/
theorem form_derivative (hκ : Coarea.RegularTensor S₃ c ∞ (ofFormField κ))
    {Y Z W : ∀ q : N, TangentSpace S₃ q} (hZ : SmoothField S₃ Z) (hW : SmoothField S₃ W) (x : N) :
    oneFormEquiv _ (insert 0 (Z x) (insert 0 (Y x)
      (covariantDerivative c hh.toSmoothMetric (ofFormField κ) x))) (W x) =
        mvfderiv S₃ (fun q => κ q (Z q) (W q)) x (Y x) -
          κ x (hh.toSmoothMetric.vectorDerivative Z x (Y x)) (W x) -
          κ x (Z x) (hh.toSmoothMetric.vectorDerivative W x (Y x)) := by
  have ha : HasChartExtensions S₃ S₃ (id : N → N) := chartExtensions_of_smooth contMDiff_id
  have he (q : N) (u v : TangentSpace S₃ q) :
      oneFormEquiv _ (insert 0 u (ofFormField κ q)) v = κ q u v :=
    letI := tangent_finite S₃ q
    Connection.External.insert_bilinear (κ q).toBilinForm u v
  have h₁ := Connection.External.two_deriv ha hh.toSmoothMetric
    (Cap.chosen ha hh.toSmoothMetric hκ x) Y hZ hW
  simp only [he] at h₁
  have h₂ : Cap.along ha h c Y (ofFormField κ) x =
      insert 0 (Y x) (covariantDerivative c hh.toSmoothMetric (ofFormField κ) x) := by
    rw [Cap.along,Cap.localDerivative_global ha hh.toSmoothMetric hκ,
      Cap.derivative_eq_covariantDerivative]
  rw [h₂] at h₁
  exact h₁

end Forms

universe u
variable (S : Slab.{u})

section Level

variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N] {s : ℝ}
    {j : N → S.M} (L : Connection.Level A₄ S₃ S.t s j) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : Basis ι ℝ X)

/-- The leaf derivative of the second form in the frame. -/
theorem derivative_entry (x : N) (l i k : Fin 3) :
    tensorThree (S.setting.leafFrame L x) (covariantDerivative c
      (S.setting.spatial L).toSmoothMetric (ofFormField (S.setting.leafK S₃ j)) x) l i k =
        dk S l i k (j x) := by
  let E (i : Fin 3) := S.setting.leafE S₃ j i
  let κ := S.setting.leafK S₃ j
  have hE (i : Fin 3) : SmoothField S₃ (E i) := S.setting.smooth_leafE L i
  have hc (l i : Fin 3) : (S.setting.spatial L).toSmoothMetric.vectorDerivative (E i) x (E l x) =
      ∑ m : Fin 3, S.conn l.succ m.succ i.succ (j x) • E m x := by
    refine (S.setting.leafDerivative_frame L x l i).trans (Finset.sum_congr rfl fun m _ => ?_)
    congr 1
    change _ = Connection.sign m.succ * _
    rw [Connection.sign_succ,one_mul]
    rfl
  have hs (i k : Fin 3) : (fun q => κ q (E i q) (E k q)) = fun q => S.conn i.succ 0 k.succ (j q) :=
    funext fun q => second_entry S L q i k
  have hd : mvfderiv S₃ (fun q => κ q (E i q) (E k q)) x (E l x) =
      S.d l.succ (S.conn i.succ 0 k.succ) (j x) := by
    rw [hs]
    have h := mfderiv_comp_apply x
      ((S.conn_smooth i.succ 0 k.succ).mdifferentiable (j x))
      (L.smooth.mdifferentiable (by simp) x) (E l x)
    exact h.trans (congrArg (mvfderiv A₄ (S.conn i.succ 0 k.succ) (j x))
      (S.setting.push_leafE L l x))
  rw [three_insert,S.setting.leafFrame_apply L,S.setting.leafFrame_apply L,
    S.setting.leafFrame_apply L]
  refine (form_derivative (S.setting.spatial L) (S.setting.regular_leafK L c) (Y := E l) (hE i)
    (hE k) x).trans ?_
  rw [hd,hc,hc,dk]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,
    smul_eq_mul]
  refine congrArg₂ (· - ·) (congrArg₂ (· - ·) rfl ?_) ?_
  · exact Finset.sum_congr rfl fun m _ => congrArg (_ * ·) (second_entry S L x m k)
  · exact Finset.sum_congr rfl fun m _ => congrArg (_ * ·) (second_entry S L x i m)

/-- The leaf derivative of the second form is bounded by the spatial connection. -/
theorem derivative_le (x : N) : (S.setting.spatial L).tensorNorm (covariantDerivative c
    (S.setting.spatial L).toSmoothMetric (ofFormField (S.setting.leafK S₃ j)) x) ≤
      S.len (S.grad S.A) (j x) + 2 * √2 * S.len S.A (j x) ^ 2 := by
  have h := DivCurl.tensorNorm_three (L := (S.setting.spatial L).flat x)
    (fun i k => S.setting.leafFrame_orthonormal L x i k) (covariantDerivative c
      (S.setting.spatial L).toSmoothMetric (ofFormField (S.setting.leafK S₃ j)) x)
  refine h.trans_le (le_trans (le_of_eq ?_) (dk_len S (j x)))
  rw [threeNorm,DivCurl.arrayNorm]
  simp only [Fintype.sum_prod_type,derivative_entry S L c x]

end Level

end Curvature.Strategy.NormalGraph
