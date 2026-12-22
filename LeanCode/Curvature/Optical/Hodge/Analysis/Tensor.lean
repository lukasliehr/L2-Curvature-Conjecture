import Curvature.Optical.Hodge.Analysis.Connection

/-!
# Identification of the component gradient with the tensor derivative

Definition 76.1 (`st:hodge:setting`), parts (6) and (7). Once the
upper slots are lowered, a section of any rank is determined by its
values on words of frame vectors. The derivative in the first
covariant slot is the Levi-Civita derivative on the actual plane.
-/

open Filter MeasureTheory Module Set IsManifold Bundle
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Hodge.Setting

open Sharp (X)
open Sharp.Frame (basis Word ListSpace)
open Tensor (RegularOn)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s t : ℝ} (H : Setting s E M) {r : ℕ}

local notation "I" => 𝓘(ℝ,X)
local notation "Field" => Tensor.Field X X 0 r

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

def encode (t : ℝ) (F : Field) (x : X) : ListSpace r :=
  WithLp.toLp 2 fun w => value (F x) (H.e t x ∘ w)

def decode (t : ℝ) (u : X → ListSpace r) : Field := fun x =>
  (Tensor.components (H.e t x) 0 r).symm fun ij => u x ij.2

theorem encode_apply (t : ℝ) (F : Field) (x : X) (w : Word r) :
    H.encode t F x w = value (F x) (H.e t x ∘ w) := rfl

theorem encode_eq (t : ℝ) (F : Field) (x : X) (w : Word r) (a : Word 0) :
    H.encode t F x w = Tensor.components (H.e t x) 0 r (F x) (a,w) := by
  rw [Tensor.components_eq_evaluate, Subsingleton.elim ((H.e t x).dualBasis ∘ a) Fin.elim0]
  rfl

theorem encode_decode (t : ℝ) (u : X → ListSpace r) : H.encode t (H.decode t u) = u := by
  funext x
  apply PiLp.ext
  intro w
  rw [H.encode_eq t _ _ _ Fin.elim0,decode,LinearEquiv.apply_symm_apply]

theorem decode_encode (t : ℝ) (F : Field) : H.decode t (H.encode t F) = F := by
  funext x
  apply (Tensor.components (H.e t x) 0 r).injective
  change Tensor.components (H.e t x) 0 r (H.decode t (H.encode t F) x) = _
  rw [decode,LinearEquiv.apply_symm_apply]
  funext ij
  exact H.encode_eq t F x ij.2 ij.1

theorem encode_smooth (ht : t ∈ Icc 0 s) {F : Field} (hF : RegularOn basis ∞ F univ) :
    ContDiff ℝ ∞ (H.encode t F) := by
  refine (contDiff_piLp 2).mpr fun w => ?_
  exact contMDiff_iff_contDiff.mp (contMDiffOn_univ.mp
    (smooth_value (X := fun i => H.axis t (w i)) isOpen_univ hF
      (fun i => (H.axis_smooth ht (w i)).contMDiffOn)))

theorem decode_value (ht : t ∈ Icc 0 s) (u : X → ListSpace r) (x : X) (v : Fin r → X) :
    value (H.decode t u x) v =
      ∑ w : Word r, u x w * ∏ j, H.γ (t,x) (v j) (H.e t x (w j)) := by
  have he : Observer.OrthoFrame (H.γ (t,x)).toBilinForm (H.e t x) := H.parallel.ortho t ht x
  have h (i : Fin 2) (z : X) : (H.e t x).dualBasis i z = H.γ (t,x) z (H.e t x i) :=
    (Basis.dualBasis_apply _ _ _).trans (he.coord z i).symm
  rw [Tensor.expansion (H.e t x) (H.decode t u x), Fintype.sum_subsingleton _ Fin.elim0]
  simp only [decode, LinearEquiv.apply_symm_apply, value, map_sum, map_smul,
    Tensor.evaluate_elementary, Finset.univ_eq_empty (α := Fin 0), Finset.prod_empty, one_mul,
    Function.comp_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun w _ => congrArg (u x w * ·) ?_
  exact Finset.prod_congr rfl fun j _ => h _ _

theorem decode_regular (ht : t ∈ Icc 0 s) {u : X → ListSpace r} (hu : ContDiff ℝ ∞ u) :
    RegularOn basis ∞ (H.decode t u) univ := by
  apply regular_of_values basis isOpen_univ
  intro W ho _ Y hY
  apply contMDiffOn_iff_contDiffOn.mpr
  simp_rw [H.decode_value ht]
  have hγ : ContDiff ℝ ∞ (fun x => H.γ (t,x)) :=
    contDiffOn_univ.mp (H.γ_smooth.comp (f := fun x => (t,x))
      (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht,hx⟩)
  refine ContDiffOn.sum fun w _ => ((contDiff_piLp 2).mp hu w).contDiffOn.mul ?_
  exact contDiffOn_prod fun i _ =>
    (hγ.contDiffOn.clm_apply (contMDiffOn_vectorSpace_iff_contDiffOn.mp (hY i))).clm_apply
      (H.axis_regular ht (w i)).contDiffOn

theorem axis_expansion (ht : t ∈ Icc 0 s) (x : X) (i k : Fin 2) :
    (H.γ_metric ht).cov (H.axis t i) (H.axis t k) x =
      ∑ j, H.omega ht i j k x • H.e t x j := by
  have he : Observer.OrthoFrame (H.γ (t,x)).toBilinForm (H.e t x) := H.parallel.ortho t ht x
  exact ((H.e t x).sum_repr _).symm.trans (Finset.sum_congr rfl fun j _ =>
    congrArg (· • H.e t x j) (he.coord _ j).symm)

private theorem replaced (ht : t ∈ Icc 0 s) (F : Field) (x : X) (i : Fin 2)
    (w : Word r) (k : Fin r) :
    value (F x) (Function.update (H.e t x ∘ w) k
      ((H.γ_metric ht).cov (H.axis t i) (H.axis t (w k)) x)) =
    ∑ j, H.omega ht i j (w k) x • H.encode t F x (Function.update w k j) := by
  letI := tangent_finite I x
  let L := (Tensor.covariantEquiv X r (F x)).toLinearMap (H.e t x ∘ w) k
  rw [H.axis_expansion ht,value,← Tensor.covariant_apply]
  change L (∑ j, H.omega ht i j (w k) x • H.e t x j) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, H.encode_apply, Function.comp_update,value,← Tensor.covariant_apply]
  rfl

theorem gradient_components (ht : t ∈ Icc 0 s) {F : Field} (hF : RegularOn basis ∞ F univ)
    (x : X) (i : Fin 2) (w : Word r) :
    H.grad ht (H.encode t F) x i w =
      value (Tensor.covariantDerivative basis (H.γ_metric ht).toSmoothMetric F x)
        (Fin.cons (H.e t x i) (H.e t x ∘ w)) := by
  letI := tangent_finite I x
  let a := H.encode t F
  let L : ListSpace r →L[ℝ] ℝ := EuclideanSpace.proj w
  have hd := L.hasFDerivAt.comp x ((H.encode_smooth ht hF).differentiable (by simp) x).hasFDerivAt
  have he : act (H.axis t i) (fun y => value (F y) (fun j => H.axis t (w j) y)) x =
      fderiv ℝ a x (H.e t x i) w := by
    change mvfderiv I (L ∘ a) x (H.e t x i) = _
    rw [mvfderiv,mfderiv_eq_fderiv]
    exact DFunLike.congr_fun hd.fderiv (H.e t x i)
  have hc := covAlong_value (H.γ_metric ht).toSmoothMetric isOpen_univ (mem_univ x) hF
    (H.axis t i) (X := fun j => H.axis t (w j)) (fun j => (H.axis_smooth ht (w j)).contMDiffOn)
  rw [he] at hc
  change H.conn ht a x i w = _
  rw [conn, PiLp.sub_apply, Components.action_apply, ← value_insert, Tensor.covariantDerivative_insert]
  refine Eq.trans ?_ hc.symm
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun k _ => (H.replaced ht F x i w k).symm)

end Curvature.Optical.Hodge.Setting
