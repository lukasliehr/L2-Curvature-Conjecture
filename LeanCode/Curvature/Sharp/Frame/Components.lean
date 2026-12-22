import Curvature.Sharp.Frame.Basic
import Curvature.Geometry.MetricDefinitions.Pairing
import Curvature.Tensor.Derivative

/-!
# Real horizontal tensors in orthonormal components

Concatenate the upper and lower words in that order. On upper
slots the dual frame is obtained by lowering the frame vectors.
The inverse reconstructs the mixed tensor from the same words,
including the empty word in rank zero.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Sharp.Frame
open Sobolev (L2Class axis)
open Heat.Plane (Comparable)

abbrev basis : Basis₂ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

def words (p q : ℕ) : Tensor.Index (Fin 2) p q ≃ Word (p+q) := Fin.appendEquiv p q

def reorder (p q : ℕ) : (Tensor.Index (Fin 2) p q → ℝ) ≃ₗ[ℝ] ListSpace (p+q) where
  toFun f := WithLp.toLp 2 fun w => f ((words p q).symm w)
  invFun v := fun ij => v (words p q ij)
  left_inv f := funext fun _ => congrArg f ((words p q).symm_apply_apply _)
  right_inv v := PiLp.ext fun _ => congrArg (⇑v) ((words p q).apply_symm_apply _)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def components (e : Basis₂) (p q : ℕ) : Tensor X p q ≃ₗ[ℝ] ListSpace (p+q) :=
  (Tensor.components e p q).trans (reorder p q)

theorem components_apply (e : Basis₂) (p q : ℕ) (F : Tensor X p q) (w : Word (p+q)) :
    components e p q F w = Tensor.components e p q F ((words p q).symm w) := rfl

theorem components_append (e : Basis₂) (p q : ℕ) (F : Tensor X p q) (I : Word p) (J : Word q) :
    components e p q F (Fin.append I J) = Tensor.components e p q F (I,J) :=
  congrArg (Tensor.components e p q F) ((words p q).symm_apply_apply (I,J))

theorem reconstruct (e : Basis₂) (p q : ℕ) (v : ListSpace (p+q)) :
    (components e p q).symm v =
      ∑ I : Word p, ∑ J : Word q,
        v (Fin.append I J) • Tensor.elementary (e ∘ I) (e.dualBasis ∘ J) := by
  refine (Tensor.expansion e _).trans ?_
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  rw [← components_append,(components e p q).apply_symm_apply]

variable {p q : ℕ}

def Regular (F : X → Tensor X p q) : Prop :=
  ∀ I J, ContDiff ℝ ∞ (fun x => Tensor.components basis p q (F x) (I,J))

def Borel (F : X → Tensor X p q) : Prop :=
  ∀ I J, Measurable (fun x => Tensor.components basis p q (F x) (I,J))

namespace Leaf
variable {K : ℝ} {M : ℝ≥0∞} (L : Leaf K M)


theorem orthogonal (x : X) : Observer.OrthoFrame (L.P.g x).toBilinForm (L.e x) :=
  L.ortho x

theorem dual (x : X) (i : Fin 2) (v : X) : (L.e x).dualBasis i v = L.P.g x v (L.e x i) :=
  (Basis.dualBasis_apply _ _ _).trans ((L.orthogonal x).coord v i).symm

def flat (x : X) : X ≃ₗ[ℝ] Dual ℝ X := L.P.riemannian.flat x

theorem dual_eq (x : X) (i : Fin 2) :
    (L.e x).dualBasis i = L.flat x (L.e x i) := by
  ext1 v
  exact (L.dual x i v).trans (L.P.symm x v _)

theorem lowered (x : X) (F : Tensor X p q) (I : Word p) (J : Word q) :
    components (L.e x) p q F (Fin.append I J) =
      Tensor.evaluate ((L.flat x) ∘ L.e x ∘ I) (L.e x ∘ J) F := by
  rw [components_append,Tensor.components_eq_evaluate]
  exact congrArg (fun u => Tensor.evaluate u _ F) (funext fun i => L.dual_eq x (I i))

theorem pairing (x : X) (F G : Tensor X p q) :
    Tensor.metricPair (L.flat x) p q F G =
      ⟪components (L.e x) p q F,components (L.e x) p q G⟫_ℝ := by
  have he (i j) : L.flat x (L.e x i) (L.e x j) = if i = j then 1 else 0 := L.ortho x i j
  rw [Tensor.metricPair_ortho he,PiLp.inner_apply,← (words p q).sum_comp]
  exact Finset.sum_congr rfl fun ij _ => by
    obtain ⟨I,J⟩ := ij
    change _ = ⟪components _ _ _ _ (Fin.append I J),components _ _ _ _ (Fin.append I J)⟫_ℝ
    rw [components_append,components_append,Real.inner_apply,mul_comm]

theorem length_eq (x : X) (F : Tensor X p q) :
    Tensor.metricNorm (L.flat x) F = ‖components (L.e x) p q F‖ := by
  rw [Tensor.metricNorm,L.pairing,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

def list (F : X → Tensor X p q) (x : X) := components (L.e x) p q (F x)

def tensor (p q : ℕ) (f : X → ListSpace (p+q)) (x : X) := (components (L.e x) p q).symm (f x)

theorem list_tensor (p q : ℕ) (f : X → ListSpace (p+q)) : L.list (L.tensor p q f) = f :=
  funext fun _ => LinearEquiv.apply_symm_apply _ _

theorem tensor_list (F : X → Tensor X p q) : L.tensor p q (L.list F) = F :=
  funext fun _ => LinearEquiv.symm_apply_apply _ _

theorem coframe_smooth (i j : Fin 2) :
    ContDiff ℝ ∞ (fun x => Tensor.transition basis (L.e x) i j) := by
  simp only [Tensor.transition_apply,L.dual]
  exact (L.P.smooth.clm_apply contDiff_const).clm_apply (L.smooth i)

theorem frame_smooth (i j : Fin 2) :
    ContDiff ℝ ∞ (fun x => Tensor.transition (L.e x) basis i j) :=
  (basis.dualBasis i).toContinuousLinearMap.contDiff.comp (L.smooth j)

private theorem smooth_change {e b : X → Basis₂}
    (h₁ : ∀ i j, ContDiff ℝ ∞ (fun x => Tensor.transition (b x) (e x) i j))
    (h₂ : ∀ i j, ContDiff ℝ ∞ (fun x => Tensor.transition (e x) (b x) i j))
    {F : X → Tensor X p q}
    (hF : ∀ I J, ContDiff ℝ ∞ (fun x => Tensor.components (b x) p q (F x) (I,J)))
    (I : Word p) (J : Word q) :
    ContDiff ℝ ∞ (fun x => Tensor.components (e x) p q (F x) (I,J)) := by
  simp_rw [fun x => Tensor.components_transition (b x) (e x) (F x) I J]
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    ((contDiff_prod fun a _ => h₁ (I a) (i a)).mul
      (contDiff_prod fun a _ => h₂ (j a) (J a))).mul (hF i j)

theorem smooth_iff (F : X → Tensor X p q) : Regular F ↔ ContDiff ℝ ∞ (L.list F) := by
  constructor
  · intro h
    apply (contDiff_piLp 2).mpr
    intro w
    exact smooth_change (b := fun _ => basis) (e := L.e) L.coframe_smooth L.frame_smooth h
      ((words p q).symm w).1 ((words p q).symm w).2
  · intro h
    apply smooth_change (e := fun _ => basis) (b := L.e) L.frame_smooth L.coframe_smooth
    intro I J
    have hh := (contDiff_piLp 2).mp h (Fin.append I J)
    simp only [list,components_append] at hh
    exact hh

end Leaf
end Curvature.Sharp.Frame
