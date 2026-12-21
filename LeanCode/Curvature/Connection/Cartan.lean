import Curvature.Connection.Cartan.Bracket

/-!
# Cartan's identity in a moving Lorentz frame

Lemma 37.5 (`st:connection:cartan-lemma`). Differentiating a vector
component includes the metric derivative of its dual frame. The
resulting correction is exactly left multiplication by the mixed
connection matrix. No frame is held fixed along the vector fields.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection.Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

variable {V X Y : ∀ q : M, TangentSpace I q}

private theorem dual_correction (p : M) (u v : TangentSpace I p) (i : Fin 4) :
    sign i * g p v (C.metric.vectorDerivative (C.e i) p u) =
      -(∑ l, C.Aform p u i l * (C.frame p).repr v l) := by
  conv_lhs => rw [← (C.frame p).sum_repr v]
  rw [map_sum,sum_apply,Finset.mul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h := C.skew p u l i
  rw [C.lower_Aform,C.lower_Aform] at h
  rw [map_smul,smul_apply,smul_eq_mul,C.metric.symm p (C.frame p l)]
  change sign i * ((C.frame p).repr v l *
    g p (C.metric.vectorDerivative (C.e i) p u) (C.e l p)) = _
  rw [h,C.Aform_entry]
  ring

theorem derivative_component (hV : SmoothField I V) (p : M) (u : TangentSpace I p) (i : Fin 4) :
    (C.frame p).repr (C.metric.vectorDerivative V p u) i =
      mvfderiv I (fun q => (C.frame q).repr (V q) i) p u +
        ∑ l, C.Aform p u i l * (C.frame p).repr (V p) l := by
  have he : (fun q => (C.frame q).repr (V q) i) =
      fun q => sign i * g q (V q) (C.e i q) := funext fun _ => C.coord _ _ _
  have hh : mvfderiv I (fun q => sign i * g q (V q) (C.e i q)) p u =
      sign i * mvfderiv I (fun q => g q (V q) (C.e i q)) p u := by
    cases i using Fin.cases with
    | zero => simp only [sign_zero,neg_one_mul,mvfderiv_fun_neg,neg_apply]
    | succ i => simp only [sign_succ,one_mul]
  rw [he,hh,C.metric.pair_deriv (X := V) (Y := C.e i) hV (C.smooth i),mul_add,C.dual_correction,C.coord p _ i]
  ring

theorem second_component (hY : SmoothField I Y) (X : ∀ q : M, TangentSpace I q)
    (p : M) (i j : Fin 4) :
    (C.frame p).repr (C.metric.vectorDerivative
      (fun q => C.metric.vectorDerivative (C.e j) q (Y q)) p (X p)) i =
      D I X (fun q => C.Aform q (Y q) i j) p +
        (C.Aform p (X p) * C.Aform p (Y p)) i j := by
  rw [C.derivative_component (C.metric.smooth_vectorDerivative (X := C.e j) C.atlas hY (C.smooth j)),
    Matrix.mul_apply]
  rfl

theorem cartan (hX : SmoothField I X) (hY : SmoothField I Y) (p : M) :
    C.Fform p (X p) (Y p) =
      matrix (D I X) (fun q => C.Aform q (Y q)) p -
      matrix (D I Y) (fun q => C.Aform q (X q)) p -
      C.Aform p (VectorField.mlieBracket I X Y p) +
      comm (C.Aform p (X p)) (C.Aform p (Y p)) := by
  ext i j
  change (C.frame p).repr (C.metric.mixed p (X p) (Y p) (C.e j p)) i = _
  rw [C.curvature_op (Z := C.e j) hX hY (C.smooth j),map_sub,map_sub,Finsupp.sub_apply,Finsupp.sub_apply,
    C.second_component hY X,C.second_component hX Y]
  simp only [comm,matrix,Matrix.add_apply,Matrix.sub_apply,Matrix.of_apply]
  change _ - (C.Aform p (VectorField.mlieBracket I X Y p)) i j = _
  ring

theorem cartan_frame (μ ν : Fin 4) (p : M) :
    C.F μ ν p =
      matrix (D I (C.e μ)) (C.A ν) p - matrix (D I (C.e ν)) (C.A μ) p -
      (∑ l, C.structureCoeff μ ν l p • C.A l p) + comm (C.A μ p) (C.A ν p) := by
  rw [F,C.cartan (X := C.e μ) (Y := C.e ν) (C.smooth μ) (C.smooth ν),C.lie_frame,map_sum]
  simp only [map_smul,A]
  rfl

end Curvature.Connection.Setting
