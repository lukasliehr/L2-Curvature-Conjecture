import Curvature.Initial.Double.Metric

/-!
# Real differentials and complex amplitudes

Definition `st:initial-dd:setting`. The two entries of a complex
vector are real vector fields. Divergence, gradient and Hessian
extend on those entries. Products use the real differential of
the complex-valued function.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Double
open Parabolic.Graph (Ambient)

abbrev ComplexField := (Ambient → Ambient) × (Ambient → Ambient)

def multiple (F : Ambient → ℂ) (V : Ambient → Ambient) : ComplexField :=
  (fun x => (F x).re • V x,fun x => (F x).im • V x)

def product (F : Ambient → ℂ) (V : ComplexField) : ComplexField :=
  ((multiple F V.1).1 - (multiple F V.2).2,(multiple F V.1).2 + (multiple F V.2).1)

def complexD (F : Ambient → ℂ) (V : ComplexField) (x : Ambient) :=
  fderiv ℝ F x (V.1 x) + Complex.I * fderiv ℝ F x (V.2 x)

namespace Metric
variable (M : Metric)

def complexGradient (F : Ambient → ℂ) : ComplexField :=
  (M.grad (fun x => (F x).re),M.grad (fun x => (F x).im))

def complexHessian (F : Ambient → ℂ) (x v w : Ambient) : ℂ :=
  ⟨M.hess (fun y => (F y).re) x v w,M.hess (fun y => (F y).im) x v w⟩

def complexDiv (V : ComplexField) (x : Ambient) : ℂ := ⟨M.div V.1 x,M.div V.2 x⟩

def complexLength (x : Ambient) (v : Ambient × Ambient) :=
  Real.sqrt (M.dot x v.1 v.1 + M.dot x v.2 v.2)

def complexTensorLength {r t : ℕ} (x : Ambient)
    (T : ForcedStrip.AmbientTensor r t × ForcedStrip.AmbientTensor r t) :=
  Real.sqrt (M.tensorLength x T.1 ^ 2 + M.tensorLength x T.2 ^ 2)

variable {x : Ambient} {V W : Ambient → Ambient}

theorem divergence_add (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x) :
    M.div (V + W) x = M.div V x + M.div W x := by
  have he : M.nabla (V + W) x = M.nabla V x + M.nabla W x := by
    apply ContinuousLinearMap.ext
    intro v
    rw [add_apply,nabla_apply,nabla_apply,nabla_apply,fderiv_add hV hW,add_apply,
      Pi.add_apply,map_add,add_add_add_comm]
  rw [div_trace,he,map_add,div_trace,div_trace]

theorem divergence_sub (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x) :
    M.div (V - W) x = M.div V x - M.div W x := by
  have he : M.nabla (V - W) x = M.nabla V x - M.nabla W x := by
    apply ContinuousLinearMap.ext
    intro v
    rw [sub_apply,nabla_apply,nabla_apply,nabla_apply,fderiv_sub hV hW,sub_apply,
      Pi.sub_apply,map_sub]
    abel
  rw [div_trace,he,map_sub,div_trace,div_trace]

theorem divergence_product {f : Ambient → ℝ} (hf : DifferentiableAt ℝ f x)
    (hV : DifferentiableAt ℝ V x) :
    M.div (fun y => f y • V y) x = fderiv ℝ f x (V x) + f x * M.div V x := by
  have he : M.nabla (fun y => f y • V y) x =
      (fderiv ℝ f x).smulRight (V x) + f x • M.nabla V x := by
    apply ContinuousLinearMap.ext
    intro v
    erw [nabla_apply,(hf.hasFDerivAt.smul hV.hasFDerivAt).fderiv]
    simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,nabla_apply,
      map_smul,smul_add]
    abel
  rw [div_trace,he,map_add,map_smul,smul_eq_mul,div_trace]
  exact congrArg (· + f x * Chart.traceL (M.nabla V x))
    (LinearMap.trace_smulRight (fderiv ℝ f x).toLinearMap (V x))

variable {F : Ambient → ℂ}

theorem complex_product (hf : DifferentiableAt ℝ F x) (hV : DifferentiableAt ℝ V x) :
    M.complexDiv (multiple F V) x = fderiv ℝ F x (V x) + F x * (M.div V x : ℂ) := by
  have hr := Complex.reCLM.hasFDerivAt.comp x hf.hasFDerivAt
  have hi := Complex.imCLM.hasFDerivAt.comp x hf.hasFDerivAt
  have he : (multiple F V).1 = (fun y => (Complex.reCLM ∘ F) y • V y) := rfl
  have he' : (multiple F V).2 = (fun y => (Complex.imCLM ∘ F) y • V y) := rfl
  rw [complexDiv,he,he',M.divergence_product hr.differentiableAt hV,
    M.divergence_product hi.differentiableAt hV,hr.fderiv,hi.fderiv]
  apply Complex.ext <;> simp

theorem complex_vector_product (hf : DifferentiableAt ℝ F x) {T : ComplexField}
    (h₁ : DifferentiableAt ℝ T.1 x) (h₂ : DifferentiableAt ℝ T.2 x) :
    M.complexDiv (product F T) x = complexD F T x + F x * M.complexDiv T x := by
  have hr := (Complex.reCLM.hasFDerivAt.comp x hf.hasFDerivAt).differentiableAt
  have hi := (Complex.imCLM.hasFDerivAt.comp x hf.hasFDerivAt).differentiableAt
  have he : M.complexDiv (product F T) x =
      M.complexDiv (multiple F T.1) x + Complex.I * M.complexDiv (multiple F T.2) x := by
    have hu : DifferentiableAt ℝ (multiple F T.1).1 x := hr.smul h₁
    have hv : DifferentiableAt ℝ (multiple F T.1).2 x := hi.smul h₁
    have hw : DifferentiableAt ℝ (multiple F T.2).1 x := hr.smul h₂
    have hz : DifferentiableAt ℝ (multiple F T.2).2 x := hi.smul h₂
    simp only [complexDiv,product,M.divergence_sub hu hz,
      M.divergence_add hv hw]
    apply Complex.ext <;> simp [sub_eq_add_neg]
  have hc : M.complexDiv T x = (M.div T.1 x : ℂ) + Complex.I * (M.div T.2 x : ℂ) := by
    apply Complex.ext <;> simp [complexDiv]
  rw [he,M.complex_product hf h₁,M.complex_product hf h₂,hc,complexD]
  ring

end Metric
end Curvature.Initial.Double
