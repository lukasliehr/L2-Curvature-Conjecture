import Curvature.Initial.RowRegular.Geometry

/-!
# Scalar fields and their spatial Hessians on each side

Conjugation on the right is a real linear transformation. Derivatives
of a spatially constant angular background vanish throughout the open
exterior, also after the second spatial differentiation.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.RowRegular
open Angular (Sphere Space)
open StructuredSymbol (Pair)
open RowFields (symbol scalar)
open Rows (Side Kind)
open Sobolev (axis)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2304
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

theorem exterior_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} {r : ℝ} {a : E} (h : ∀ x, r < ‖x‖ → f x = a)
    (x : Space) (hx : r < ‖x‖) : fderiv ℝ f x = 0 := by
  have he : f =ᶠ[𝓝 x] fun _ => a := (isOpen_lt continuous_const continuous_norm
    |>.eventually_mem hx).mono h
  rw [he.fderiv_eq,fderiv_const_apply]

variable (P : Pair) (s : Side)

theorem symbol_smooth : ContMDiff I 𝓘(ℝ,ℂ) ∞
    (fun z : Space × Sphere => symbol P s z.2 z.1) := by
  cases s with
  | left => exact P.b_smooth
  | right => exact Complex.conjCLE.contDiff.contMDiff.comp P.c_smooth

theorem scalar_smooth (k : Kind) : ContMDiff I 𝓘(ℝ,ℂ) ∞
    (fun z : Space × Sphere => scalar P s k z.2 z.1) := by
  cases k with
  | geo => exact Complex.ofRealCLM.contDiff.contMDiff.comp (log_smooth P)
  | sym => exact symbol_smooth P s

theorem symbol_exterior (w : Sphere) :
    ∃ c : ℂ, ∀ x : Space, P.G.R₀ < ‖x‖ → symbol P s w x = c := by
  cases s with
  | left => exact ⟨P.b.background w,fun x hx => P.b.eq_background x w hx.le⟩
  | right => exact ⟨star (P.c.background w),fun x hx =>
      congrArg star (P.c.eq_background x w hx.le)⟩

theorem scalar_exterior (k : Kind) (w : Sphere) :
    ∃ c : ℂ, ∀ x : Space, P.G.R₀ < ‖x‖ → scalar P s k w x = c := by
  cases k with
  | geo =>
    refine ⟨0,fun x hx => ?_⟩
    rw [scalar,log_exterior P w x hx,Complex.ofReal_zero]
  | sym => exact symbol_exterior P s w

theorem symbol_derivative_exterior (w : Sphere) (x : Space) (hx : P.G.R₀ < ‖x‖) :
    fderiv ℝ (symbol P s w) x = 0 := by
  obtain ⟨c,hc⟩ := symbol_exterior P s w
  exact exterior_derivative hc x hx

theorem scalar_derivative_exterior (k : Kind) (w : Sphere) (x : Space) (hx : P.G.R₀ < ‖x‖) :
    fderiv ℝ (scalar P s k w) x = 0 := by
  obtain ⟨c,hc⟩ := scalar_exterior P s k w
  exact exterior_derivative hc x hx

theorem hessian_smooth {f : Space × Sphere → ℝ} (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f)
    (i j : Fin 3) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun z : Space × Sphere =>
      P.G.metric.hess (fun x => f (x,z.2)) z.1 (axis i) ((P.G.phase z.2).project z.1 (axis j))) := by
  have hi : ContMDiff I 𝓘(ℝ,Space) ∞ (fun _ : Space × Sphere => axis i) := contMDiff_const
  have hj := project_smooth P j
  have hd := partial_smooth hf
  exact (((partial_smooth hd).clm_apply hi).clm_apply hj).sub
    (hd.clm_apply (((connection_smooth P).clm_apply hi).clm_apply hj))

theorem complex_hessian_smooth (k : Kind) (i j : Fin 3) :
    ContMDiff I 𝓘(ℝ,ℂ) ∞ (fun z : Space × Sphere =>
      P.G.metric.complexHessian (scalar P s k z.2) z.1 (axis i)
        ((P.G.phase z.2).project z.1 (axis j))) := by
  have h := scalar_smooth P s k
  have hr := hessian_smooth P (Complex.reCLM.contDiff.contMDiff.comp h) i j
  have hi := hessian_smooth P (Complex.imCLM.contDiff.contMDiff.comp h) i j
  exact Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp (hr.prodMk_space hi)

theorem hessian_exterior {f : Space → ℝ} {a : ℝ} (hf : ∀ x, P.G.R₀ < ‖x‖ → f x = a)
    (x : Space) (hx : P.G.R₀ < ‖x‖) (v z : Space) : P.G.metric.hess f x v z = 0 := by
  rw [Double.Metric.hess,Chart.scalarHessian,Chart.oneFormD_apply,
    exterior_derivative (exterior_derivative hf) x hx,exterior_derivative hf x hx]
  simp

theorem complex_hessian_exterior (k : Kind) (w : Sphere) (x : Space)
    (hx : P.G.R₀ < ‖x‖) (v z : Space) :
    P.G.metric.complexHessian (scalar P s k w) x v z = 0 := by
  obtain ⟨c,hc⟩ := scalar_exterior P s k w
  apply Complex.ext
  · exact hessian_exterior P (f := fun y => (scalar P s k w y).re)
      (fun y hy => congrArg Complex.re (hc y hy)) x hx v z
  · exact hessian_exterior P (f := fun y => (scalar P s k w y).im)
      (fun y hy => congrArg Complex.im (hc y hy)) x hx v z

end Curvature.Initial.RowRegular
