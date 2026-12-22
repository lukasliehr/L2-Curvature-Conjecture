import Curvature.Measure.Divergence
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Real vector fields acting on complex tests

For `st:coarea:ibp` complex scalars are two-dimensional real
vector spaces. Differentiation commutes with the real projections
and obeys the ordinary, bilinear product rule.
-/

open Filter MeasureTheory Set Manifold
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.Coarea.Parts

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {f h : M → ℂ} {w : M → ℝ} {p : M}

local notation "I" => 𝓘(ℝ,E)
local notation "C" => 𝓘(ℝ,ℂ)
local notation "R" => 𝓘(ℝ,ℝ)

set_option backward.isDefEq.respectTransparency false

theorem projection (L : ℂ →L[ℝ] ℝ) (hf : MDifferentiableAt I C f p) (v : TangentSpace I p) :
    mvfderiv I (L ∘ f) p v = L (mvfderiv I f p v) := by
  have he := mfderiv_comp_apply p (L.differentiableAt.mdifferentiableAt (x := f p)) hf v
  rw [mfderiv_eq_fderiv,L.fderiv] at he
  exact he

theorem product (hf : MDifferentiableAt I C f p) (hh : MDifferentiableAt I C h p)
    (v : TangentSpace I p) :
    mvfderiv I (f*h) p v = f p * mvfderiv I h p v + h p * mvfderiv I f p v := by
  let B : ℂ × ℂ → ℂ := fun z => z.1 * z.2
  have hb : DifferentiableAt ℝ B (f p,h p) := differentiableAt_fst.mul differentiableAt_snd
  have he := mfderiv_comp (f := fun z => (f z,h z)) p hb.mdifferentiableAt (hf.prodMk_space hh)
  have ht : HasMFDerivAt I 𝓘(ℝ,ℂ × ℂ) (fun z => (f z,h z)) p
      ((mfderiv I C f p).prod (mfderiv I C h p)) :=
    ⟨hf.continuousAt.prodMk hh.continuousAt,hf.hasMFDerivAt.2.prodMk hh.hasMFDerivAt.2⟩
  rw [mfderiv_eq_fderiv,ht.mfderiv] at he
  refine (DFunLike.congr_fun he v).trans ?_
  unfold B
  rw [fderiv_fun_mul differentiableAt_fst differentiableAt_snd,fderiv_fst,fderiv_snd]
  rfl

theorem product_C1 (hf : ContMDiff I C 1 f) (hh : ContMDiff I C 1 h) :
    ContMDiff I C 1 (f*h) :=
  (show ContDiff ℝ 1 (fun z : ℂ × ℂ => z.1 * z.2) from
    contDiff_fst.mul contDiff_snd).contMDiff.comp (hf.prodMk_space hh)

theorem log_action (hw : MDifferentiableAt I R w p) (hp : 0 < w p) (v : TangentSpace I p) :
    mvfderiv I (Real.log ∘ w) p v = (w p)⁻¹ * mvfderiv I w p v := by
  have H := (Real.hasDerivAt_log hp.ne').hasFDerivAt
  have he := mfderiv_comp_apply p H.differentiableAt.mdifferentiableAt hw v
  rw [mfderiv_eq_fderiv,H.fderiv] at he
  exact he.trans (mul_comm (mvfderiv I w p v) (w p)⁻¹)

theorem off_support (hp : p ∉ tsupport f) (v : TangentSpace I p) :
    mvfderiv I f p v = 0 := by
  have hz : mvfderiv I f p = 0 :=
    ((notMem_tsupport_iff_eventuallyEq.mp hp).mfderiv_eq («I» := I) (I' := C)).trans
      (mvfderiv_const («I» := I) (0 : ℂ))
  rw [hz,zero_apply]

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    {X : ∀ p : M, TangentSpace 𝓘(ℝ,E) p}

theorem continuous_action (hX : ContMDiff I (I).tangent 1 (T% X)) (hf : ContMDiff I C 1 f) :
    Continuous (fun p => mvfderiv I f p (X p)) := by
  have hc (L : ℂ →L[ℝ] ℝ) : Continuous (fun p => L (mvfderiv I f p (X p))) :=
    (vector_action_continuous hX (L.contDiff.contMDiff.comp hf)).congr fun p =>
      projection L (hf.mdifferentiable one_ne_zero p) (X p)
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((hc Complex.reCLM).prodMk (hc Complex.imCLM))

theorem continuous_log (hX : ContMDiff I (I).tangent 1 (T% X))
    (hw : ContMDiff I R 1 w) (hp : ∀ p, 0 < w p) :
    Continuous (fun p => mvfderiv I (Real.log ∘ w) p (X p)) :=
  ((hw.continuous.inv₀ (fun p => (hp p).ne')).mul (vector_action_continuous hX hw)).congr
    fun p => (log_action (hw.mdifferentiable one_ne_zero p) (hp p) (X p)).symm

end Curvature.Coarea.Parts
