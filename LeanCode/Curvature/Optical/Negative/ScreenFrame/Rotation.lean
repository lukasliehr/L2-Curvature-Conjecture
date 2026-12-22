import Curvature.Geometry.OpticalBasic.Frame
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Rotating two screen vectors

For `st:fd109-2:screen-frame`, an angle that is zero at the centre
changes the derivative of the first frame vector there by its
differential times the second frame vector. Its cosine has vanishing
differential at that point.
-/

open Filter Module Set IsManifold Bundle
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ScreenField

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {g : BilinearField 𝓘(ℝ,E) M} {hg : SmoothMetric 𝓘(ℝ,E) g}
    {U : Set M} {s : ScreenField hg U}
    {X Y : TangentField E M} {p : M} {θ : M → ℝ}

local notation "I" => 𝓘(ℝ,E)
local notation "R" => 𝓘(ℝ,ℝ)

def turn (θ : M → ℝ) (X Y : TangentField E M) : TangentField E M :=
  (Real.cos ∘ θ) • X + (Real.sin ∘ θ) • Y

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem turn_apply (θ : M → ℝ) (X Y : TangentField E M) (p : M) :
    turn θ X Y p = Real.cos (θ p) • X p + Real.sin (θ p) • Y p := rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem turn_zero (hθ : θ p = 0) (X Y : TangentField E M) :
    turn θ X Y p = X p := by simp [turn_apply,hθ]

theorem isVector_turn (hθ : ContMDiffOn I R ∞ θ U) (hX : s.IsVector X) (hY : s.IsVector Y) :
    s.IsVector (turn θ X Y) := by
  have hc : ContMDiffOn I R ∞ (Real.cos ∘ θ) U :=
    Real.contDiff_cos.contMDiff.comp_contMDiffOn hθ
  have hs : ContMDiffOn I R ∞ (Real.sin ∘ θ) U :=
    Real.contDiff_sin.contMDiff.comp_contMDiffOn hθ
  exact ⟨(hc.smul_section hX.1).add_section (hs.smul_section hY.1),
    fun q hq => (s.fibre q).plane.add_mem
      ((s.fibre q).plane.smul_mem _ (hX.2 q hq)) ((s.fibre q).plane.smul_mem _ (hY.2 q hq))⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem act_comp (hθ : MDifferentiableAt I R θ p)
    {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f (θ p)) (Z : TangentField E M) :
    Curvature.act Z (f ∘ θ) p = Curvature.act Z θ p * deriv f (θ p) := by
  change mfderiv I R (f ∘ θ) p (Z p) = _
  rw [mfderiv_comp_apply _ hf.mdifferentiableAt hθ,mfderiv_eq_fderiv]
  change fderiv ℝ f (θ p) (Curvature.act Z θ p) = _
  rw [fderiv_eq_smul_deriv]
  rfl

theorem derivative_turn (hp : p ∈ U) (hθ : ContMDiffOn I R ∞ θ U) (h₀ : θ p = 0)
    (hX : s.IsVector X) (hY : s.IsVector Y) (Z : TangentField E M) :
    s.vectorDerivative Z (turn θ X Y) p =
      s.vectorDerivative Z X p + Curvature.act Z θ p • Y p := by
  have ht := (hθ.contMDiffAt (s.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)
  have hc := Real.differentiableAt_cos.mdifferentiableAt.comp p ht
  have hs := Real.differentiableAt_sin.mdifferentiableAt.comp p ht
  have hd := (hX.1.contMDiffAt (s.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)
  have hd' := (hY.1.contMDiffAt (s.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)
  have he := hg.cov_linear_field Z (hc.smul_section hd) (hs.smul_section hd') 1
  rw [one_smul,one_smul,hg.cov_leibniz Z hd hc,hg.cov_leibniz Z hd' hs,
    act_comp ht Real.differentiableAt_cos,act_comp ht Real.differentiableAt_sin] at he
  simp only [Function.comp_apply,Real.deriv_cos,Real.deriv_sin,h₀,Real.sin_zero,
    Real.cos_zero,neg_zero,mul_zero,mul_one,zero_smul,one_smul,zero_add,add_zero] at he
  change (s.fibre p).proj (hg.cov Z ((Real.cos ∘ θ) • X + (Real.sin ∘ θ) • Y) p) = _
  rw [he,map_add,map_smul,Screen.proj_eq _ (hY.2 p hp)]
  rfl

variable {e : Fin 2 → TangentField E M}

def rotate (θ : M → ℝ) (e : Fin 2 → TangentField E M) :=
  ![turn θ (e 0) (e 1),turn (-θ) (e 1) (e 0)]

theorem IsFrame.rotate (h : s.IsFrame e) (hθ : ContMDiffOn I R ∞ θ U) :
    s.IsFrame (ScreenField.rotate θ e) := by
  refine ⟨?_,?_,h.rank⟩
  · intro i
    fin_cases i
    · exact isVector_turn hθ (h.vector 0) (h.vector 1)
    · exact isVector_turn hθ.neg (h.vector 1) (h.vector 0)
  intro q hq i j
  have hh := Real.sin_sq_add_cos_sq (θ q)
  fin_cases i <;> fin_cases j <;>
    simp [ScreenField.rotate,turn_apply,Real.cos_neg,Real.sin_neg,map_add,map_smul,
      h.ortho q hq] <;> nlinarith only [hh]

end Curvature.Optical.ScreenField
