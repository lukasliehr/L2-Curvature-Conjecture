import Curvature.Geometry.Current.Estimate
import Curvature.Measure.Coarea.SlabDivergence.Joint

/-!
# The divergence of complexified fields

The complex linear extension of the spacetime divergence in `st:A-exact:notation` and the product
rule in part (1) of `st:a17-oriented-gram:background`. A complexified field is `V+iW` with real
fields `V, W`. The product rule holds at each point at which the data are differentiable, so also at
the caps, where the derivatives are the one-sided derivatives in a chart.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.HessianProjection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [IsManifold I ∞ M] {g : BilinearField I M} (hg : SmoothMetric I g) {p : M}
    {V W : ∀ q : M, TangentSpace I q}

/-- `Div(fV) = f Div V + df(V)` for a real scalar. -/
theorem divergence_smul {f : M → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ,ℝ) f p)
    (hV : MDifferentiableAt I I.tangent (T% V) p) :
    Current.divergence hg (fun q => f q • V q) p =
      f p * Current.divergence hg V p + mvfderiv I f p (V p) := by
  letI := tangent_finite I p
  have he : (hg.vectorDerivative (fun q => f q • V q) p).toLinearMap =
      f p • (hg.vectorDerivative V p).toLinearMap + (mvfderiv I f p).toLinearMap.smulRight (V p) :=
    LinearMap.ext fun v => Current.tangent_leibniz hg hf hV v
  refine (congrArg (LinearMap.trace ℝ _) he).trans ?_
  rw [map_add,map_smul,LinearMap.trace_smulRight]
  rfl

theorem divergence_add (hV : MDifferentiableAt I I.tangent (T% V) p)
    (hW : MDifferentiableAt I I.tangent (T% W) p) :
    Current.divergence hg (fun q => V q + W q) p =
      Current.divergence hg V p + Current.divergence hg W p := by
  have he : (hg.vectorDerivative (fun q => V q + W q) p).toLinearMap =
      (hg.vectorDerivative V p).toLinearMap + (hg.vectorDerivative W p).toLinearMap :=
    LinearMap.ext fun v => Current.tangent_add hg hV hW v
  exact (congrArg (LinearMap.trace ℝ _) he).trans (map_add _ _ _)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Differentiation commutes with the real and the imaginary part. -/
theorem complex_parts {f : M → ℂ} (hf : MDifferentiableAt I 𝓘(ℝ,ℂ) f p) :
    MDifferentiableAt I 𝓘(ℝ,ℝ) (fun q => (f q).re) p ∧
    MDifferentiableAt I 𝓘(ℝ,ℝ) (fun q => (f q).im) p ∧
    ∀ v : TangentSpace I p, mvfderiv I (fun q => (f q).re) p v = (mvfderiv I f p v).re ∧
      mvfderiv I (fun q => (f q).im) p v = (mvfderiv I f p v).im := by
  have key (L : ℂ →L[ℝ] ℝ) : MDifferentiableAt I 𝓘(ℝ,ℝ) (fun q => L (f q)) p ∧
      ∀ v : TangentSpace I p, mvfderiv I (fun q => L (f q)) p v = L (mvfderiv I f p v) := by
    have hL := L.differentiableAt (x := f p) |>.mdifferentiableAt
    refine ⟨hL.comp p hf,fun v => ?_⟩
    change mfderiv I 𝓘(ℝ,ℝ) (L ∘ f) p v = _
    rw [mfderiv_comp _ hL hf,mfderiv_eq_fderiv,ContinuousLinearMap.fderiv]
    rfl
  exact ⟨(key Complex.reCLM).1,(key Complex.imCLM).1,
    fun v => ⟨(key Complex.reCLM).2 v,(key Complex.imCLM).2 v⟩⟩

/-- The divergence of the complexified field `V+iW`. -/
def complexDivergence (V W : ∀ q : M, TangentSpace I q) (p : M) : ℂ :=
  Coarea.complexPart (Current.divergence hg V p) (Current.divergence hg W p)

/-- `Div(fJ) = f Div J + df(J)` for a complex scalar `f` and `J = V+iW`. The real and the imaginary
part of `fJ` are `(Re f)V-(Im f)W` and `(Re f)W+(Im f)V`, and `df(J) = df(V)+i df(W)`. -/
theorem complexDivergence_smul {f : M → ℂ} (hf : MDifferentiableAt I 𝓘(ℝ,ℂ) f p)
    (hV : MDifferentiableAt I I.tangent (T% V) p) (hW : MDifferentiableAt I I.tangent (T% W) p) :
    complexDivergence hg (fun q => (f q).re • V q + (-(f q).im) • W q)
        (fun q => (f q).re • W q + (f q).im • V q) p =
      f p * complexDivergence hg V W p +
        (mvfderiv I f p (V p) + mvfderiv I f p (W p) * Complex.I) := by
  obtain ⟨h₁,h₂,h₃⟩ := complex_parts hf
  have h₄ : MDifferentiableAt I 𝓘(ℝ,ℝ) (fun q => -(f q).im) p := h₂.neg
  have h₅ (v : TangentSpace I p) : mvfderiv I (fun q => -(f q).im) p v =
      -(mvfderiv I f p v).im := by
    rw [← (h₃ v).2]
    have h : mvfderiv I (-fun q => (f q).im) p = -mvfderiv I (fun q => (f q).im) p := mvfderiv_neg
    exact DFunLike.congr_fun h v
  have hs {a : M → ℝ} {X : ∀ q : M, TangentSpace I q} (ha : MDifferentiableAt I 𝓘(ℝ,ℝ) a p)
      (hX : MDifferentiableAt I I.tangent (T% X) p) :
      MDifferentiableAt I I.tangent (T% fun q => a q • X q) p := ha.smul_section hX
  rw [complexDivergence,divergence_add hg (hs h₁ hV) (hs h₄ hW),
    divergence_add hg (hs h₁ hW) (hs h₂ hV),divergence_smul hg h₁ hV,divergence_smul hg h₄ hW,
    divergence_smul hg h₁ hW,divergence_smul hg h₂ hV,(h₃ _).1,(h₃ _).1,(h₃ _).2,h₅,
    complexDivergence,Coarea.complexPart,Coarea.complexPart]
  apply Complex.ext <;> simp <;> ring

/-- The divergence of `fV` for a complex scalar `f` and a real field `V`. -/
def scaledDivergence (f : M → ℂ) (V : ∀ q : M, TangentSpace I q) (p : M) : ℂ :=
  complexDivergence hg (fun q => (f q).re • V q) (fun q => (f q).im • V q) p

theorem scaledDivergence_apply {f : M → ℂ} (hf : MDifferentiableAt I 𝓘(ℝ,ℂ) f p)
    (hV : MDifferentiableAt I I.tangent (T% V) p) :
    scaledDivergence hg f V p = f p * (Current.divergence hg V p : ℂ) + mvfderiv I f p (V p) := by
  obtain ⟨h₁,h₂,h₃⟩ := complex_parts hf
  rw [scaledDivergence,complexDivergence,divergence_smul hg h₁ hV,divergence_smul hg h₂ hV,
    (h₃ _).1,(h₃ _).2,Coarea.complexPart]
  apply Complex.ext <;> simp

end Curvature.Optical.HessianProjection
