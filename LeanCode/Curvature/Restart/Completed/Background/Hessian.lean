import Curvature.Geometry.Bochner.Scalar
import Curvature.Measure.Divergence.Weight
import Curvature.Restart.Completed.Compatibility
import Curvature.Restart.Completed.LocalH1

/-!
# Coordinate divergence and the weak Hessian

Item 5 of `st:restart:completed-wave:background`, for a nondegenerate metric of any signature.
The divergence of the raised differential of a C² scalar is the trace of its Hessian. An identity
between fields which extend continuously to a time cap holds there by density of the interior.
For a weak covector the Hessian entries are tested against compact smooth functions.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Topology Distributions
noncomputable section

namespace Curvature.Restart.Completed.Background

open Chart

section Trace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → Form E} {U : Set E}
    {f : E → ℝ} {x : E}

/-- The covariant derivative of the raised differential is the raised Hessian. -/
theorem gradient_derivative [CompleteSpace E] (hg : IsMetricOn g U) (hf : ContDiffOn ℝ 2 f U)
    (hx : x ∈ U) (v : E) :
    fderiv ℝ (scalarGradient g f) x v + christoffel g x v (scalarGradient g f x) =
      (g x).inverse (scalarHessian g f x v) := by
  have hn := hg.isOpen.mem_nhds hx
  have h₁ := hf.fderiv_of_isOpen hg.isOpen (m := 1) (by norm_num)
  have hc : ContDiffOn ℝ 1 (scalarGradient g f) U :=
    (hg.smooth_inverse.of_le (by simp)).clm_apply h₁
  have hd := ((hg.smooth.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have hα := ((h₁.contDiffAt hn).differentiableAt one_ne_zero).hasFDerivAt
  have hV := ((hc.contDiffAt hn).differentiableAt one_ne_zero).hasFDerivAt
  have he : g x (fderiv ℝ (scalarGradient g f) x v) +
      fderiv ℝ g x v (scalarGradient g f x) = fderiv ℝ (fderiv ℝ f) x v :=
    DFunLike.congr_fun (hasFDerivAt_unique_on (hg.isOpen.uniqueDiffOn _ hx) hx
      (hd.clm_apply hV) hα (fun _ hy => hg.scalarGradient_pairing f hy)) v
  apply (hg.invertible x hx).injective
  rw [(hg.invertible x hx).self_apply_inverse,map_add]
  ext w
  rw [add_apply,scalarHessian,oneFormD_apply,← he,add_apply,hg.compatible hx,
    hg.scalarGradient_pairing f hx]
  abel

variable [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The trace of the covariant derivative of a vector field. -/
def divergence (g : E → Form E) (Y : E → E) (x : E) : ℝ :=
  traceL (fderiv ℝ Y x + christoffel g x (Y x))

/-- The components of the raised differential. -/
theorem gradient_components (hg : IsMetricOn g U) (f : E → ℝ) (hx : x ∈ U) (b : Basis ι ℝ E)
    (i : ι) : b.repr (scalarGradient g f x) i =
      ∑ j, (gram (g x) b)⁻¹ i j * fderiv ℝ f x (b j) := by
  rw [hg.coord_inverse_gram hx b,hg.scalarGradient_pairing f hx]

theorem divergence_gradient (hg : IsMetricOn g U) (hf : ContDiffOn ℝ 2 f U) (hx : x ∈ U)
    (b : Basis ι ℝ E) : divergence g (scalarGradient g f) x =
      ∑ i, ∑ j, (gram (g x) b)⁻¹ i j * scalarHessian g f x (b i) (b j) := by
  letI := FiniteDimensional.complete ℝ E
  rw [← hg.metricTrace_eq_sum hx b,metricTrace,divergence]
  congr 1
  ext v
  exact (congrArg (fderiv ℝ (scalarGradient g f) x v + ·) (hg.christoffel_symm hx _ _)).trans
    (gradient_derivative hg hf hx v)

end Trace

section Cap

variable {X G : Type*} [TopologicalSpace X] [TopologicalSpace G] [T2Space G]

/-- Two continuous fields which agree in the interior agree at the caps. -/
theorem extend_to_cap {D : Set X} (hD : D ⊆ closure (interior D)) {A B : X → G}
    (hA : ContinuousOn A D) (hB : ContinuousOn B D) (h : EqOn A B (interior D)) : EqOn A B D :=
  h.of_subset_closure hA hB interior_subset hD

/-- A time strip of positive length is the closure of its interior. -/
theorem strip_closure {a b : ℝ} (hab : a < b) {O : Set X} (hO : IsOpen O) :
    Icc a b ×ˢ O ⊆ closure (interior (Icc a b ×ˢ O)) := by
  rw [interior_prod_eq,interior_Icc,hO.interior_eq,closure_prod_eq,closure_Ioo hab.ne]
  exact prod_mono le_rfl subset_closure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {g : E → Form E} {D : Set E}

/-- The density formula for the divergence at the caps, for the continuous extensions of the
coefficients and of their derivatives. -/
theorem divergence_cap (hD : D ⊆ closure (interior D)) (hg : IsMetricOn g (interior D))
    (b : OrthonormalBasis ι ℝ E) {Y V : E → E} {ρ : E → ℝ} {Dρ : E → E →L[ℝ] ℝ}
    {DV : E → E →L[ℝ] E} {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (hY : ∀ x ∈ interior D, DifferentiableAt ℝ Y x)
    (hρ : ContinuousOn ρ D) (hDρ : ContinuousOn Dρ D) (hV : ContinuousOn V D)
    (hDV : ContinuousOn DV D) (hΓ : ContinuousOn Γ D) (h₀ : ∀ x ∈ D, ρ x ≠ 0)
    (h₁ : ∀ x ∈ interior D, ρ x = metricDensity b (g x) ∧
      Dρ x = fderiv ℝ (fun y => metricDensity b (g y)) x ∧ V x = Y x ∧ DV x = fderiv ℝ Y x ∧
        Γ x = christoffel g x) :
    ∀ x ∈ D, traceL (DV x + Γ x (V x)) = (ρ x)⁻¹ * (ρ x * traceL (DV x) + Dρ x (V x)) := by
  refine extend_to_cap hD (traceL.continuous.comp_continuousOn (hDV.add (hΓ.clm_apply hV)))
    ((hρ.inv₀ h₀).mul ((hρ.mul (traceL.continuous.comp_continuousOn hDV)).add
      (hDρ.clm_apply hV))) fun x hx => ?_
  obtain ⟨e₁,e₂,e₃,e₄,e₅⟩ := h₁ x hx
  have hd : DifferentiableAt ℝ (fun y => metricDensity b (g y)) x :=
    ((hg.density_smooth b).contDiffAt (isOpen_interior.mem_nhds hx)).differentiableAt (by simp)
  have h := hg.divergence_density hx b (hY x hx)
  rw [trace_smul_deriv hd (hY x hx)] at h
  rw [eq_inv_mul_iff_mul_eq₀ (h₀ x (interior_subset hx)),mul_comm,e₁,e₂,e₃,e₄,e₅]
  exact h

end Cap

section Weak

open Sobolev

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {g : Domain d → Form (Domain d)} {O : Opens (Domain d)} {x : Domain d}

/-- The Hessian of a vector valued C² function. -/
def hessian (g : Domain d → Form (Domain d)) (f : Domain d → F) (x : Domain d) :
    Domain d →L[ℝ] Domain d →L[ℝ] F := covariant g (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f)) x

/-- Real components commute with the Hessian. -/
theorem hessian_component {f : Domain d → F} (hf : ContDiffOn ℝ 2 f O) (hx : x ∈ O)
    (L : F →L[ℝ] ℝ) (v w : Domain d) :
    L (hessian g f x v w) = scalarHessian g (fun y => L (f y)) x v w := by
  have h₁ := hf.fderiv_of_isOpen O.isOpen (m := 1) (by norm_num)
  have hd := ((h₁.contDiffAt (O.isOpen.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have he : fderiv ℝ (fun y => L (f y)) =ᶠ[𝓝 x] fun y => L.comp (fderiv ℝ f y) := by
    filter_upwards [O.isOpen.mem_nhds hx] with y hy
    exact (L.hasFDerivAt.comp y (((hf.contDiffAt (O.isOpen.mem_nhds hy)).differentiableAt
      two_ne_zero).hasFDerivAt)).fderiv
  have h₂ := (((ContinuousLinearMap.compL ℝ (Domain d) F ℝ L).hasFDerivAt.comp x
    hd).congr_of_eventuallyEq he).fderiv
  rw [hessian,covariant_entry,map_sub,scalarHessian,oneFormD_apply,h₂,he.eq_of_nhds]
  rfl

/-- For complex values the trace identity holds in each real component. -/
theorem complex_trace {f : Domain d → ℂ} (hg : IsMetricOn g O) (hf : ContDiffOn ℝ 2 f O)
    (hx : x ∈ O) : ∑ i, ∑ j, (inv (g x) i j : ℂ) * hessian g f x (axis i) (axis j) =
      ⟨divergence g (scalarGradient g fun y => (f y).re) x,
        divergence g (scalarGradient g fun y => (f y).im) x⟩ := by
  have h (L : ℂ →L[ℝ] ℝ) : L (∑ i, ∑ j, (inv (g x) i j : ℂ) * hessian g f x (axis i) (axis j)) =
      divergence g (scalarGradient g fun y => L (f y)) x := by
    rw [divergence_gradient (f := fun y => L (f y)) hg (L.contDiff.comp_contDiffOn hf) hx (axes d)]
    simp only [map_sum,← Complex.real_smul,map_smul,smul_eq_mul,hessian_component hf hx,axes_apply]
    rfl
  exact Complex.ext (h Complex.reCLM) (h Complex.imCLM)

/-- The distributional Hessian entry of a scalar with weak covector `p`. -/
def weakHessian (g : Domain d → Form (Domain d)) (p : Domain d → Domain d →L[ℝ] F) (i j : Fin d)
    (φ : 𝓓(O,ℝ)) : F :=
  -(∫ x, fderiv ℝ φ x (axis i) • p x (axis j)) - ∫ x, φ x • p x (christoffel g x (axis i) (axis j))

variable {p : Domain d → Domain d →L[ℝ] F}

/-- The coordinate form of the connection term. -/
theorem connection_sum (i j : Fin d) : p x (christoffel g x (axis i) (axis j)) =
    ∑ k, christoffel g x (axis i) (axis j) k • p x (axis k) := apply_eq_sum _ _

theorem entry_local (hp : LocallyIntegrableOn p O) (j : Fin d) :
    LocallyIntegrableOn (fun x => p x (axis j)) O := by
  refine (locallyIntegrableOn_iff O.isOpen.isLocallyClosed).mpr fun K hK hk => ?_
  exact (ContinuousLinearMap.apply ℝ F (axis j)).integrable_comp
    (hp.integrableOn_compact_subset hK hk)

theorem connection_local (hg : IsMetricOn g O) (hp : LocallyIntegrableOn p O) (i j : Fin d) :
    LocallyIntegrableOn (fun x => p x (christoffel g x (axis i) (axis j))) O := by
  simp_rw [connection_sum]
  refine (locallyIntegrableOn_iff O.isOpen.isLocallyClosed).mpr fun K hK hk => ?_
  refine integrable_finsetSum _ fun k _ => ?_
  have hc : ContinuousOn (fun x => christoffel g x (axis i) (axis j) k) O :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn
      ((hg.smooth_christoffel.continuousOn.clm_apply continuousOn_const).clm_apply
        continuousOn_const)
  exact (locallyIntegrableOn_smul (entry_local hp k) hc).integrableOn_compact_subset hK hk

/-- Both pairings of the weak Hessian converge absolutely. -/
theorem weakHessian_integrable (hg : IsMetricOn g O) (hp : LocallyIntegrableOn p O) (i j : Fin d)
    (φ : 𝓓(O,ℝ)) : Integrable (fun x => fderiv ℝ φ x (axis i) • p x (axis j)) ∧
      Integrable fun x => φ x • p x (christoffel g x (axis i) (axis j)) := by
  refine ⟨?_,integrable_test_smul (connection_local hg hp i j) φ⟩
  simpa only [testD_cons,testD_nil] using
    integrable_test_smul (entry_local hp j) (testD [axis i] φ)

/-- When `p` itself has weak derivatives the pairing is integration against `∇p`. -/
theorem weakHessian_eq (hg : IsMetricOn g O) (hp : LocallyIntegrableOn p O)
    {P : Domain d → Domain d →L[ℝ] Domain d →L[ℝ] F} {i j : Fin d}
    (h : HasWeakDeriv volume O [axis i] (fun x => p x (axis j)) fun x => P x (axis i) (axis j))
    (φ : 𝓓(O,ℝ)) :
    weakHessian g p i j φ = ∫ x, φ x • covariant g p P x (axis i) (axis j) := by
  have he := h.equation φ
  simp only [List.length_singleton,pow_one,neg_smul,one_smul,testD_cons,testD_nil] at he
  rw [weakHessian,← he,← integral_sub (integrable_test_smul h.target φ)
    (weakHessian_integrable hg hp i j φ).2]
  simp only [covariant_entry,smul_sub]

/-- For a classical C² function this is the classical Hessian. -/
theorem weakHessian_classical (hg : IsMetricOn g O) {f : Domain d → F} (hf : ContDiffOn ℝ 2 f O)
    (i j : Fin d) (φ : 𝓓(O,ℝ)) :
    weakHessian g (fderiv ℝ f) i j φ = ∫ x, φ x • hessian g f x (axis i) (axis j) := by
  have h₁ := hf.fderiv_of_isOpen O.isOpen (m := 1) (by norm_num)
  refine weakHessian_eq hg (h₁.continuousOn.locallyIntegrableOn O.isOpen.measurableSet) ?_ φ
  refine (hasWeakDeriv_of_contDiffOn (h₁.clm_apply contDiffOn_const) (axis i)).congr .rfl ?_
  filter_upwards [ae_restrict_mem O.isOpen.measurableSet] with x hx
  have hd := (h₁.contDiffAt (O.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
  exact DFunLike.congr_fun (hasFDerivAt_eval hd.hasFDerivAt (axis j)).fderiv (axis i)

end Weak

end Curvature.Restart.Completed.Background
