import Curvature.Tensor.Derivative.Rules
import Curvature.Tensor.OneForm

/-!
# Scalar fields and one-forms

Scalar functions act by ordinary multiplication. In rank one the derivative
is characterized by testing against all smooth local vector fields. These
identifications use the same insertion at slot zero as the Hessian.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Tensor

open Atlas Chart

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {χ : OpenPartialHomeomorph M E} {p : M}
    {g : BilinearField 𝓘(ℝ, E) M} [Fintype ι] [DecidableEq ι] {r s : ℕ}
    {U : Set M} {F G : Field E M r s} {X Y : TangentField E M} {b : Basis ι ℝ E}

local notation "I₀" => 𝓘(ℝ, E)

/-- Scalar functions as tensor fields of type (0,0). -/
def scalar (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (f : M → ℝ) : Field E M 0 0 :=
  fun p => (scalarEquiv _).symm (f p)

omit [FiniteDimensional ℝ E] [IsManifold I₀ ∞ M] in
theorem inChart_scalar (b : Basis ι ℝ E) (hχ : χ ∈ maximalAtlas I₀ ∞ M) (f : M → ℝ)
    (I J : Fin 0 → ι) {x : E} (hx : x ∈ χ.target) :
    inChart b χ (scalar E f) I J x = f (χ.symm x) := by
  obtain ⟨p, hp, rfl⟩ := χ.surjOn hx
  rw [χ.left_inv hp, inChart_apply b hχ hp, scalar_component, scalar,
    LinearEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ E] [IsManifold I₀ ∞ M] in
theorem smooth_scalar (b : Basis ι ℝ E) {f : M → ℝ} (hU : IsOpen U)
    (hf : ContMDiffOn I₀ 𝓘(ℝ, ℝ) ∞ f U) : RegularOn b ∞ (scalar E f) U := by
  intro χ hχ I J
  have hc : ContDiffOn ℝ ∞ (f ∘ χ.symm) (χ.target ∩ χ.symm ⁻¹' U) := by
    apply (χ.isOpen_inter_preimage_symm hU).contDiffOn_iff.mpr
    intro x hx
    exact contMDiffAt_iff_contDiffAt.mp
      ((hf.contMDiffAt (hU.mem_nhds hx.2)).comp x (contMDiffAt_symm_of_mem_maximalAtlas hχ hx.1))
  exact hc.congr fun x hx => inChart_scalar b hχ f I J hx.1

theorem covAlong_scalar_value (hg : SmoothMetric I₀ g) (X : TangentField E M)
    {f : Field E M 0 0} (hU : IsOpen U) (hu : p ∈ U) (hf : RegularOn b ∞ f U) :
    scalarEquiv _ (covAlong b hg X f p) =
      Curvature.act X (fun q => scalarEquiv _ (f q)) p := by
  let χ := chartAt E p
  have hχ := chart_mem_maximalAtlas (I := I₀) (n := ∞) p
  have hp := mem_chart_source E p
  let i : Fin 0 → ι := Fin.elim0
  let a := inChart b χ f i i
  have hx : χ p ∈ χ.target ∩ χ.symm ⁻¹' U :=
    ⟨χ.map_source hp, show χ.symm (χ p) ∈ U by rwa [χ.left_inv hp]⟩
  have ha : DifferentiableAt ℝ a (χ p) :=
    ((hf χ hχ i i).contDiffAt ((χ.isOpen_inter_preimage_symm hU).mem_nhds hx)).differentiableAt
      (by simp)
  have he : (fun q => scalarEquiv _ (f q)) =ᶠ[𝓝 p] a ∘ χ := by
    filter_upwards [χ.open_source.mem_nhds hp] with q hq
    exact ((inChart_apply b hχ hq _ _ _).trans (scalar_component _ _ _ _)).symm
  rw [act_coord hχ hp he ha, ← scalar_component (coordinateBasis hχ hp b) _ i i,
    ← inChart_apply b hχ hp, covAlong_inChart hg hχ hp hU hu hf, covarAt_apply,
    vectorCoords_apply hχ hp]
  simp [a, χ]

theorem covAlong_scalar (hg : SmoothMetric I₀ g) (b : Basis ι ℝ E) (X : TangentField E M)
    {f : M → ℝ} (hU : IsOpen U) (hu : p ∈ U) (hf : ContMDiffOn I₀ 𝓘(ℝ, ℝ) ∞ f U) :
    covAlong b hg X (scalar E f) p = scalar E (Curvature.act X f) p := by
  apply (scalarEquiv _).injective
  rw [covAlong_scalar_value hg X hU hu (smooth_scalar b hU hf)]
  simp [scalar]

/-- Covariant derivative of a one-form evaluated on a smooth vector field. -/
theorem covAlong_oneForm (hg : SmoothMetric I₀ g) (X : TangentField E M)
    {α : Field E M 0 1} (hU : IsOpen U) (hu : p ∈ U) (hα : RegularOn b ∞ α U)
    (hY : SmoothOn Y U) :
    oneFormEquiv _ (covAlong b hg X α p) (Y p) =
      Curvature.act X (fun q => oneFormEquiv _ (α q) (Y q)) p -
      oneFormEquiv _ (α p) (hg.cov X Y p) := by
  have he (q : M) (v : TangentSpace I₀ q) :
      scalarEquiv _ (insert 0 v (α q)) = oneFormEquiv _ (α q) v :=
    letI := tangent_finite I₀ q
    insert_oneForm v (α q)
  have h := covAlong_scalar_value hg X hU hu (smooth_insert hU hY hα)
  letI := tangent_finite I₀ p
  simp only [covAlong_insert hg hU hu hα X hY, map_add, he, insert_oneForm] at h
  exact eq_sub_of_add_eq' h

omit [FiniteDimensional ℝ E] [IsManifold I₀ ∞ M] in
theorem RegularOn.add (hF : RegularOn b ∞ F U) (hG : RegularOn b ∞ G U) :
    RegularOn b ∞ (F + G) U := by
  intro χ hχ I J
  exact ((hF χ hχ I J).add (hG χ hχ I J)).congr (by
    intro x _
    simp [inChart])

theorem covAlong_add (hg : SmoothMetric I₀ g) (X : TangentField E M)
    (hU : IsOpen U) (hu : p ∈ U) (hF : RegularOn b ∞ F U) (hG : RegularOn b ∞ G U) :
    covAlong b hg X (F + G) p = covAlong b hg X F p + covAlong b hg X G p := by
  apply (components (preferred b p) r s).injective
  funext ij
  obtain ⟨I, J⟩ := ij
  rw [map_add, Pi.add_apply]
  have h := (moving_derivative hg X hU hu hF I J).add (moving_derivative hg X hU hu hG I J)
  refine (moving_derivative hg X hU hu (hF.add hG) I J).unique (h.congr_of_eventuallyEq ?_)
  filter_upwards [moving_basis b g X hU hu] with t ht
  obtain ⟨q, _, B, _, he⟩ := ht
  simp only [he, Pi.add_apply, map_add]

theorem covAlong_leibniz (hg : SmoothMetric I₀ g) (X : TangentField E M)
    {f : M → ℝ} (hU : IsOpen U) (hu : p ∈ U) (hF : RegularOn b ∞ F U)
    (hf : ContMDiffOn I₀ 𝓘(ℝ, ℝ) ∞ f U) :
    covAlong b hg X (f • F) p = Curvature.act X f p • F p + f p • covAlong b hg X F p := by
  let e : Fin 0 → ι := Fin.elim0
  have hs := smooth_scalar b hU hf
  have h : RegularOn b ∞ (f • F) U := by
    intro χ hχ I J
    refine ((hs χ hχ e e).mul (hF χ hχ I J)).congr ?_
    intro z hz
    rw [inChart_scalar b hχ _ _ _ hz.1]
    simp only [inChart, Pi.smul_apply', map_smul, smul_eq_mul]
  apply (components (preferred b p) r s).injective
  funext ij
  obtain ⟨I, J⟩ := ij
  have d := (moving_derivative hg X hU hu hs e e).mul (moving_derivative hg X hU hu hF I J)
  rw [moving_zero, moving_zero, covAlong_scalar hg b X hU hu hf, scalar_component, scalar_component,
    scalar, scalar, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at d
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine (moving_derivative hg X hU hu h I J).unique (d.congr_of_eventuallyEq ?_)
  filter_upwards [moving_basis b g X hU hu] with t ht
  obtain ⟨q, _, B, _, he⟩ := ht
  simp only [Pi.mul_apply, he, scalar_component, scalar, LinearEquiv.apply_symm_apply,
    Pi.smul_apply', Pi.smul_apply, map_smul, smul_eq_mul]

end Curvature.Tensor
