import Curvature.Optical.Negative.Torsion.Products

/-!
# Differentiating screen forms in an ambient chart

The representatives are those of the full extension by projection.
The test fields have constant components in the chosen coordinates.
Only their values at the point have to be tangent to the screen.
-/

open Filter Module Set IsManifold Bundle
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Acceleration

open Atlas Tensor
open Chart (Form Lin)

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ E}
    {U : Set M} {g : BilinearField 𝓘(ℝ,E) M} {hg : SmoothMetric 𝓘(ℝ,E) g}
    {χ : OpenPartialHomeomorph M E} {s : ScreenField hg U} {p : M}

local notation "I" => 𝓘(ℝ,E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem test (hχ : χ ∈ maximalAtlas I ∞ M) (hx : p ∈ χ.source) (u : E) :
    differential hχ hx (constantField χ u p) = u := by
  rw [← vectorCoords_apply hχ hx]
  exact constantField_coords hχ u (χ.map_source hx)

theorem test_cov (hg : SmoothMetric I g) (hχ : χ ∈ maximalAtlas I ∞ M) (hx : p ∈ χ.source)
    (X : TangentField E M) (u : E) :
    differential hχ hx (hg.cov X (constantField χ u) p) =
      Chart.christoffel (coefficients χ g) (χ p) (differential hχ hx (X p)) u := by
  have he : vectorCoords χ (constantField χ u) =ᶠ[𝓝 (χ p)] (fun _ => u) :=
    eventuallyEq_of_mem (χ.open_target.mem_nhds (χ.map_source hx)) (constantField_coords hχ u)
  have hc := ((constantField_smooth hχ u).contMDiffAt
    (χ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  rw [SmoothMetric.cov,hg.vectorDerivative_inChart hχ hx hc,he.fderiv_eq,fderiv_const_apply,
    zero_apply,zero_add,test hχ hx]

theorem two_rule {F : Field E M 0 2} (ho : IsOpen U) (hp : p ∈ U) (hF : RegularOn b ∞ F U)
    (X : TangentField E M) {Y Z : TangentField E M} (hY : SmoothOn Y U) (hZ : SmoothOn Z U) :
    letI := tangent_finite I p
    bilinear (covAlong b hg X F p) (Y p) (Z p) =
      act X (fun q => value (F q) ![Y q,Z q]) p -
        (bilinear (F p) (hg.cov X Y p) (Z p) + bilinear (F p) (Y p) (hg.cov X Z p)) := by
  letI := tangent_finite I p
  let V : Fin 2 → TangentField E M := ![Y,Z]
  have hV (i) : SmoothOn (V i) U := by
    fin_cases i
    · exact hY
    · exact hZ
  have h := covAlong_value hg ho hp hF X hV
  have he : (fun q => value (F q) (fun i => V i q)) = fun q => value (F q) ![Y q,Z q] := by
    funext q
    exact congrArg (value (F q)) (by funext i; fin_cases i <;> rfl)
  rw [he,Fin.sum_univ_two] at h
  simp only [value_two, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),V,Matrix.cons_val_zero,Matrix.cons_val_one] at h
  exact h

theorem one_chart (hχ : χ ∈ maximalAtlas I ∞ M) (hx : p ∈ χ.source) (hp : p ∈ U)
    {F : Field E M 0 1} (hF : s.IsForm b F) {A : E → Lin E ℝ}
    (hA : DifferentiableAt ℝ A (χ p))
    (he : ∀ q ∈ U, ∀ hq : q ∈ χ.source, ∀ v, oneFormEquiv _ (F q) v = A (χ q) (differential hχ hq v))
    (X : TangentField E M) (y : (s.fibre p).plane) :
    oneFormEquiv _ (s.derivative b X F p) y.val =
      fderiv ℝ A (χ p) (differential hχ hx (X p)) (differential hχ hx y.val) -
      A (χ p) (Chart.christoffel (coefficients χ g) (χ p)
        (differential hχ hx (X p)) (differential hχ hx y.val)) := by
  let u := differential hχ hx y.val
  let Y := constantField χ u
  have hy : constantField χ u p = y.val := (differential hχ hx).injective (test hχ hx u)
  have hz : (fun q => oneFormEquiv _ (F q) (Y q)) =ᶠ[𝓝 p] (fun z => A z u) ∘ χ := by
    filter_upwards [s.isOpen.eventually_mem hp,χ.open_source.eventually_mem hx] with q hq hq'
    rw [he q hq hq',test hχ hq']
    rfl
  have hd := hA.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (c := u) (χ p))
  have hr := covAlong_oneForm hg X (s.isOpen.inter χ.open_source) ⟨hp,hx⟩
    (regular_mono hF.1 inter_subset_left) ((constantField_smooth hχ u).mono inter_subset_right)
  rw [act_coord hχ hx hz hd.differentiableAt,hd.fderiv,he p hp hx,test_cov hg hχ hx,hy] at hr
  rw [ScreenField.derivative,s.projectForm_one,LinearMap.comp_apply,Screen.proj_eq _ y.property]
  simpa [u] using hr

theorem two_chart (hχ : χ ∈ maximalAtlas I ∞ M) (hx : p ∈ χ.source) (hp : p ∈ U)
    {F : Field E M 0 2} (hF : s.IsForm b F) {A : E → Form E}
    (hA : DifferentiableAt ℝ A (χ p))
    (he : ∀ q ∈ U, ∀ hq : q ∈ χ.source, ∀ u v,
      value (F q) ![u,v] = A (χ q) (differential hχ hq u) (differential hχ hq v))
    (X : TangentField E M) (y z : (s.fibre p).plane) :
    letI := tangent_finite I p
    let L := differential hχ hx
    let Γ := Chart.christoffel (coefficients χ g) (χ p)
    bilinear (s.derivative b X F p) y.val z.val =
      fderiv ℝ A (χ p) (L (X p)) (L y.val) (L z.val) -
        (A (χ p) (Γ (L (X p)) (L y.val)) (L z.val) +
         A (χ p) (L y.val) (Γ (L (X p)) (L z.val))) := by
  letI := tangent_finite I p
  let u := differential hχ hx y.val
  let v := differential hχ hx z.val
  let Y := constantField χ u
  let Z := constantField χ v
  have hy : constantField χ u p = y.val := (differential hχ hx).injective (test hχ hx u)
  have hz : constantField χ v p = z.val := (differential hχ hx).injective (test hχ hx v)
  have hv : (fun q => value (F q) ![Y q,Z q]) =ᶠ[𝓝 p] (fun w => A w u v) ∘ χ := by
    filter_upwards [s.isOpen.eventually_mem hp,χ.open_source.eventually_mem hx] with q hq hq'
    rw [he q hq hq',test hχ hq',test hχ hq']
    rfl
  have hd := (hA.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (c := u) (χ p))).clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) (c := v) (χ p))
  have hr := two_rule (hg := hg) (s.isOpen.inter χ.open_source) ⟨hp,hx⟩
    (regular_mono hF.1 inter_subset_left) X ((constantField_smooth hχ u).mono inter_subset_right)
    ((constantField_smooth hχ v).mono inter_subset_right)
  have hv' (i j) : bilinear (F p) i j =
      A (χ p) (differential hχ hx i) (differential hχ hx j) := by
    rw [bilinear_apply,he p hp hx]
  rw [act_coord hχ hx hv hd.differentiableAt,hd.fderiv,hv',hv',test_cov hg hχ hx,
    test_cov hg hχ hx,hy,hz] at hr
  have ht (i : Fin 2) : (![y.val,z.val] : Fin 2 → TangentSpace I p) i ∈ (s.fibre p).plane := by
    fin_cases i
    · exact y.property
    · exact z.property
  dsimp only
  rw [bilinear_apply,s.derivative_on b X F ht,← bilinear_apply]
  simpa [u,v] using hr

end Curvature.Optical.Acceleration
