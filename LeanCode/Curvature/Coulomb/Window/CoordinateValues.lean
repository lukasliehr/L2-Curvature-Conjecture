import Curvature.Coulomb.Window.LeafFlux

/-!
# Linear maps on the values of coordinate classes

For Proposition `st:coulomb-restart:inverse-prop`. A linear map between finite dimensional
Euclidean spaces acts on the values of the classes `L²`, `H¹` and `X`. The action commutes with
weak derivatives, with the flux operator of a leaf and with the orthogonal complement of the
gradients.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
open scoped Matrix Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Elliptic (H1 Form L2Field WeakGradient)
open Sobolev (axis classicalGradient)
open Sobolev.Homogeneous (gradientClosure testGradient testGradient_ae)

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- A linear map applied to the components of a one-form. -/
def formMap (T : V →L[ℝ] W) : Form V →L[ℝ] Form W :=
  LinearMap.toContinuousLinearMap
    { toFun := fun F => WithLp.toLp 2 fun i => T (F i)
      map_add' := fun F G => PiLp.ext fun i => map_add T (F i) (G i)
      map_smul' := fun c F => PiLp.ext fun i => map_smul T c (F i) }

omit [FiniteDimensional ℝ W] in
theorem formMap_apply (T : V →L[ℝ] W) (F : Form V) (i : Fin 3) : formMap T F i = T (F i) := rfl

theorem fluxAct_formMap (T : V →L[ℝ] W) (A : Mat₃) (F : Form V) :
    fluxAct W A (formMap T F) = formMap T (fluxAct V A F) := by
  refine PiLp.ext fun i => ?_
  rw [formMap_apply, fluxAct_apply, fluxAct_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => (map_smul T _ _).symm

/-- The action on square integrable one-forms. -/
def mapL (T : V →L[ℝ] W) : L2Field (Form V) →L[ℝ] L2Field (Form W) := (formMap T).compLpL 2 volume

omit [FiniteDimensional ℝ W] in
theorem mapL_ae (T : V →L[ℝ] W) (G : L2Field (Form V)) :
    ⇑(mapL T G) =ᵐ[volume] fun x => formMap T (G x) := (formMap T).coeFn_compLpL G

omit [FiniteDimensional ℝ W] in
/-- The action on the gradient of a test function. -/
theorem mapL_test (T : V →L[ℝ] W) (φ : Sobolev.Homogeneous.Test V) :
    ∃ ψ : Sobolev.Homogeneous.Test W, mapL T (testGradient ℝ φ) = testGradient ℝ ψ := by
  refine ⟨⟨T ∘ φ, T.contDiff.comp φ.contDiff, φ.hasCompactSupport.comp_left (map_zero T),
    subset_univ _⟩, Lp.ext ?_⟩
  refine (mapL_ae T _).trans (EventuallyEq.trans ?_ (testGradient_ae ℝ _).symm)
  filter_upwards [testGradient_ae ℝ φ] with x hx
  rw [hx]
  refine PiLp.ext fun i => ?_
  change T (fderiv ℝ φ x (axis i)) = fderiv ℝ (T ∘ φ) x (axis i)
  rw [(T.hasFDerivAt.comp x (φ.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv]
  rfl

omit [FiniteDimensional ℝ W] in
theorem mapL_closure (T : V →L[ℝ] W) {G : L2Field (Form V)} (h : G ∈ gradientClosure ℝ V) :
    mapL T G ∈ gradientClosure ℝ W := by
  have hm : MapsTo (mapL T) (LinearMap.range (testGradient ℝ (E := V)) : Set (L2Field (Form V)))
      (LinearMap.range (testGradient ℝ (E := W)) : Set (L2Field (Form W))) := by
    rintro _ ⟨φ, rfl⟩
    obtain ⟨ψ, hψ⟩ := mapL_test T φ
    exact ⟨ψ, hψ.symm⟩
  exact map_mem_closure (mapL T).continuous h hm

theorem mapL_adjoint (T : V →L[ℝ] W) (G : L2Field (Form V)) (H : L2Field (Form W)) :
    ⟪mapL T G, H⟫ = ⟪G, mapL (ContinuousLinearMap.adjoint T) H⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mapL_ae T G, mapL_ae (ContinuousLinearMap.adjoint T) H] with x h₁ h₂
  rw [h₁, h₂, PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => (ContinuousLinearMap.adjoint_inner_right T _ _).symm

theorem mapL_orthogonal (T : V →L[ℝ] W) {G : L2Field (Form V)}
    (h : G ∈ (gradientClosure ℝ V)ᗮ) : mapL T G ∈ (gradientClosure ℝ W)ᗮ := by
  rw [mem_orthogonal_iff] at h ⊢
  intro φ
  obtain ⟨ψ, hψ⟩ := mapL_test (ContinuousLinearMap.adjoint T) φ
  rw [mapL_adjoint, hψ]
  exact h ψ

theorem RegularLeaf.fluxL_map {C_S K : ℝ} (S : RegularLeaf C_S K) (T : V →L[ℝ] W)
    (G : L2Field (Form V)) : S.fluxL W (mapL T G) = mapL T (S.fluxL V G) := by
  refine Lp.ext ((S.fluxL_ae _).trans (EventuallyEq.trans ?_ (mapL_ae T _).symm))
  filter_upwards [mapL_ae T G, S.fluxL_ae G] with x h₁ h₂
  rw [h₁, h₂]
  exact fluxAct_formMap T _ _

/-- Weak gradients are mapped to weak gradients. -/
theorem weakGradient_map {T : V →L[ℝ] W} {f : X → V} {G : X → Form V} (h : WeakGradient ⊤ f G) :
    WeakGradient ⊤ (T ∘ f) fun x => formMap T (G x) := by
  letI := FiniteDimensional.complete ℝ V
  letI := FiniteDimensional.complete ℝ W
  have hi (i : Fin 3) := Sobolev.HasWeakDeriv.postcomp (h.2 i) T
  exact ⟨(hi 0).source, hi⟩

/-- The action on one-forms of class `H¹`. -/
def mapH (T : V →L[ℝ] W) (F : H1 ℝ (Form V)) : H1 ℝ (Form W) :=
  H1.ofWeak ℝ ((formMap T).comp_memLp F.value) ((formMap (formMap T)).comp_memLp F.gradient)
    (weakGradient_map F.weak)

theorem mapH_value (T : V →L[ℝ] W) (F : H1 ℝ (Form V)) : (mapH T F).value = mapL T F.value :=
  Lp.ext ((H1.ofWeak_ae ℝ _ _ _).1.trans (mapL_ae T _).symm)

/-- The action on functions of class `X`. -/
theorem mapX_exists (T : V →L[ℝ] W) (v : Elliptic.X ℝ V) : ∃ u : Elliptic.X ℝ W,
    ⇑u.value =ᵐ[volume] T ∘ v.value ∧ u.gradient = mapL T v.gradient := by
  have hw := weakGradient_map (T := T) v.weak
  have hw' := weakGradient_map (T := formMap T) v.weak_second
  have h₁ := (formMap T).comp_memLp v.gradient
  have h₂ := (formMap (formMap T)).comp_memLp v.hessian
  obtain ⟨u, hu, hu', -⟩ := Elliptic.X.exists_of_weak ℝ (T.comp_memLp v.value) h₁ h₂ hw
    ((Elliptic.weak_hessian_eq hw ((h₁.locallyIntegrable (by norm_num)).locallyIntegrableOn _)
      ((h₂.locallyIntegrable (by norm_num)).locallyIntegrableOn _)).mpr hw')
  exact ⟨u, hu, Lp.ext (hu'.trans (mapL_ae T _).symm)⟩

/-- The components in an orthonormal basis determine a one-form. -/
theorem sum_components {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (G : L2Field (Form V)) :
    ∑ k, mapL (ContinuousLinearMap.toSpanSingleton ℝ (b k)) (mapL (innerSL ℝ (b k)) G) = G := by
  refine Lp.ext ?_
  have h₁ : ∀ᵐ x, ∀ k, mapL (ContinuousLinearMap.toSpanSingleton ℝ (b k))
      (mapL (innerSL ℝ (b k)) G) x = formMap (ContinuousLinearMap.toSpanSingleton ℝ (b k))
        (formMap (innerSL ℝ (b k)) (G x)) := by
    refine ae_all_iff.mpr fun k => ?_
    filter_upwards [mapL_ae (ContinuousLinearMap.toSpanSingleton ℝ (b k))
      (mapL (innerSL ℝ (b k)) G), mapL_ae (innerSL ℝ (b k)) G] with x hx hx'
    rw [hx, hx']
  filter_upwards [h₁, Lp.coeFn_finsetSum Finset.univ fun k => mapL
    (ContinuousLinearMap.toSpanSingleton ℝ (b k)) (mapL (innerSL ℝ (b k)) G)] with x hx hx'
  rw [hx', Finset.sum_apply]
  simp only [hx]
  refine PiLp.ext fun i => ?_
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  exact b.sum_repr' (G x i)

end Curvature.Coulomb
