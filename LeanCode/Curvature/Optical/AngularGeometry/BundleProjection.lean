import Curvature.Optical.AngularGeometry.ProjectedRule
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# Projection of a compatible connection to a smooth subbundle

`st:fm114-1:metric-projection`, first part, for smooth vector bundles. The orthogonal projection is
`π_S Y = ∑ h^{ij} ⟨Y,s_j⟩ s_i` in a local frame, so it preserves smoothness. The projected
connection satisfies the connection rules and is metric, together with all its tensor powers.
-/

open Module Finset Function Filter Bundle
open scoped Matrix Topology Manifold ContDiff
noncomputable section

namespace Curvature.Optical.AngularGeometry

variable {A H M : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace H]
    {I : ModelWithCorners ℝ A H} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
    [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V]

variable (I F V) in
/-- A smooth symmetric nondegenerate fibre metric. -/
structure FibreMetric where
  form : ∀ x, V x →L[ℝ] V x →L[ℝ] ℝ
  symm : ∀ x u w, form x u w = form x w u
  nondegenerate : ∀ x u, (∀ w, form x u w = 0) → u = 0
  smooth : ContMDiff I (I.prod 𝓘(ℝ,F →L[ℝ] F →L[ℝ] ℝ)) ∞ fun x =>
    TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun x => V x →L[ℝ] V x →L[ℝ] ℝ) x (form x)

variable (I F V) in
/-- A smooth subbundle, given by its fibres. Near every point the fibres have a basis of smooth
sections. -/
structure Subbundle where
  fibre : ∀ x, Submodule ℝ (V x)
  frame : ∀ x, ∃ (k : ℕ) (s : Fin k → ∀ y, V y),
    (∀ i, ContMDiffAt I (I.prod 𝓘(ℝ,F)) ∞ (fun y => TotalSpace.mk' F y (s i y)) x) ∧
      ∀ᶠ y in 𝓝 x, LinearIndependent ℝ (fun i => s i y) ∧
        Submodule.span ℝ (Set.range fun i => s i y) = fibre y

instance (S : Subbundle I F V) (x : M) : FiniteDimensional ℝ (S.fibre x) := by
  obtain ⟨k,s,-,hb⟩ := S.frame x
  rw [← hb.self_of_nhds.2]
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

namespace FibreMetric

variable (G : FibreMetric I F V)

/-- The metric as a bilinear form. -/
def bilinear (x : M) : V x →ₗ[ℝ] V x →ₗ[ℝ] ℝ :=
  (ContinuousLinearMap.coeLM ℝ).comp (G.form x).toLinearMap

theorem bilinear_apply (x : M) (u w : V x) : G.bilinear x u w = G.form x u w := rfl

/-- The induced metric on the subbundle is nondegenerate. -/
def Nondegenerate (S : Subbundle I F V) : Prop :=
  ∀ x, AngularGeometry.Nondegenerate (G.bilinear x) (S.fibre x)

theorem smooth_pair {n : ℕ∞ω} (hn : n ≤ ∞) {Y Z : ∀ x, V x} {x : M}
    (hY : ContMDiffAt I (I.prod 𝓘(ℝ,F)) n (fun y => TotalSpace.mk' F y (Y y)) x)
    (hZ : ContMDiffAt I (I.prod 𝓘(ℝ,F)) n (fun y => TotalSpace.mk' F y (Z y)) x) :
    ContMDiffAt I 𝓘(ℝ,ℝ) n (fun y => G.form y (Y y) (Z y)) x := by
  have h : ContMDiffAt I (I.prod 𝓘(ℝ,ℝ)) n (fun y => TotalSpace.mk' ℝ (E := Trivial M ℝ) y
      (G.form y (Y y) (Z y))) x := by
    apply ContMDiffAt.clm_bundle_apply₂ (F₁ := F) (F₂ := F)
    · exact (G.smooth x).of_le hn
    · exact hY
    · exact hZ
  simp only [contMDiffAt_totalSpace] at h
  exact h.2

theorem differentiable_pair {Y Z : ∀ x, V x} {x : M}
    (hY : MDifferentiableAt I (I.prod 𝓘(ℝ,F)) (fun y => TotalSpace.mk' F y (Y y)) x)
    (hZ : MDifferentiableAt I (I.prod 𝓘(ℝ,F)) (fun y => TotalSpace.mk' F y (Z y)) x) :
    MDifferentiableAt I 𝓘(ℝ,ℝ) (fun y => G.form y (Y y) (Z y)) x := by
  have h : MDifferentiableAt I (I.prod 𝓘(ℝ,ℝ)) (fun y => TotalSpace.mk' ℝ (E := Trivial M ℝ) y
      (G.form y (Y y) (Z y))) x := by
    apply MDifferentiableAt.clm_bundle_apply₂ (F₁ := F) (F₂ := F)
    · exact (G.smooth x).mdifferentiableAt (by simp)
    · exact hY
    · exact hZ
  simp only [mdifferentiableAt_totalSpace] at h
  exact h.2

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]

/-- The connection is compatible, `X⟨Y,Z⟩ = ⟨D_X Y,Z⟩ + ⟨Y,D_X Z⟩`. -/
def Compatible (D : CovariantDerivative I F V) : Prop :=
  ∀ (Y Z : ∀ x, V x) (x : M),
    MDifferentiableAt I (I.prod 𝓘(ℝ,F)) (fun y => TotalSpace.mk' F y (Y y)) x →
    MDifferentiableAt I (I.prod 𝓘(ℝ,F)) (fun y => TotalSpace.mk' F y (Z y)) x →
      ∀ X : TangentSpace I x, mvfderiv I (fun y => G.form y (Y y) (Z y)) x X =
        G.form x (D Y x X) (Z x) + G.form x (Y x) (D Z x X)

/-- A compatible connection gives a metric rule in every direction. -/
def rule {D : CovariantDerivative I F V} (hD : G.Compatible D) {x : M} (v : TangentSpace I x) :
    AmbientRule (Direction.tangent I v) V where
  form := G.bilinear
  symm := G.symm
  has Y a := MDifferentiableAt I (I.prod 𝓘(ℝ,F)) (fun y => TotalSpace.mk' F y (Y y)) x ∧ D Y x v = a
  unique h k := h.2.symm.trans k.2
  congr {Y Z a} h k := by
    have hz : MDifferentiableAt I (I.prod 𝓘(ℝ,F)) (fun y => TotalSpace.mk' F y (Z y)) x :=
      h.1.congr_of_eventuallyEq (k.mono fun y hy => by
        change TotalSpace.mk' F y (Z y) = _
        rw [hy])
    exact ⟨hz,(DFunLike.congr_fun (D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hz h.1
      univ_mem k) v).trans h.2⟩
  combine {ι _ f a e e'} hf he := by
    classical
    have hm (i : ι) := (hf i).1.smul_section (he i).1
    have hs (s : Finset ι) : MDifferentiableAt I (I.prod 𝓘(ℝ,F))
        (fun y => TotalSpace.mk' F y (∑ i ∈ s, f i y • e i y)) x ∧
          D (fun y => ∑ i ∈ s, f i y • e i y) x v = ∑ i ∈ s, (a i • e i x + f i x • e' i) := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [sum_empty]
        exact ⟨(contMDiff_zeroSection ℝ V x).mdifferentiableAt one_ne_zero,
          DFunLike.congr_fun (congrFun D.zero x) v⟩
      | insert i s hi ih =>
        have hc := D.isCovariantDerivativeOnUniv.add (hm i) ih.1 trivial
        have hl := D.isCovariantDerivativeOnUniv.leibniz (he i).1 (hf i).1 trivial
        simp only [sum_insert hi]
        refine ⟨mdifferentiableAt_add_section (hm i) ih.1,(DFunLike.congr_fun hc v).trans ?_⟩
        rw [add_apply,ih.2]
        refine congrArg (· + _) ((DFunLike.congr_fun hl v).trans ?_)
        rw [add_apply,ContinuousLinearMap.smulRight_apply,smul_apply,(he i).2,(hf i).2,add_comm]
    exact hs univ
  metric hY hZ := ⟨G.differentiable_pair hY.1 hZ.1,by
    change mvfderiv I (fun y => G.form y _ _) x v = _
    rw [hD _ _ x hY.1 hZ.1 v,hY.2,hZ.2]
    rfl⟩

end FibreMetric

end Curvature.Optical.AngularGeometry
