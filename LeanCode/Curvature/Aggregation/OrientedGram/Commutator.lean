import Curvature.Aggregation.OrientedGram.Calculus
import Curvature.Cartan.CurvatureSign.Vectors

/-!
# Derivatives of C² scalars along fields and the bracket up to the caps

Preparations for `st:fm143-2:null-currents`. A scalar is C² up to the caps when it has local C²
extensions in the charts, the convention (C1) of `st:coarea:conventions`. For such a `G` and a C¹
field `Y` the derivative `Y(G)` is C¹ up to the caps, and `X(YG) - Y(XG) = [X,Y]G` for smooth
fields at every point, caps included, with the bracket of the ambient manifold.
-/

open Filter Module Set Manifold IsManifold VectorField
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Aggregation.OrientedGram

open Coarea (IsC1Map IsC1Field)

section Jets

variable {E H M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : M → G} {a p : M} {F : E → G} {U : Set E}

/-- A local C² extension of a map in a chart. -/
structure JetRep (I : ModelWithCorners ℝ E H) (f : M → G) (a p : M) (F : E → G) (U : Set E) :
    Prop where
  isOpen : IsOpen U
  mem : extChartAt I a p ∈ U
  regular : ContDiffOn ℝ 2 F U
  agrees : ∀ z ∈ (extChartAt I a).source, extChartAt I a z ∈ U → F (extChartAt I a z) = f z

/-- `f ∈ C²(M;G)`, up to the boundary. -/
def IsC2Map (I : ModelWithCorners ℝ E H) (f : M → G) : Prop :=
  ∀ p a, p ∈ (extChartAt I a).source → ∃ F U, JetRep I f a p F U

theorem _root_.Curvature.SmoothScalar.jet {f : M → ℝ} (hf : SmoothScalar I f) : IsC2Map I f := by
  intro p a ha
  obtain ⟨F,U,D⟩ := hf p a ha
  exact ⟨F,U,D.isOpen,D.mem,mod_cast contDiffOn_infty.mp D.smooth 2,D.agrees⟩

theorem JetRep.move (D : JetRep I f a p F U) {z : M} (hu : extChartAt I a z ∈ U) :
    JetRep I f a z F U := ⟨D.isOpen,hu,D.regular,D.agrees⟩

theorem JetRep.differentiable (D : JetRep I f a p F U) :
    DifferentiableAt ℝ F (extChartAt I a p) :=
  (D.regular.contDiffAt (D.isOpen.mem_nhds D.mem)).differentiableAt two_ne_zero

/-- The derivative of a C² map in terms of an extension. -/
theorem JetRep.deriv [IsManifold I ∞ M] (D : JetRep I f a p F U)
    (ha : p ∈ (extChartAt I a).source) :
    HasMFDerivAt I 𝓘(ℝ,G) f p ((fderiv ℝ F (extChartAt I a p)).comp (chartD I a p)) := by
  haveI : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hE : f =ᶠ[𝓝 p] F ∘ extChartAt I a := by
    filter_upwards [extChartAt_source_mem_nhds' ha,
      (continuousAt_extChartAt' ha).preimage_mem_nhds (D.isOpen.mem_nhds D.mem)] with z hz hu
    exact (D.agrees z hz hu).symm
  have hχ : MDifferentiableAt I 𝓘(ℝ,E) (extChartAt I a) p :=
    mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at ha)
  exact (D.differentiable.hasFDerivAt.hasMFDerivAt.comp p hχ.hasMFDerivAt).congr_of_eventuallyEq hE

variable [IsManifold I ∞ M]

theorem JetRep.eval (D : JetRep I f a p F U) (ha : p ∈ (extChartAt I a).source)
    (v : TangentSpace I p) :
    mvfderiv I f p v = fderiv ℝ F (extChartAt I a p) (chartD I a p v) :=
  DFunLike.congr_fun (D.deriv ha).mfderiv v

/-- The derivative along a field in terms of extensions of both. -/
theorem JetRep.along {X : ∀ p : M, TangentSpace I p} {Y : E → E} {W : Set E}
    (D : JetRep I f a p F U) (hY : ∀ z ∈ (extChartAt I a).source, extChartAt I a z ∈ W →
      Y (extChartAt I a z) = chartD I a z (X z)) (z : M) (hz : z ∈ (extChartAt I a).source)
    (hu : extChartAt I a z ∈ U ∩ W) :
    fderiv ℝ F (extChartAt I a z) (Y (extChartAt I a z)) = mvfderiv I f z (X z) := by
  rw [hY z hz hu.2,(D.move hu.1).eval hz]

/-- `X(YG) - Y(XG) = [X,Y]G` at every point, caps included, for smooth fields and a C² scalar. -/
theorem bracket_along [FiniteDimensional ℝ E] {X Y : ∀ p : M, TangentSpace I p}
    (hX : SmoothField I X) (hY : SmoothField I Y) (D : JetRep I f p p F U) :
    MDifferentiableAt I 𝓘(ℝ,G) (fun q => mvfderiv I f q (Y q)) p ∧
    mvfderiv I (fun q => mvfderiv I f q (Y q)) p (X p) =
      mvfderiv I (fun q => mvfderiv I f q (X q)) p (Y p) +
        mvfderiv I f p (mlieBracket I X Y p) := by
  letI := FiniteDimensional.complete ℝ E
  haveI : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hp := mem_extChartAt_source (I := I) p
  have ht := mem_extChartAt_target (I := I) p
  obtain ⟨X',W₁,A⟩ := hX p p hp
  obtain ⟨Y',W₂,B⟩ := hY p p hp
  set x := extChartAt I p p
  have hF := D.regular.contDiffAt (D.isOpen.mem_nhds D.mem)
  have dF : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have dX : DifferentiableAt ℝ X' x :=
    (A.smooth.contDiffAt (A.isOpen.mem_nhds A.mem)).differentiableAt (by simp)
  have dY : DifferentiableAt ℝ Y' x :=
    (B.smooth.contDiffAt (B.isOpen.mem_nhds B.mem)).differentiableAt (by simp)
  have key {Z : ∀ p : M, TangentSpace I p} {Z' : E → E} {W : Set E} (hW : IsOpen W)
      (hx : x ∈ W) (dZ : DifferentiableAt ℝ Z' x)
      (hZ : ∀ z ∈ (extChartAt I p).source, extChartAt I p z ∈ W →
        Z' (extChartAt I p z) = chartD I p z (Z z)) :
      HasMFDerivAt I 𝓘(ℝ,G) (fun q => mvfderiv I f q (Z q)) p
        ((fderiv ℝ (fun y => fderiv ℝ F y (Z' y)) x).comp (chartD I p p)) := by
    have hE : (fun q => mvfderiv I f q (Z q)) =ᶠ[𝓝 p]
        (fun y => fderiv ℝ F y (Z' y)) ∘ extChartAt I p := by
      filter_upwards [extChartAt_source_mem_nhds (I := I) p,
        (continuousAt_extChartAt (I := I) p).preimage_mem_nhds
          ((D.isOpen.inter hW).mem_nhds ⟨D.mem,hx⟩)] with z hz hu
      exact (D.along hZ z hz hu).symm
    have hχ : MDifferentiableAt I 𝓘(ℝ,E) (extChartAt I p) p :=
      mdifferentiableAt_extChartAt (mem_chart_source H p)
    exact ((dF.clm_apply dZ).hasFDerivAt.hasMFDerivAt.comp p
      hχ.hasMFDerivAt).congr_of_eventuallyEq hE
  have kX := key A.isOpen A.mem dX fun z hz hu => A.eval hz hu
  have kY := key B.isOpen B.mem dY fun z hz hu => B.eval hz hu
  refine ⟨kY.mdifferentiableAt,?_⟩
  have e₁ : mvfderiv I (fun q => mvfderiv I f q (Y q)) p (X p) =
      fderiv ℝ (fun y => fderiv ℝ F y (Y' y)) x (X' x) := by
    rw [A.eval hp A.mem]
    exact DFunLike.congr_fun kY.mfderiv (X p)
  have e₂ : mvfderiv I (fun q => mvfderiv I f q (X q)) p (Y p) =
      fderiv ℝ (fun y => fderiv ℝ F y (X' y)) x (Y' x) := by
    rw [B.eval hp B.mem]
    exact DFunLike.congr_fun kX.mfderiv (Y p)
  have hs : (range I : Set E) =ᶠ[𝓝 x] (extChartAt I p).target :=
    (extChartAt_target_eventuallyEq (I := I) (x := p)).symm
  have e₃ : chartD I p p (mlieBracket I X Y p) = lieBracket ℝ X' Y' x := by
    have h₁ := Current.entry_eq_pullback X p
    have h₂ := Current.entry_eq_pullback Y p
    rw [← mlieBracketWithin_univ,mlieBracketWithin_apply,preimage_univ,univ_inter,
      lieBracketWithin_congr_set hs]
    simp only [lieBracketWithin_eq]
    rw [← fderivWithin_congr h₁ (h₁ ht),← fderivWithin_congr h₂ (h₂ ht),← h₁ ht,← h₂ ht,
      A.deriv hp,B.deriv hp,← A.agrees ⟨ht,A.mem⟩,← B.agrees ⟨ht,B.mem⟩]
    exact (chartD_invertible I hp).self_apply_inverse _
  have e₄ := fderiv_apply_lieBracket hF (by simp) dY dX
  rw [D.eval hp,e₃,e₄,e₁,e₂]
  abel

end Jets

section Regular

variable {E H M G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : M → G}

theorem IsC2Map.c1 (hf : IsC2Map I f) : IsC1Map I f := by
  intro p a ha
  obtain ⟨F,U,D⟩ := hf p a ha
  exact ⟨F,U,D.isOpen,D.mem,D.regular.of_le one_le_two,D.agrees⟩

/-- The derivative of a C² scalar along a C¹ field is C¹ up to the caps. -/
theorem IsC2Map.along [IsManifold I ∞ M] (hf : IsC2Map I f) {Y : ∀ p : M, TangentSpace I p}
    (hY : IsC1Field I Y) : IsC1Map I fun p => mvfderiv I f p (Y p) := by
  intro p a ha
  obtain ⟨F,U,D⟩ := hf p a ha
  obtain ⟨Y',W,C⟩ := hY p a ha
  exact ⟨fun y => fderiv ℝ F y (Y' y),U ∩ W,D.isOpen.inter C.isOpen,⟨D.mem,C.mem⟩,
    ((D.regular.fderiv_of_isOpen D.isOpen (by norm_num)).mono inter_subset_left).clm_apply
      (C.regular.mono inter_subset_right),
    fun z hz hu => D.along (fun z hz hw => C.eval hz hw) z hz hu⟩

end Regular

end Curvature.Aggregation.OrientedGram
