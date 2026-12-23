import Curvature.FIO.Face.Basic

/-!
# The area density of a transported face

Lemma `st:fd140-1:chart`, the measure of a level. For the pull-back `Ψ(t,·)^*g_t` to the labels
`y ∈ ℝ²` put `J = √det(Ψ(t,·)^*g_t)`. The comparison on the vectors `(0,v)` gives `K⁻¹ ≤ J ≤ K`, the
induced area of a section is `J dy`, and `dt dA_t = J dt dy`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Matrix Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Curvature.FIO.Face

open Angular (Space Sphere)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (BufferSlab gram gram_bounds gram_germ level_area areaMatrix_apply)
open Parabolic (spatialDeriv)
open Sharp (time)
open Slab (side Germ)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

namespace OpticalFace

variable {S K t : ℝ} {B : BufferSlab S K} {θ : Sphere} (C : OpticalFace B θ) (z : ℝ)

/-- The slice `x(t,·)` of the chart as a diffeomorphism. -/
def slice (ht : t ∈ Icc 0 S) : (ℝ × R₂) ≃ₘ[ℝ] Space where
  toFun w := C.x (t,w)
  invFun y := C.labels (t,y)
  left_inv := C.left t ht
  right_inv := C.right t ht
  contMDiff_toFun := (C.smooth.spatial ht).contMDiff
  contMDiff_invFun := (C.labels_smooth.spatial ht).contMDiff

theorem pullForm_symm (ht : t ∈ Icc 0 S) (w v v' : ℝ × R₂) :
    pullForm B C.x (t,w) v v' = pullForm B C.x (t,w) v' v := B.slice_symm ht _ _ _

theorem pullForm_smooth : Slab.Smooth (Icc 0 S) (pullForm B C.x) := fun w hw => by
  have hc := C.smooth w hw
  have hg : Germ (Icc 0 S) (fun p => B.slab.slice (p.1,C.x p)) w :=
    (B.slice_smooth (w.1,C.x w) ⟨hw.1,mem_univ _⟩).substitute hc hw Subset.rfl
  exact (Exterior.ScaledPhase.germ_pair hg hc.spatial).postcomp hw isOpen_univ (mem_univ _)
    Buffer.bilinearComp_smooth.contDiffOn

/-- The matrix of `Ψ(t,·)^*g_t` in the labels `y ∈ ℝ²`. -/
def areaMatrix (w : ℝ × R₂) : Matrix (Fin 2) (Fin 2) ℝ :=
  gram (pullForm B C.x (w.1,(z,w.2))) (.inr ℝ ℝ R₂)

/-- The density `J(t,y) = √det(Ψ(t,·)^*g_t)`. -/
def density (w : ℝ × R₂) : ℝ := √(C.areaMatrix z w).det

/-- The bounds `K⁻¹ ≤ J ≤ K` on the closed strip. -/
theorem density_bounds (ht : t ∈ Icc 0 S) (y : R₂) : 0 < (C.areaMatrix z (t,y)).det ∧
    K⁻¹ ≤ C.density z (t,y) ∧ C.density z (t,y) ≤ K := by
  have h0 := B.Λ_pos.le
  have hq : (√K)^2 = K := Real.sq_sqrt h0
  have h := gram_bounds (d := 2) (pullForm B C.x (t,(z,y))) (.inr ℝ ℝ R₂)
    (C.pullForm_symm ht _) (a := √K) (Real.one_le_sqrt.mpr B.one_le_Λ) fun v => by
      have h := C.comparable t ht (z,y) (0,v)
      rw [zero_pow two_ne_zero,zero_add] at h
      rw [hq]
      exact h
  rwa [hq] at h

theorem density_smooth : Slab.Smooth (Icc 0 S) (C.density z) := fun w hw => by
  have hm : ContDiff ℝ ∞ fun p : ℝ × R₂ => ((p.1,(z,p.2)) : ℝ × (ℝ × R₂)) :=
    contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  have h := (C.pullForm_smooth (w.1,(z,w.2)) ⟨hw.1,mem_univ _⟩).precomp
    (a := fun p : ℝ × R₂ => ((p.1,(z,p.2)) : ℝ × (ℝ × R₂))) isOpen_univ (mem_univ w)
    hm.contDiffOn fun _ hp => ⟨hp.1,mem_univ _⟩
  exact gram_germ (.inr ℝ ℝ R₂) h hw (C.density_bounds z hw.1 w.2).1

/-- The induced area of the section `P_t` is `J(t,y) dy`. -/
theorem section_area (ht : t ∈ Icc 0 S) : PhaseSlab.sectionArea B.phase t z θ =
    (volume.withDensity fun y : R₂ => ENNReal.ofReal (C.density z (t,y))).map
      fun y => C.x (t,(z,y)) := by
  have hu (w : ℝ × R₂) : B.phase.phase θ (t,C.slice ht w) = w.1 := C.level t ht w
  rw [PhaseSlab.sectionArea_eq B.phase ht (mem_univ θ),
    level_area (PhaseSlab.regular B.phase ht (mem_univ θ)) (C.slice ht) hu z]
  have hd (y w : R₂) : fderiv ℝ (fun y : R₂ => C.slice ht (z,y)) y w =
      spatialDeriv C.x (t,(z,y)) (0,w) := by
    have h₁ := ((C.smooth.spatial ht).differentiable (by simp) (z,y)).hasFDerivAt
    have h₂ := h₁.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) z y)
    exact DFunLike.congr_fun h₂.fderiv w
  change (volume.withDensity _).map (fun y : R₂ => C.x (t,(z,y))) = _
  refine congrArg (fun J => (volume.withDensity J).map fun y : R₂ => C.x (t,(z,y))) ?_
  funext y
  refine congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => ENNReal.ofReal √M.det) ?_
  ext i k
  rw [areaMatrix_apply,hd,hd]
  rfl

theorem lintegral_section (ht : t ∈ Icc 0 S) {f : Space → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂PhaseSlab.sectionArea B.phase t z θ =
      ∫⁻ y, ENNReal.ofReal (C.density z (t,y)) * f (C.x (t,(z,y))) := by
  have hp : Measurable (Prod.mk z : R₂ → ℝ × R₂) := measurable_prodMk_left
  have hY := (C.smooth.spatial ht).continuous.measurable.comp hp
  have hJ := ((C.density_smooth z).spatial ht).continuous.measurable.ennreal_ofReal
  rw [C.section_area z ht]
  exact Buffer.lintegral_push hJ.aemeasurable hY.aemeasurable hf

theorem slab_eq : Sharp.slab S = volume.restrict (Icc 0 S ×ˢ (univ : Set R₂)) := by
  rw [Sharp.slab,Sharp.time,Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]

theorem chart_continuous : ContinuousOn (C.chart z) (Icc 0 S ×ˢ univ) := by
  have hi : Continuous fun p : ℝ × R₂ => (p.1,(z,p.2)) := by fun_prop
  exact continuousOn_fst.prodMk (C.smooth.smooth.continuousOn.comp hi.continuousOn
    fun _ hp => ⟨hp.1,mem_univ _⟩)

theorem chart_aemeasurable : AEMeasurable (C.chart z) (Sharp.slab S) := by
  rw [slab_eq]
  exact (C.chart_continuous z).aemeasurable (measurableSet_Icc.prod .univ)

theorem density_aemeasurable :
    AEMeasurable (fun w => ENNReal.ofReal (C.density z w)) (Sharp.slab S) := by
  rw [slab_eq]
  exact ((C.density_smooth z).smooth.continuousOn.aemeasurable
    (measurableSet_Icc.prod .univ)).ennreal_ofReal

/-- The formula `dt dA_t = J dt dy` on the level, in the transported chart. -/
theorem face_measure : measure B θ z = (weighted S (C.density z)).map (C.chart z) := by
  have hF := C.chart_aemeasurable z
  have hJ := C.density_aemeasurable z
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [measure,PhaseSlab.lintegral_face B.phase hf,weighted]
  refine (setLIntegral_congr_fun measurableSet_Icc fun t ht =>
    C.lintegral_section z ht (hf.comp measurable_prodMk_left)).trans ?_
  exact ((Buffer.lintegral_push hJ hF hf).trans
    (lintegral_prod _ (hJ.mul (hf.comp_aemeasurable hF)))).symm

end OpticalFace
end Curvature.FIO.Face
