import Curvature.Measure.PolarChart
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Uniqueness of surface measure from its chart densities

Part 1, Lemma 4.15 (`st:fm004-1:polar-measure`). Two stereographic
parametrizations with antipodal poles suffice for uniqueness. Their
differentials are injective because their left inverses are differentiable
at every point of the images.
-/

open MeasureTheory Metric Set Module
open scoped ENNReal InnerProductSpace

namespace Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- Stereographic charts satisfy the ambient regularity and rank conditions
in the surface density formula. -/
theorem stereographic_param_regular [Fact (finrank ℝ E = n + 1)]
    (v : sphere (0 : E) 1) :
    ContDiff ℝ 1 (fun y ↦ ((stereographic' n v).symm y : E)) ∧
    ∀ x, Function.Injective (fderiv ℝ (fun y ↦ ((stereographic' n v).symm y : E)) x) := by
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ)
    n (ne_zero_of_mem_unit_sphere v)).repr
  let F : EuclideanSpace ℝ (Fin n) → E := fun y ↦ ((stereographic' n v).symm y : E)
  let G := U ∘ stereoToFun (v : E)
  have hF : ContDiff ℝ 1 F :=
    ((contDiff_stereoInvFunAux (v := v.val)).comp (ℝ ∙ (v : E))ᗮ.subtypeL.contDiff).comp
      U.symm.contDiff
  have hGF : G ∘ F = id := by
    funext y
    exact (stereographic' n v).right_inv (by simp)
  refine ⟨hF, fun x ↦ ?_⟩
  have hne : innerSL ℝ (v : E) (F x) ≠ 1 := by
    intro he
    have hh := (stereographic' n v).map_target (x := x) (by simp)
    rw [stereographic'_source] at hh
    exact hh ((sphere_ext_iff _ _).mpr he).symm
  have hG : DifferentiableAt ℝ G (F x) := by
    have ho : IsOpen {w : E | innerSL ℝ (v : E) w ≠ 1} :=
      isOpen_ne_fun (innerSL ℝ (v : E)).continuous continuous_const
    have h := (U.contDiff.comp_contDiffOn (contDiffOn_stereoToFun (v := v.val) (n := 1)))
    exact (h.contDiffAt (ho.mem_nhds hne)).differentiableAt one_ne_zero
  have hcomp := fderiv_comp x hG (hF.differentiable one_ne_zero x)
  rw [hGF, fderiv_id] at hcomp
  have hleft : Function.LeftInverse (fderiv ℝ G (F x)) (fderiv ℝ F x) :=
    fun w ↦ DFunLike.congr_fun hcomp.symm w
  exact hleft.injective

variable [MeasurableSpace E] [BorelSpace E]

/-- The area prescription for every injective regular C¹ chart with open
image and continuous inverse. The chart source is included in the preimage
because a partial homeomorphism can take arbitrary values off its source. -/
def HasSphereChartDensity (n : ℕ) (σ : Measure (sphere (0 : E) 1)) : Prop :=
  ∀ c : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (sphere (0 : E) 1),
    ContDiffOn ℝ 1 (fun y ↦ (c y : E)) c.source →
    (∀ y ∈ c.source, Function.Injective (fderiv ℝ (fun x ↦ (c x : E)) y)) →
    ∀ C, MeasurableSet C → C ⊆ c.target →
      σ C = ∫⁻ y in c.source ∩ c ⁻¹' C,
        ENNReal.ofReal (surfaceJacobian (fderiv ℝ (fun x ↦ (c x : E)) y))

variable [FiniteDimensional ℝ E]

/-- Cone measure has the required surface densities. -/
theorem toSphere_hasSphereChartDensity (hd : finrank ℝ E = n + 1) :
    HasSphereChartDensity n (volume : Measure E).toSphere := by
  intro c hc _ C hC hsub
  rw [← c.image_source_eq_target] at hsub
  exact sphere_chart_density hd c.open_source c.injOn hc hC hsub

/-- The prescribed chart densities determine the Borel measure. -/
theorem sphere_measure_eq_of_chart_density (hd : finrank ℝ E = n + 1)
    {σ : Measure (sphere (0 : E) 1)} (hσ : HasSphereChartDensity n σ) :
    σ = (volume : Measure E).toSphere := by
  letI : Fact (finrank ℝ E = n + 1) := ⟨hd⟩
  have hpatch (v : sphere (0 : E) 1) (C : Set (sphere (0 : E) 1))
      (hC : MeasurableSet C) (hsub : C ⊆ {v}ᶜ) : σ C = (volume : Measure E).toSphere C := by
    let c := (stereographic' n v).symm
    obtain ⟨hreg, hrank⟩ := stereographic_param_regular (n := n) v
    have hc : C ⊆ c.target := by simpa [c] using hsub
    rw [hσ c hreg.contDiffOn (fun y _ ↦ hrank y) C hC hc,
      toSphere_hasSphereChartDensity hd c hreg.contDiffOn (fun y _ ↦ hrank y) C hC hc]
  haveI : Nontrivial E := finrank_pos_iff.mp (by omega : 0 < finrank ℝ E)
  obtain ⟨w, hw⟩ := (NormedSpace.sphere_nonempty (x := (0 : E))).mpr zero_le_one
  let v : sphere (0 : E) 1 := ⟨w, hw⟩
  ext C hC
  have hv := measurableSet_singleton v
  have hsub : C ∩ {v} ⊆ {-v}ᶜ :=
    inter_subset_right.trans (singleton_subset_iff.mpr (ne_neg_of_mem_unit_sphere ℝ v))
  rw [← measure_inter_add_sdiff C hv, hpatch (-v) _ (hC.inter hv) hsub,
    hpatch v _ (hC.diff hv) (sdiff_subset_compl C _), measure_inter_add_sdiff C hv]

end Curvature
