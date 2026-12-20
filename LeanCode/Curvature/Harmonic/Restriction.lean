import Curvature.Harmonic.Chart

/-!
# Restriction and translation of a harmonic chart

`st:harmonic-a:restriction`. No attainment of the harmonic radius or
connectedness of the ambient manifold is needed.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic

local notation "I" => 𝓘(ℝ, X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {χ : OpenPartialHomeomorph M X} {p q : M} {r s ε : ℝ}

def recenter (hg : IsRiemannian I g) (χ : OpenPartialHomeomorph M X) (q : M) (s : ℝ) :=
  (χ.restr (hg.spatialBall q s)).trans (Homeomorph.subRight (χ q)).toOpenPartialHomeomorph

theorem recenter_apply (x : M) : recenter hg χ q s x = χ x - χ q := rfl

theorem recenter_symm (y : X) : (recenter hg χ q s).symm y = χ.symm (y + χ q) := rfl

theorem recenter_maps :
    MapsTo (fun y => y + χ q) (recenter hg χ q s).target χ.target :=
  fun _ hy => hy.2.1

theorem recenter_atlas (hχ : χ ∈ maximalAtlas I ∞ M) :
    recenter hg χ q s ∈ maximalAtlas I ∞ M := by
  apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
  constructor
  · have hs : (recenter hg χ q s).source ⊆ χ.source := fun _ hx => hx.1.1
    exact ((contMDiffOn_of_mem_maximalAtlas hχ).mono hs).sub_const (χ q)
  · have ht : ContMDiff I I ∞ (fun y => y + χ q) := contMDiff_iff_contDiff.mpr (by fun_prop)
    exact (contMDiffOn_symm_of_mem_maximalAtlas hχ).comp ht.contMDiffOn recenter_maps

theorem coefficients_recenter (hχ : χ ∈ maximalAtlas I ∞ M)
    {y : X} (hy : y ∈ (recenter hg χ q s).target) :
    Atlas.coefficients (recenter hg χ q s) g y = Atlas.coefficients χ g (y + χ q) := by
  have hh := recenter_atlas (hg := hg) (q := q) (s := s) hχ
  obtain ⟨x,hx,rfl⟩ := (recenter hg χ q s).surjOn hy
  have hx' : x ∈ χ.source := hx.1.1
  have he : χ ∘ (recenter hg χ q s).symm =ᶠ[𝓝 (recenter hg χ q s x)] (fun z => z + χ q) := by
    filter_upwards [(recenter hg χ q s).open_target.eventually_mem
      ((recenter hg χ q s).map_source hx)] with z hz using χ.right_inv (recenter_maps hz)
  have hd : fderiv ℝ (χ ∘ (recenter hg χ q s).symm) (recenter hg χ q s x) =
      ContinuousLinearMap.id ℝ X := by
    rw [he.fderiv_eq]
    exact ((hasFDerivAt_id (𝕜 := ℝ) _).add_const (χ q)).fderiv
  ext u v
  rw [Atlas.coefficients_transition hh hx hχ hx', hd, recenter_apply, sub_add_cancel]
  rfl

theorem hessian_recenter (hχ : χ ∈ maximalAtlas I ∞ M)
    {y : X} (hy : y ∈ (recenter hg χ q s).target) :
    hessianSize (recenter hg χ q s) g y = hessianSize χ g (y + χ q) := by
  have he (i j : Fin 3) : (fun t => metricMatrix (recenter hg χ q s) g t i j) =ᶠ[𝓝 y]
      fun t => metricMatrix χ g (t + χ q) i j := by
    filter_upwards [(recenter hg χ q s).open_target.eventually_mem hy] with t ht
    rw [metricMatrix, metricMatrix, coefficients_recenter hχ ht]
  have hd (i j a b : Fin 3) :
      Sobolev.directional [Sobolev.axis a, Sobolev.axis b]
        (fun t => metricMatrix (recenter hg χ q s) g t i j) y =
      Sobolev.directional [Sobolev.axis a, Sobolev.axis b]
        (fun t => metricMatrix χ g t i j) (y + χ q) := by
    have hh : (fun v => fderiv ℝ (fun t => metricMatrix (recenter hg χ q s) g t i j) v
        (Sobolev.axis b)) =ᶠ[𝓝 y]
        fun v => fderiv ℝ (fun t => metricMatrix χ g t i j) (v + χ q) (Sobolev.axis b) := by
      filter_upwards [(he i j).eventuallyEq_nhds] with z hz
      rw [hz.fderiv_eq, fderiv_comp_add_right (f := fun t => metricMatrix χ g t i j)]
    simp only [Sobolev.directional]
    rw [hh.fderiv_eq, fderiv_comp_add_right (f := fun v =>
      fderiv ℝ (fun t => metricMatrix χ g t i j) v (Sobolev.axis b))]
  simp only [hessianSize, hd]

theorem hessianNorm_recenter (hχ : χ ∈ maximalAtlas I ∞ M) :
    hessianNorm (recenter hg χ q s) g ≤ hessianNorm χ g := by
  let e := recenter hg χ q s
  have hi : e.target ⊆ (fun y => y + χ q) ⁻¹' χ.target := recenter_maps
  have ht := (measurePreserving_add_right volume (χ q)).restrict_preimage χ.open_target.measurableSet
  have he : hessianSize e g =ᵐ[volume.restrict e.target] hessianSize χ g ∘ (fun y => y + χ q) :=
    (ae_restrict_iff' e.open_target.measurableSet).mpr
      (.of_forall fun _ hy => hessian_recenter hχ hy)
  rw [hessianNorm, eLpNorm_congr_ae he]
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hi)).trans_eq ?_
  have hme : MeasurableEmbedding (fun y => y + χ q) := (MeasurableEquiv.addRight _).measurableEmbedding
  rw [← hme.eLpNorm_map_measure, ht.map_eq]
  rfl

theorem ball_subset [T2Space M] (hq : q ∈ hg.spatialBall p r) (hs : 0 < s)
    (hs' : s ≤ r - (hg.edist p q).toReal) : hg.spatialBall q s ⊆ hg.spatialBall p r := by
  letI : EMetricSpace M := hg.emetric
  intro x hx
  have hq' := (show hg.edist p q < ENNReal.ofReal r from hq).trans_le le_top
  have ht : hg.edist p x ≤ hg.edist p q + hg.edist q x := edist_triangle p q x
  have hr : hg.edist p q + ENNReal.ofReal s ≤ ENNReal.ofReal r := by
    have he := ENNReal.ofReal_le_ofReal (show (hg.edist p q).toReal + s ≤ r by linarith)
    rwa [ENNReal.ofReal_add ENNReal.toReal_nonneg hs.le, ENNReal.ofReal_toReal hq'.ne] at he
  exact lt_of_le_of_lt ht ((ENNReal.add_lt_add_left hq'.ne hx).trans_le hr)

theorem restriction [T2Space M] (h : IsHarmonicChart hg p r ε χ)
    (hq : q ∈ hg.spatialBall p r) (hs : 0 < s) (hs' : s ≤ r - (hg.edist p q).toReal) :
    IsHarmonicChart hg q s ε (recenter hg χ q s) := by
  have hi : hg.spatialBall q s ⊆ χ.source := h.source.symm ▸ ball_subset hq hs hs'
  have hn := hessianNorm_recenter (hg := hg) (q := q) (s := s) h.atlas
  refine ⟨hs,h.tolerance,recenter_atlas h.atlas,?_,sub_self _,?_,?_,hn.trans_lt h.finite,?_⟩
  · rw [recenter, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.restr_source,
      (hg.isOpen_spatialBall q s).interior_eq]
    simp [inter_eq_right.mpr hi]
  · intro i x hx
    have he : (fun z => recenter hg χ q s z i) = fun z => χ z i - χ q i := rfl
    rw [he, laplacian_sub_const]
    exact h.harmonic i x hx.1.1
  · intro y hy v
    rw [coefficients_recenter h.atlas hy]
    exact h.comparison _ (recenter_maps hy) v
  · have hsr := hs'.trans (sub_le_self r ENNReal.toReal_nonneg)
    exact (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hsr)) hn).trans h.bound

end Curvature.Harmonic
