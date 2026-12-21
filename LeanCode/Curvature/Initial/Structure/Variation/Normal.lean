import Curvature.Initial.Structure.Variation.Gradient

/-!
# The smooth family of unit normals

Lemma 49.12 (`st:initial-angular:C-lemma`). The reciprocal norm is smooth
at every point of the open product by regularity of each slice.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels.Variation

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {J : Set ℝ} {u : M × ℝ → ℝ}
    {p : M} {t : ℝ} {f : M → ℝ}

local notation "I" => 𝓘(ℝ,V)
local notation "L" => 𝓘(ℝ,ℝ)

open Atlas
variable (D : Family g U J u) {χ : OpenPartialHomeomorph M V}

include D

theorem Family.chart_normal (hχ : χ ∈ maximalAtlas I ∞ M) :
    ContDiffOn ℝ ∞ (fun z : V × ℝ => vectorCoords χ (normal g (slice u z.2)) z.1)
      (region χ U J) := by
  let G := fun z : V × ℝ => vectorCoords χ (gradient I g (slice u z.2)) z.1
  let b := fun z : V × ℝ => coefficients χ g z.1 (G z) (G z)
  have he (x : M) (hx : x ∈ χ.source) (s : ℝ) :
      b (χ x,s) = g x (gradient I g (slice u s) x) (gradient I g (slice u s) x) := by
    simp only [b,G,coefficients_apply hχ hx,vectorCoords_apply hχ hx,
      ContinuousLinearEquiv.symm_apply_apply]
  have hg := D.chart_gradient hχ
  have hc : ContDiffOn ℝ ∞ b (region χ U J) :=
    (((D.metric.toSmoothMetric.chart_metric hχ).smooth.comp contDiffOn_fst
      (fun _ hz => hz.1.1)).clm_apply hg).clm_apply hg
  have hp : ∀ z ∈ region χ U J, 0 < b z := by
    rintro ⟨y,s⟩ ⟨⟨hy,hU⟩,hs⟩
    obtain ⟨x,hx,rfl⟩ := χ.surjOn hy
    change χ.symm (χ x) ∈ U at hU
    rw [χ.left_inv hx] at hU
    rw [he x hx s]
    exact (D.data hs).positive hU
  have hr := (hc.sqrt fun z hz => (hp z hz).ne').inv
    (fun z hz => (Real.sqrt_pos.mpr (hp z hz)).ne')
  refine (hr.smul hg).congr ?_
  rintro ⟨y,s⟩ ⟨⟨hy,_⟩,_⟩
  obtain ⟨x,hx,rfl⟩ := χ.surjOn hy
  change vectorCoords χ (normal g (slice u s)) (χ x) =
    (√(b (χ x,s)))⁻¹ • vectorCoords χ (gradient I g (slice u s)) (χ x)
  rw [vectorCoords_apply hχ hx,vectorCoords_apply hχ hx,normal,map_smul,lapse,he x hx]

theorem Family.normal_smooth (hp : p ∈ U) (ht : t ∈ J) : ContDiffAt ℝ ∞ (N g u p) t := by
  let c := chartAt V p
  have hc := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have hx := mem_chart_source V p
  have hm : (c p,t) ∈ region c U J := ⟨⟨c.map_source hx,by
    change c.symm (c p) ∈ U
    rwa [c.left_inv hx]⟩,ht⟩
  have h := (D.chart_normal hc).contDiffAt ((D.region_open c).mem_nhds hm)
  have hs : ContDiffAt ℝ ∞ (fun s : ℝ => (c p,s)) t :=
    contDiffAt_const.prodMk contDiffAt_id
  have hd := (differential hc hx).symm.contDiff.contDiffAt.comp t (h.comp t hs)
  refine hd.congr_of_eventuallyEq (.of_forall fun s => ?_)
  change normal g (slice u s) p = (differential hc hx).symm
    (vectorCoords (chartAt V p) (normal g (slice u s)) (chartAt V p p))
  rw [vectorCoords_apply hc hx]
  exact ((differential hc hx).symm_apply_apply _).symm

end Curvature.Initial.LocalLevels.Variation
