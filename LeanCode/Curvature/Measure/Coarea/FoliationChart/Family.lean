import Curvature.Measure.Coarea.FoliationChart.Tangent

/-!
# Regular families of scalar functions

`st:coarea:foliation-chart` for the specified list of independent
covectors. The splitting can be chosen once for the prescribed normal
dimension and its complementary dimension.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Coarea

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {U : Set M} {k : ℕ} {u : Fin k → M → ℝ} {p : M}

local notation "I" => 𝓘(ℝ,V)

def familyMap (u : Fin k → M → ℝ) (p : M) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i => u i p

theorem family_smooth (ho : IsOpen U) (hu : ∀ i, ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (u i) U) :
    ContMDiffOn I 𝓘(ℝ,EuclideanSpace ℝ (Fin k)) ∞ (familyMap u) U := by
  intro q hq
  let χ := chartAt V q
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) q
  have hs : q ∈ χ.source := mem_chart_source _ _
  let O := χ.target ∩ χ.symm ⁻¹' U
  have hp : χ q ∈ O := ⟨χ.map_source hs,by rw [mem_preimage,χ.left_inv hs]; exact hq⟩
  have hc : ContDiffOn ℝ ∞ (familyMap u ∘ χ.symm) O := by
    refine (contDiffOn_piLp 2).mpr fun i => ?_
    exact contMDiffOn_iff_contDiffOn.mp ((hu i).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hχ).mono inter_subset_left) inter_subset_right)
  have he : (familyMap u ∘ χ.symm) ∘ χ =ᶠ[𝓝 q] familyMap u :=
    (χ.open_source.eventually_mem hs).mono fun _ hz => congrArg (familyMap u) (χ.left_inv hz)
  have hd := (hc.contDiffAt ((χ.isOpen_inter_preimage_symm ho).mem_nhds hp)).contMDiffAt
  exact ((hd.comp q (contMDiffAt_of_mem_maximalAtlas hχ hs)).congr_of_eventuallyEq
    he.symm).contMDiffWithinAt

theorem family_differential (ho : IsOpen U) (hu : ∀ i, ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (u i) U)
    (hp : p ∈ U) (i : Fin k) (v : TangentSpace I p) :
    mvfderiv I (familyMap u) p v i = mvfderiv I (u i) p v := by
  let L : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hd := ((family_smooth ho hu).contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)
  have he := mfderiv_comp p L.differentiableAt.mdifferentiableAt hd
  rw [mfderiv_eq_fderiv,L.fderiv] at he
  exact (DFunLike.congr_fun he v).symm

variable [FiniteDimensional ℝ V]
local notation "N" => EuclideanSpace ℝ (Fin k)
local notation "Y" => EuclideanSpace ℝ (Fin (finrank ℝ V - k))

def levelSplit (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {k : ℕ} (hk : k < finrank ℝ V) :
    V ≃L[ℝ] EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (finrank ℝ V - k)) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simp only [finrank_prod, finrank_euclideanSpace_fin]
    omega)

variable (hk : k < finrank ℝ V) (ho : IsOpen U) (hu : ∀ i, ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ (u i) U)
    (hd : ∀ p ∈ U, LinearIndependent ℝ (fun i => mvfderiv 𝓘(ℝ,V) (u i) p))

include ho hu hd

theorem family_adapted (hp : p ∈ U) :
    ∃ A : AdaptedChart U (familyMap u) (levelSplit V hk), p ∈ A.chart.source := by
  apply adapted_chart _ ho hp (family_smooth ho hu)
  exact independent_surjective _ (family_differential ho hu hp) (hd p hp)

include hk in
theorem family_embedded (c : N) :
    IsEmbeddedSlice (V := V) N Y {x | x ∈ U ∧ familyMap u x = c} := by
  refine embedded_level (levelSplit V hk) ?_ ho (family_smooth ho hu) (fun x hx => ?_) c
  · rw [finrank_euclideanSpace_fin]
    omega
  · exact independent_surjective _ (family_differential ho hu hx) (hd x hx)

include hk in
theorem family_tangent (c : N) (q : {x | x ∈ U ∧ familyMap u x = c}) :
    letI := (family_embedded hk ho hu hd c).charted
    LinearMap.range (mfderiv 𝓘(ℝ,Y) I (Subtype.val :
      {x | x ∈ U ∧ familyMap u x = c} → M) q).toLinearMap =
        ⨅ i, LinearMap.ker (mvfderiv I (u i) q.val).toLinearMap := by
  let hS := family_embedded hk ho hu hd c
  letI := hS.charted
  obtain ⟨A,hA⟩ := family_adapted hk ho hu hd q.property.1
  ext v
  rw [Submodule.mem_iInf,LinearMap.mem_range]
  refine (A.tangent_iff hS q hA v).trans ?_
  constructor
  · intro h i
    change mvfderiv I (u i) q.val v = 0
    rw [← family_differential ho hu q.property.1,h]
    rfl
  · intro h
    exact PiLp.ext fun i => (family_differential ho hu q.property.1 i v).trans (h i)

end Curvature.Coarea
