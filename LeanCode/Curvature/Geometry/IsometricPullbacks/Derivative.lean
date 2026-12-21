import Curvature.Geometry.IsometricPullbacks.Charts
import Curvature.Introduction.Size.Jets

/-!
# Transport of mixed covariant derivatives on open domains

For `st:fm208-1:isometric-pullbacks`, matching the charts identifies
the connection matrices. The ordinary partials of all the tensor
entries agree on the chart part of the open field domain. Inducting
on the derivative order also covers every previous derivative slot.
-/

open Filter Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.IsometricPullback

variable {E M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
    (e : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M N ∞) {r s : ℕ}
local notation "I" => 𝓘(ℝ,E)
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,E) ∞ N]
    {g : BilinearField 𝓘(ℝ,E) M} {h : BilinearField 𝓘(ℝ,E) N}
    (hg : IsRiemannian 𝓘(ℝ,E) g) (hh : IsRiemannian 𝓘(ℝ,E) h)
    (he : inducedField 𝓘(ℝ,E) 𝓘(ℝ,E) e h = g)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)
    {A : Tensor.Field E M r s} {B : Tensor.Field E N r s} {U : Set N}

include he

include hg hh in
theorem christoffel {χ : OpenPartialHomeomorph N E} (hχ : χ ∈ maximalAtlas I ∞ N) :
    EqOn (Chart.christoffel (Atlas.coefficients (chart e χ) g))
      (Chart.christoffel (Atlas.coefficients χ h)) χ.target :=
  (hg.chart_metric (chart_atlas e hχ)).christoffel_eqOn (hh.chart_metric hχ)
    χ.open_target.uniqueDiffOn Subset.rfl Subset.rfl (coefficients e he hχ)

theorem covariantDerivative_on (ho : IsOpen U) (hB : Tensor.RegularOn b ∞ B U)
    (hA : ∀ p ∈ e ⁻¹' U, A p = pull e B p) :
    ∀ p ∈ e ⁻¹' U, Tensor.covariantDerivative b hg.toSmoothMetric A p =
      pull e (Tensor.covariantDerivative b hh.toSmoothMetric B) p := by
  intro p hp
  have ha := (pull_regular e b hB).congr (fun _ hx => (hA _ hx).symm)
  let χ := chartAt E (e p)
  let ξ := chart e χ
  have hχ : χ ∈ maximalAtlas I ∞ N := chart_mem_maximalAtlas (e p)
  have hξ : ξ ∈ maximalAtlas I ∞ M := chart_atlas e hχ
  have hm : e p ∈ χ.source := mem_chart_source _ _
  have hn : p ∈ ξ.source := hm
  let y := χ (e p)
  let W := χ.target ∩ χ.symm ⁻¹' U
  have hw : IsOpen W := χ.isOpen_inter_preimage_symm ho
  have hy : y ∈ W := ⟨χ.map_source hm,by
    rw [mem_preimage,show χ.symm y = e p from χ.left_inv hm]
    exact hp⟩
  have hc (i j) : EqOn (Tensor.inChart b ξ A i j) (Tensor.inChart b χ B i j) W := by
    intro z hz
    have hz' : ξ.symm z ∈ e ⁻¹' U := by
      change e (e.symm (χ.symm z)) ∈ U
      rw [e.apply_symm_apply]
      exact hz.2
    refine Eq.trans ?_ (entries e b hχ B i j hz.1)
    change Tensor.inChart b ξ A i j z = Tensor.inChart b ξ (pull e B) i j z
    unfold Tensor.inChart
    rw [hA _ hz']
  apply (Tensor.components (Atlas.coordinateBasis hξ hn b) _ _).injective
  funext ij
  rw [components,mapped_basis e b hχ hm,
    ← Tensor.inChart_apply b hξ hn,← Tensor.inChart_apply b hχ hm,
    Tensor.covariantDerivative_inChart hg.toSmoothMetric hξ hn (ho.preimage e.continuous) hp ha,
    Tensor.covariantDerivative_inChart hh.toSmoothMetric hχ hm ho hp hB]
  change Tensor.covarAt b g ξ A y _ _ _ = Tensor.covarAt b h χ B y _ _ _
  have hΓ : Chart.christoffel (Atlas.coefficients ξ g) y =
      Chart.christoffel (Atlas.coefficients χ h) y := christoffel e hg hh he hχ hy.1
  have hd (i j) : fderiv ℝ (Tensor.inChart b ξ A i j) y =
      fderiv ℝ (Tensor.inChart b χ B i j) y :=
    ((hc i j).eventuallyEq_of_mem (hw.mem_nhds hy)).fderiv_eq
  simp only [Tensor.covarAt_apply,hΓ,hd,fun i j => hc i j hy]

theorem covariantDerivative (hB : Tensor.RegularOn b ∞ B univ) :
    Tensor.covariantDerivative b hg.toSmoothMetric (pull e B) =
      pull e (Tensor.covariantDerivative b hh.toSmoothMetric B) :=
  funext fun _ => covariantDerivative_on e hg hh he b isOpen_univ hB (fun _ _ => rfl) _ (mem_univ _)

omit he in
/-- The project derivative iterated on a total representative of
a field on an open set. Only the values on that set are used. -/
def iterate (b : Basis ι ℝ E) (hg : IsRiemannian I g) (A : Tensor.Field E M r s) :
    (j : ℕ) → Tensor.Field E M r (s+j)
  | 0 => A
  | j+1 => Tensor.covariantDerivative b hg.toSmoothMetric (iterate b hg A j)

omit he in
theorem iterate_regular {W : Set M} (ho : IsOpen W) (hA : Tensor.RegularOn b ∞ A W)
    (j : ℕ) : Tensor.RegularOn b ∞ (iterate b hg A j) W := by
  induction j with
  | zero => exact hA
  | succ j ih => exact Tensor.smooth_covariantDerivative hg.toSmoothMetric ho ih

theorem jets_on (ho : IsOpen U) (hB : Tensor.RegularOn b ∞ B U)
    (hA : ∀ p ∈ e ⁻¹' U, A p = pull e B p) (j : ℕ) :
    ∀ p ∈ e ⁻¹' U, iterate b hg A j p = pull e (iterate b hh B j) p := by
  induction j with
  | zero => exact hA
  | succ j ih =>
    exact covariantDerivative_on e hg hh he b ho (iterate_regular hh b ho hB j) ih

omit he in
theorem iterate_eq_jets (hA : Coarea.RegularTensor I b ∞ A) (j : ℕ) :
    iterate b hg A j =
      (Cap.jets (chartExtensions_of_smooth contMDiff_id) hg.toSmoothMetric hA j).val := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate,ih]
    exact (Cap.derivative_eq_covariantDerivative (chartExtensions_of_smooth contMDiff_id)
      hg.toSmoothMetric
      (Cap.jets (chartExtensions_of_smooth contMDiff_id) hg.toSmoothMetric hA j).property).symm

theorem jets (hB : Tensor.RegularOn b ∞ B univ) (j : ℕ) :
    (Cap.jets (chartExtensions_of_smooth contMDiff_id) hg.toSmoothMetric
      (show Tensor.RegularOn b ∞ (pull e B) univ from pull_regular e b hB).coarea j).val =
    pull e (Cap.jets (chartExtensions_of_smooth contMDiff_id) hh.toSmoothMetric hB.coarea j).val := by
  rw [← iterate_eq_jets hg b,← iterate_eq_jets hh b]
  exact funext fun _ => jets_on e hg hh he b isOpen_univ hB (fun _ _ => rfl) j _ (mem_univ _)

end Curvature.IsometricPullback
