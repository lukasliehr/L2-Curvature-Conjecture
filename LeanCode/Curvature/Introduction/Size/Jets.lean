import Curvature.Geometry.MaximalSlab.Geometry
import Curvature.Introduction.Maximal

/-!
# Covariant jets in the two spatial tensor conventions

For `st:zp-s001:initial-size`, the ambient jet construction used for
scaling reduces on an open manifold to the Levi–Civita derivative
with the differentiating direction in the first lower slot.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature
open Tensor Atlas Chart

section Chart

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ E} {r s : ℕ}
    {F : Field E M r s} {g : BilinearField 𝓘(ℝ,E) M}

local notation "I" => 𝓘(ℝ,E)

omit [FiniteDimensional ℝ E] in
theorem Coarea.tensorEntry_eq_inChart (b : Basis ι ℝ E) (F : Field E M r s)
    (a : M) (i : Fin r → ι) (j : Fin s → ι) {x : E}
    (hx : x ∈ (extChartAt I a).target) :
    Coarea.tensorEntry I b F a i j x = inChart b (chartAt E a) F i j x := by
  obtain ⟨p,hp,rfl⟩ := (extChartAt I a).surjOn hx
  have hp' : p ∈ (chartAt E a).source := by rwa [extChartAt_source] at hp
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) a
  change _ = inChart b (chartAt E a) F i j (chartAt E a p)
  rw [inChart_apply b hχ hp',components_eq_evaluate,Coarea.tensorEntry,
    (extChartAt I a).left_inv hp]
  have hi : (chartD I a p).inverse = (differential hχ hp').symm.toContinuousLinearMap :=
    ContinuousLinearMap.inverse_equiv (differential hχ hp')
  simp only [hi,Function.comp_def,dual_coordinateBasis]
  rfl

omit [FiniteDimensional ℝ E] in
theorem Tensor.RegularOn.coarea {k : ℕ∞ω} (h : RegularOn b k F univ) :
    Coarea.RegularTensor I b k F := by
  intro a x hx i j
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) a
  refine ⟨inChart b (chartAt E a) F i j,(chartAt E a).target,(chartAt E a).open_target,?_,
    (h _ hχ i j).mono (fun y hy => ⟨hy,mem_univ _⟩),fun _ hy =>
      (Coarea.tensorEntry_eq_inChart b F a i j hy.1).symm⟩
  rw [extChartAt_target] at hx
  exact hx.1

theorem Cap.derivative_eq_covariantDerivative (ha : HasChartExtensions I I (id : M → M))
    (hg : SmoothMetric I g) (hF : Coarea.RegularTensor I b ∞ F) :
    Cap.derivative ha hg hF = covariantDerivative b hg F := by
  letI := FiniteDimensional.complete ℝ E
  funext p
  let A := Cap.preferred ha p
  let R := Cap.chosen ha hg hF p
  let χ := chartAt E p
  have hp := mem_chart_source E p
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have he : A.basis ha R.source b = Tensor.preferred b p := by
    ext1 i
    rw [Cap.SmoothChart.basis_apply]
    have hi : (A.D p).inverse = (differential hχ hp).symm.toContinuousLinearMap :=
      ContinuousLinearMap.inverse_equiv (differential hχ hp)
    rw [hi]
    rfl
  let V := (extChartAt I p).target ∩ R.domain
  have ho : IsOpen V := (isOpen_extChartAt_target p).inter R.regular.isOpen
  have hx : χ p ∈ V := ⟨mem_extChartAt_target _,R.mem⟩
  have hsub : V ⊆ χ.target := by
    intro x h
    have hh := h.1
    rw [extChartAt_target] at hh
    exact hh.1
  have hm : EqOn R.metric (coefficients χ g) V :=
    fun _ h => (R.metric_agrees h).trans (chartMetric_eq_coefficients g p (hsub h))
  have hΓ := R.regular.christoffel_eqOn (hg.chart_metric hχ) ho.uniqueDiffOn
    inter_subset_right hsub hm hx
  have ht : R.tensor =ᶠ[𝓝 (χ p)] chartArray b χ F := by
    filter_upwards [ho.mem_nhds hx] with y hy
    rw [R.agrees hy]
    exact Matrix.ext fun i j => Coarea.tensorEntry_eq_inChart b F p i j hy.1
  have hd (v : E) : Cap.partials R.tensor (χ p) v = directional b χ F (χ p) v := by
    ext i j
    have heq : (fun y => R.tensor y i j) =ᶠ[𝓝 (χ p)] inChart b χ F i j :=
      ht.mono fun _ h => congrArg (fun B => B i j) h
    exact DFunLike.congr_fun (heq.fderiv_eq (𝕜 := ℝ)) v
  rw [R.derivative_eq ha hg hF,Cap.Rep.value,he]
  refine congrArg _ (funext fun ij => ?_)
  change Cap.corrected b R.metric R.tensor (χ p) (b (ij.2 0)) ij.1 (Fin.tail ij.2) =
    covarAt b g χ F (χ p) (b (ij.2 0)) ij.1 (Fin.tail ij.2)
  rw [Cap.corrected,hΓ,ht.eq_of_nhds,hd]
  rfl

end Chart

open Harmonic (X)

namespace IsRiemannian
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g)
    {q : ℕ} {F : Field X M 0 q} (hF : Coarea.RegularTensor I Initial.basis ∞ F)

def covJets (j : ℕ) : Field X M 0 (q+j) :=
  (Cap.jets (chartExtensions_of_smooth contMDiff_id) hg.toSmoothMetric hF j).val

theorem covJets_regular (j : ℕ) :
    Coarea.RegularTensor I Initial.basis ∞ (hg.covJets hF j) :=
  (Cap.jets (chartExtensions_of_smooth contMDiff_id) hg.toSmoothMetric hF j).property

theorem covJets_zero : hg.covJets hF 0 = F := rfl

theorem covJets_succ (j : ℕ) :
    hg.covJets hF (j+1) =
      covariantDerivative Initial.basis hg.toSmoothMetric (hg.covJets hF j) :=
  Cap.derivative_eq_covariantDerivative (chartExtensions_of_smooth contMDiff_id)
    hg.toSmoothMetric (hg.covJets_regular hF j)

end IsRiemannian
end Curvature
