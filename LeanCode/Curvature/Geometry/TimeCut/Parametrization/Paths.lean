import Curvature.Geometry.Temporal.Regularity.Boxes

/-!
# Normal paths on the full time interval

For `st:finite-P1:cauchy-restriction`, the zeroth spatial word and its
continuous time derivative give a C¹ path at every fixed label. The
coordinate velocity identifies its manifold velocity, including both
attained ends of the interval.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M}

theorem chart_derivWithin [IsManifold I 1 M] {γ : ℝ → M}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ J.carrier) {s : ℝ} (hs : s ∈ J.carrier)
    {a : M} (ha : γ s ∈ (extChartAt I a).source) :
    HasDerivWithinAt (fun r => extChartAt I a (γ r))
      (chartD I a (γ s) (mfderivWithin 𝓘(ℝ, ℝ) I γ J.carrier s (1:ℝ))) J.carrier s := by
  have hd := (hc.mdifferentiableOn (by simp) _ hs).hasMFDerivWithinAt
  have he : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I a) (γ s) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I])
  have h : HasFDerivWithinAt (fun r => extChartAt I a (γ r))
      ((chartD I a (γ s)).comp (mfderivWithin 𝓘(ℝ, ℝ) I γ J.carrier s) : ℝ →L[ℝ] E) J.carrier s :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp (he.hasMFDerivAt.comp_hasMFDerivWithinAt s hd)
  exact h.hasDerivWithinAt

namespace Parametrization
variable (P : Parametrization I g J t F)

include P

variable [IsManifold 𝓘(ℝ, X) ∞ N]

theorem path_regular (x : N) : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (fun s => F (s,x)) J.carrier := by
  intro s hs
  rw [contMDiffWithinAt_iff_target,contMDiffWithinAt_iff_contDiffWithinAt]
  constructor
  · exact P.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun r hr => ⟨hr,trivial⟩) s hs
  let χ := chartAt X x
  have hχ := chart_mem_maximalAtlas (I := 𝓘(ℝ, X)) (n := ∞) x
  have hx : x ∈ χ.source := mem_chart_source X x
  have he : inLabels F χ (s,χ x) = F (s,x) := by simp only [inLabels,χ.left_inv hx]
  have hm := P.region_mem (χ := χ) (z := (s,χ x)) (a := F (s,x))
    ⟨⟨hs,χ.map_source hx⟩,by rw [mem_preimage,he]; exact mem_extChartAt_source _⟩
  have hc := (P.regular χ hχ (F (s,x))).time_path J.connected J.interior_nonempty
    χ.open_target hs (χ.map_source hx) hm
  simpa only [Function.comp_def,inLabels,χ.left_inv hx] using hc

variable [IsManifold I 1 M]

theorem path_velocity {s : ℝ} (hs : s ∈ J.carrier) (x : N) :
    mfderivWithin 𝓘(ℝ, ℝ) I (fun r => F (r,x)) J.carrier s (1:ℝ) =
      normalVelocity I g t (F (s,x)) := by
  have ha := mem_extChartAt_source (I := I) (F (s,x))
  apply (chartD_invertible I ha).injective
  exact ((chart_derivWithin (P.path_regular x) hs ha).derivWithin (J.uniqueDiff _ hs)).symm.trans
    ((P.velocity _ hs x _ ha).derivWithin (J.uniqueDiff _ hs))

theorem normal_line (p : M) :
    ∃ l : ℝ → M, l (t p) = p ∧ (∀ s ∈ J.carrier, t (l s) = s) ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I 1 l J.carrier ∧
      ∀ s ∈ J.carrier, mfderivWithin 𝓘(ℝ, ℝ) I l J.carrier s (1:ℝ) =
        normalVelocity I g t (l s) := by
  refine ⟨fun s => F (s,P.label p),?_,fun s hs => P.level _ hs _,P.path_regular _,
    fun _ hs => P.path_velocity hs _⟩
  rw [← P.fst_inverse p]
  exact P.homeo.apply_symm_apply p

end Parametrization
end Curvature.Temporal
