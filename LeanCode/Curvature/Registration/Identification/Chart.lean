import Curvature.Registration.Scalar.Line
import Curvature.Registration.SegmentJet.Charts

/-!
# Transport of the differential up to an endpoint

For `st:registration:identification`, compute in a single ambient
chart near the point under consideration. Pullback on a neighbourhood
of each interior point gives a Hessian identity there. It extends
continuously to the closed segment even when the endpoint itself has
no open isometry neighbourhood or lies outside the cutoff region.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.Identification

open Scalar (Target LineAt LinearAt)
open Chart (Form IsMetricOn christoffel)
open Harmonic (X)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,Target)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {Z : M → Target} {G : Target → Form Target}
    {V U₁ : Set Target} {B : Target → Target →L[ℝ] Target →L[ℝ] Target}
    {u s r : ℝ}

/-- A smooth germ on the source side in the chart centered at the point. -/
def SmoothAt (I : ModelWithCorners ℝ E H) (Z : M → Target) (p : M) : Prop :=
  ∃ φ W, ChartRepresentative I R Z p (Z p) p φ W

/-- The pullback identity in a neighbourhood. No injectivity on a
whole neighbourhood is needed as an additional hypothesis. -/
def IsometryAt (I : ModelWithCorners ℝ E H) (g : BilinearField I M)
    (G : Target → Form Target) (U₁ : Set Target) (Z : M → Target) (p : M) : Prop :=
  Z p ∈ U₁ ∧ ∀ᶠ q in 𝓝 p, ∀ v w, g q v w = G (Z q) (mvfderiv I Z q v) (mvfderiv I Z q w)

theorem smoothAt_of_extensions (he : HasChartExtensions I R Z) (p : M) :
    SmoothAt I Z p :=
  he p p (Z p) (mem_extChartAt_source _) (mem_extChartAt_source _)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    {a p q : M} {φ : E → Target} {W : Set E} {K : E → Form E} {U : Set E}
    {b : Target}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem chart_value (D : ChartRepresentative I R Z a b p φ W)
    (hq : q ∈ (extChartAt I a).source) (hw : extChartAt I a q ∈ W) :
    φ (extChartAt I a q) = Z q := by
  rw [D.agrees _ hq hw,extChartAt_model_space_eq_id]
  rfl

omit [FiniteDimensional ℝ E] in
theorem chart_deriv (D : ChartRepresentative I R Z a b p φ W)
    (hq : q ∈ (extChartAt I a).source) (hw : extChartAt I a q ∈ W)
    (w : TangentSpace I q) :
    fderiv ℝ φ (extChartAt I a q) (chartD I a q w) = mvfderiv I Z q w := by
  have he : Z =ᶠ[𝓝 q] φ ∘ extChartAt I a := by
    filter_upwards [extChartAt_source_mem_nhds' hq,
      (continuousAt_extChartAt' hq).preimage_mem_nhds (D.isOpen.mem_nhds hw)] with z hz hV
    exact (chart_value D hz hV).symm
  have hd := ((D.smooth.contDiffAt (D.isOpen.mem_nhds hw)).differentiableAt (by simp)).mdifferentiableAt
  have hc : MDifferentiableAt I 𝓘(ℝ,E) (extChartAt I a) q :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I])
  unfold mvfderiv
  rw [he.mfderiv_eq,mfderiv_comp _ hd hc,mfderiv_eq_fderiv]
  rfl

theorem map_interior (hG : IsMetricOn G V) (hV : U₁ ⊆ V)
    (he : EqOn B (christoffel G) U₁) (hdim : finrank ℝ E = finrank ℝ Target)
    (D : ChartRepresentative I R Z a b p φ W) (H' : MetricRepresentative I g a p K U)
    (hq : q ∈ (extChartAt I a).source) (hw : extChartAt I a q ∈ W)
    (hu : extChartAt I a q ∈ U) (hi : IsometryAt I g G U₁ Z q) (v w : E) :
    fderiv ℝ φ (extChartAt I a q) (christoffel K (extChartAt I a q) v w) =
      fderiv ℝ (fderiv ℝ φ) (extChartAt I a q) v w +
        B (φ (extChartAt I a q)) (fderiv ℝ φ (extChartAt I a q) v)
          (fderiv ℝ φ (extChartAt I a q) w) := by
  obtain ⟨O,hO,ho,hm⟩ := mem_nhds_iff.mp hi.2
  obtain ⟨C,hc,hc',hsub⟩ := chart_neighbourhood hq ho hm
  let L := (U ∩ C) ∩ (W ∩ φ ⁻¹' V)
  have hl : IsOpen L := (H'.metric.isOpen.inter hc).inter
    (D.smooth.continuousOn.isOpen_inter_preimage D.isOpen hG.isOpen)
  have h₁ : φ (extChartAt I a q) ∈ U₁ := by rw [chart_value D hq hw]; exact hi.1
  have hl' : extChartAt I a q ∈ L := ⟨⟨hu,hc'⟩,hw,hV h₁⟩
  have Hφ : Chart.MetricPullbackOn φ K G ((extChartAt I a).target ∩ L) L V := by
    refine ⟨H'.metric.mono hl (fun _ hz => hz.1.1),hG,D.smooth.mono (fun _ hz => hz.2.1),
      (uniqueDiffOn_extChartAt_target a).inter hl,inter_subset_right,(fun _ hz => hz.2.2.2),
      hdim,?_⟩
    intro y hy i j
    obtain ⟨z,hz,rfl⟩ := (extChartAt I a).surjOn hy.1
    obtain ⟨i,rfl⟩ := (chartD_invertible I hz).surjective i
    obtain ⟨j,rfl⟩ := (chartD_invertible I hz).surjective j
    rw [H'.eval hz hy.2.1.1,chart_deriv D hz hy.2.2.1,chart_deriv D hz hy.2.2.1,
      chart_value D hz hy.2.2.1]
    exact hO (hsub z hz hy.2.1.2) i j
  rw [he h₁]
  exact Hφ.christoffel_map ⟨(extChartAt I a).map_source hq,hl'⟩ v w

theorem map_closed (hG : IsMetricOn G V) (hV : U₁ ⊆ V)
    (he : EqOn B (christoffel G) U₁) (hB : Continuous B)
    (hdim : finrank ℝ E = finrank ℝ Target) {γ : ℝ → M}
    (hu : u < s) (hr : r ∈ Icc u s) (hγ : ContinuousWithinAt γ (Icc u s) r)
    (hi : ∀ τ ∈ Ioo u s, IsometryAt I g G U₁ Z (γ τ))
    (D : ChartRepresentative I R Z a b (γ r) φ W)
    (H' : MetricRepresentative I g a (γ r) K U) (v w : E) :
    fderiv ℝ φ (extChartAt I a (γ r)) (christoffel K (extChartAt I a (γ r)) v w) =
      fderiv ℝ (fderiv ℝ φ) (extChartAt I a (γ r)) v w +
        B (φ (extChartAt I a (γ r))) (fderiv ℝ φ (extChartAt I a (γ r)) v)
          (fderiv ℝ φ (extChartAt I a (γ r)) w) := by
  letI := FiniteDimensional.complete ℝ E
  let x := extChartAt I a (γ r)
  let f := fun y => fderiv ℝ φ y (christoffel K y v w)
  let k := fun y => fderiv ℝ (fderiv ℝ φ) y v w +
    B (φ y) (fderiv ℝ φ y v) (fderiv ℝ φ y w)
  have hc : ContinuousAt (christoffel K) x :=
    H'.metric.smooth_christoffel.continuousOn.continuousAt (H'.metric.isOpen.mem_nhds H'.mem)
  have hd := D.smooth.fderiv_of_isOpen D.isOpen (m := ∞) (by simp)
  have h₀ : ContinuousAt φ x := D.smooth.continuousOn.continuousAt (D.isOpen.mem_nhds D.mem)
  have h₁ : ContinuousAt (fderiv ℝ φ) x :=
    hd.continuousOn.continuousAt (D.isOpen.mem_nhds D.mem)
  have h₂ : ContinuousAt (fderiv ℝ (fderiv ℝ φ)) x :=
    (hd.fderiv_of_isOpen D.isOpen (m := ∞) (by simp)).continuousOn.continuousAt
      (D.isOpen.mem_nhds D.mem)
  have hf : ContinuousAt f x := h₁.clm_apply
    ((hc.clm_apply continuousAt_const).clm_apply continuousAt_const)
  have hk : ContinuousAt k x :=
    ((h₂.clm_apply continuousAt_const).clm_apply continuousAt_const).add
      (((hB.continuousAt.comp h₀).clm_apply (h₁.clm_apply continuousAt_const)).clm_apply
        (h₁.clm_apply continuousAt_const))
  haveI := mem_closure_iff_nhdsWithin_neBot.mp
    (show r ∈ closure (Ioo u s) by rwa [closure_Ioo hu.ne])
  have hγ' := hγ.mono (Ioo_subset_Icc_self (a := u) (b := s))
  have ht : Tendsto (extChartAt I a ∘ γ) (𝓝[Ioo u s] r) (𝓝 x) :=
    (continuousAt_extChartAt' H'.source).tendsto.comp hγ'.tendsto
  refine tendsto_nhds_unique ((hf.tendsto.comp ht).congr' ?_) (hk.tendsto.comp ht)
  filter_upwards [self_mem_nhdsWithin,
    hγ'.eventually (extChartAt_source_mem_nhds' H'.source),
    ht.eventually (H'.metric.isOpen.mem_nhds H'.mem),
    ht.eventually (D.isOpen.mem_nhds D.mem)] with τ hτ ha hU hW
  exact map_interior hG hV he hdim D H' ha hW hU (hi τ hτ) v w

theorem linear_at_curve (hG : IsMetricOn G V) (hV : U₁ ⊆ V)
    (he : EqOn B (christoffel G) U₁) (hB : Continuous B)
    (hdim : finrank ℝ E = finrank ℝ Target) {γ : ℝ → M}
    (hg : SmoothMetric I g) (hatlas : HasChartExtensions I I (id : M → M))
    (hu : u < s) (hr : r ∈ Icc u s)
    (hγ : ContinuousWithinAt γ (Icc u s) r)
    {w : TangentSpace I (γ r)}
    (hd : HasDerivWithinAt (extChartAt I (γ r) ∘ γ) (chartD I (γ r) (γ r) w) (Icc u s) r)
    (hZ : SmoothAt I Z (γ r)) (hi : ∀ τ ∈ Ioo u s, IsometryAt I g G U₁ Z (γ τ)) :
    LinearAt hg γ (Z ∘ γ) (fun τ => mvfderiv I Z (γ τ)) B
      (mvfderiv I Z (γ r) w) (Icc u s) r := by
  intro W hW
  let a := γ r
  let y := extChartAt I a a
  let v := chartD I a a w
  have ha := mem_extChartAt_source (I := I) a
  obtain ⟨φ,O,D⟩ := hZ
  obtain ⟨K,U,H'⟩ := hg.local_extension a a ha
  have hW' := ((hW _ ha).differentiableWithinAt (by simp)).hasDerivWithinAt
  have hφ := (D.smooth.fderiv_of_isOpen D.isOpen (m := ∞) (by simp)).contDiffAt
    (D.isOpen.mem_nhds D.mem)
  have hc : HasDerivWithinAt (fun τ => fderiv ℝ φ (extChartAt I a (γ τ)))
      (fderiv ℝ (fderiv ℝ φ) y v) (Icc u s) r :=
    (hφ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivWithinAt r hd
  have hder := hc.clm_apply hW'
  have heq : (fun τ => mvfderiv I Z (γ τ) (W τ)) =ᶠ[𝓝[Icc u s] r]
      fun τ => fderiv ℝ φ (extChartAt I a (γ τ)) (Temporal.alongCoords I a γ W τ) := by
    filter_upwards [hγ.eventually (extChartAt_source_mem_nhds' ha),
      hd.continuousWithinAt.eventually (D.isOpen.mem_nhds D.mem)] with τ hτ ho
    exact (chart_deriv D hτ ho (W τ)).symm
  have h := hder.congr_of_eventuallyEq_of_mem heq hr
  have hmap := map_closed hG hV he hB hdim hu hr hγ hi D H' v (Temporal.alongCoords I a γ W r)
  have hcov := Temporal.alongD_chart hg hatlas H' hr (uniqueDiffOn_Icc hu _ hr) hγ hd hW'
  convert h using 1 <;> try rfl
  change mvfderiv I Z a (Temporal.alongD hg γ W (Icc u s) r) -
    B (Z a) (mvfderiv I Z a w) (mvfderiv I Z a (W r)) = _
  rw [← chart_deriv D ha D.mem,← chart_deriv D ha D.mem w,← chart_deriv D ha D.mem (W r),
    hcov,map_add,hmap,chart_value D ha D.mem]
  unfold Temporal.alongCoords
  abel

end Curvature.Registration.Identification
