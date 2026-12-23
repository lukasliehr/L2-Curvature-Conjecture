import Curvature.Optical.NormalData.Basic
import Curvature.Optical.PhaseSlab.Calculus.Regular
import Curvature.Optical.Slab.Product
import Curvature.Restart.Completed.Annular.Integral

/-!
# Phase integrals on a normal product

For `st:zp-s147:errors` and `st:fm147-1:classical-moment`. The phase and the amplitude are jointly
smooth on `J × Σ × 𝕊²` by local extension through the caps. Near a point of a product chart one
smooth function extends them for all angles, since the sphere is compact. The integral over the
frequencies is therefore of class `C^m` up to the caps under one moment of order `m`, and its
derivatives in the chart are the integrals of the derivatives of the integrand.
-/

open Filter Manifold MeasureTheory Metric Set IsManifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology
noncomputable section

namespace Curvature.Aggregation.AssembledError

open Angular (ChartPlane Sphere)
open Initial.Differentiate (unit)
open Optical.Slab (Germ SmoothParam coord side)
open Optical.SlabCalculus (Regular derivative_extension first region region_unique second)
open Restart.Completed.Annular (Dominated integrand integrand_dominated lower_moments
  phaseIntegral waveIntegral waveIntegral_eq)
open Sobolev (Domain)

section Glue

variable {E F G K A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] [TopologicalSpace K] {J : ModelWithCorners ℝ G K} [TopologicalSpace A]
    [ChartedSpace K A] [IsManifold J ∞ A] [CompactSpace A] [T2Space A]

/-- A function on `S × A` with a smooth extension near `(c,θ)` for every θ in the compact manifold
A has one smooth extension near c for all θ. -/
theorem exists_extension_on {S : Set E} {u : E × A → F} {c : E}
    (h : ∀ θ : A, ∃ (N : Set (E × A)) (V : E × A → F), IsOpen N ∧ (c,θ) ∈ N ∧
      ContMDiffOn (𝓘(ℝ,E).prod J) 𝓘(ℝ,F) ∞ V N ∧ ∀ w ∈ N, w.1 ∈ S → V w = u w) :
    ∃ r > 0, ∃ V : E × A → F, ContMDiff (𝓘(ℝ,E).prod J) 𝓘(ℝ,F) ∞ V ∧
      ∀ z ∈ S, z ∈ closedBall c r → ∀ θ, V (z,θ) = u (z,θ) := by
  choose N V hN hc hV he using h
  have hU : IsOpen (⋃ θ, N θ) := isOpen_iUnion hN
  obtain ⟨O,B,hO,-,hcO,hB,hOB⟩ := generalized_tube_lemma (isCompact_singleton (x := c))
    (isCompact_univ (X := A)) hU (by
      rintro ⟨x,θ⟩ ⟨rfl,-⟩
      exact mem_iUnion.mpr ⟨θ,hc θ⟩)
  obtain ⟨r,hr,hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hO.mem_nhds (hcO (mem_singleton c)))
  let T (w : E × A) : Set F := {v | w.1 ∈ S → w.1 ∈ closedBall c r → v = u w}
  have hT (w : E × A) : Convex ℝ (T w) := by
    intro v hv v' hv' s s' _ _ h hw hb
    rw [hv hw hb,hv' hw hb,← add_smul,h,one_smul]
  have hl (w : E × A) : ∃ U ∈ 𝓝 w, ∃ g : E × A → F,
      ContMDiffOn (𝓘(ℝ,E).prod J) 𝓘(ℝ,F) (⊤ : ℕ∞) g U ∧ ∀ y ∈ U, g y ∈ T y := by
    by_cases hw : w.1 ∈ closedBall c r
    · obtain ⟨θ,hθ⟩ := mem_iUnion.mp (hOB (mk_mem_prod (hrO hw) (hB (mem_univ w.2))))
      exact ⟨N θ,(hN θ).mem_nhds hθ,V θ,hV θ,fun y hy hS _ => he θ y hy hS⟩
    · exact ⟨Prod.fst ⁻¹' (closedBall c r)ᶜ,
        (isClosed_closedBall.isOpen_compl.preimage continuous_fst).mem_nhds hw,fun _ => 0,
        contMDiffOn_const,fun y hy _ hb => (hy hb).elim⟩
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (𝓘(ℝ,E).prod J) hT hl
  exact ⟨r,hr,g,g.contMDiff,fun z hz hb θ => hg (z,θ) hz hb⟩

end Glue

section Slab

variable {J : Time.Domain} {E M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {χ : OpenPartialHomeomorph M E} {z : ℝ × E}

/-- A function of `(t,x,ω)` as a function of the event `(t,x)` and the angle ω. -/
def joined {V : Type*} (u : ℝ × M × Sphere → V) (q : (ℝ × M) × Sphere) : V := u (q.1.1,q.1.2,q.2)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Near a point of a product chart one smooth function extends a jointly smooth function through
the caps, for all angles. -/
theorem slab_extension {u : ℝ × M × Sphere → F}
    (hu : SmoothParam (E × ChartPlane) J.carrier u) (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hz : z ∈ region J χ) :
    ∃ r > 0, ∃ V : (ℝ × E) × Sphere → F, ContMDiff (𝓘(ℝ,ℝ × E).prod (𝓡 2)) 𝓘(ℝ,F) ∞ V ∧
      ∀ w ∈ region J χ, w ∈ closedBall z r → ∀ θ, V (w,θ) = u (w.1,χ.symm w.2,θ) := by
  refine exists_extension_on (S := region J χ)
    (u := fun q : (ℝ × E) × Sphere => u (q.1.1,χ.symm q.1.2,q.2)) fun θ => ?_
  let ξ := chartAt ChartPlane θ
  have hξ : ξ ∈ maximalAtlas 𝓘(ℝ,ChartPlane) ∞ Sphere := chart_mem_maximalAtlas θ
  have h := Optical.Slab.product_iff.mp hu χ hχ ξ hξ z.1 hz.1 (χ.symm z.2) (χ.map_target hz.2) θ
    (mem_chart_source _ θ)
  rw [χ.right_inv hz.2] at h
  obtain ⟨U,g,hU,hzU,hg,he⟩ := h.open_extension
  let k : (ℝ × E) × Sphere → ℝ × E × ChartPlane := fun w => (w.1.1,w.1.2,ξ w.2)
  let s : Set ((ℝ × E) × Sphere) := univ ×ˢ ξ.source
  have hs : IsOpen s := isOpen_univ.prod ξ.open_source
  have hk : ContMDiffOn (𝓘(ℝ,ℝ × E).prod (𝓡 2)) 𝓘(ℝ,ℝ × E × ChartPlane) ∞ k s := by
    have h₁ : ContMDiffOn (𝓘(ℝ,ℝ × E).prod (𝓡 2)) 𝓘(ℝ,ℝ × E) ∞
        (fun w : (ℝ × E) × Sphere => w.1) s := contMDiffOn_fst
    have h₂ : ContMDiffOn (𝓘(ℝ,ℝ × E).prod (𝓡 2)) 𝓘(ℝ,ChartPlane) ∞
        (fun w : (ℝ × E) × Sphere => ξ w.2) s :=
      (contMDiffOn_of_mem_maximalAtlas hξ).comp contMDiffOn_snd fun w hw => hw.2
    exact (contDiff_fst.contMDiff.comp_contMDiffOn h₁).prodMk_space
      ((contDiff_snd.contMDiff.comp_contMDiffOn h₁).prodMk_space h₂)
  refine ⟨s ∩ k ⁻¹' U,fun w => g (k w),hk.continuousOn.isOpen_inter_preimage hs hU,
    ⟨⟨mem_univ _,mem_chart_source _ θ⟩,hzU⟩,
    hg.contMDiffOn.comp (hk.mono inter_subset_left) fun w hw => hw.2,fun w hw hr => ?_⟩
  refine (he (x := k w) ⟨⟨hr.1,mem_univ _⟩,hw.2⟩).trans ?_
  change u (w.1.1,χ.symm w.1.2,ξ.symm (ξ w.2)) = _
  rw [ξ.left_inv hw.1.2]

section Integral

variable {u : ℝ × M × Sphere → ℝ} {a : ℝ × M × Sphere → ℂ} {g : Domain 3 → ℂ}
    (hu : SmoothParam (E × ChartPlane) J.carrier u) (ha : SmoothParam (E × ChartPlane) J.carrier a)
include hu ha

/-- Near a point of a product chart a dominated family on an open set represents the integrand. -/
theorem exists_slab_model {m : ℕ∞}
    (hg : ∀ j : ℕ, (j:ℕ∞) ≤ m → Integrable (fun ξ => (1 + ‖ξ‖) ^ j • g ξ) volume)
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hz : z ∈ region J χ) :
    ∃ (O : Set (ℝ × E)) (G : ℝ × E → Domain 3 → ℂ), IsOpen O ∧ z ∈ O ∧ Dominated volume O m G ∧
      ∀ w ∈ region J χ ∩ O, ∀ ξ,
        G w ξ = integrand (joined u) (joined a) g (w.1,χ.symm w.2) ξ := by
  obtain ⟨r,hr,V,hV,he⟩ := slab_extension hu hχ hz
  obtain ⟨s,hs,A,hA,he'⟩ := slab_extension ha hχ hz
  haveI := FiniteDimensional.proper ℝ (ℝ × E)
  refine ⟨ball z (min r s),integrand V A g,isOpen_ball,mem_ball_self (lt_min hr hs),
    integrand_dominated hV hA (isCompact_closedBall z (min r s)) ball_subset_closedBall hg,
    fun w hw ξ => ?_⟩
  have h₁ := he w hw.1 (ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hw.2)) (unit ξ)
  have h₂ := he' w hw.1 (ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hw.2))
    (unit ξ)
  rw [integrand,integrand,h₁,h₂]
  rfl

/-- With all moments the phase integral is smooth by local extension through the caps. -/
theorem phaseIntegral_param (hg : ∀ j : ℕ, Integrable (fun ξ => (1 + ‖ξ‖) ^ j • g ξ) volume) :
    SmoothParam E J.carrier (phaseIntegral (joined u) (joined a) g) := by
  intro χ hχ t ht x hx
  obtain ⟨O,G,hO,hz,hG,he⟩ := exists_slab_model hu ha (m := ⊤) (fun j _ => hg j) hχ
    (z := (t,χ x)) ⟨ht,χ.map_source hx⟩
  refine Optical.Slab.germ_iff.mpr ⟨O ∩ univ ×ˢ χ.target,fun w => ∫ ξ, G w ξ,
    hO.inter (isOpen_univ.prod χ.open_target),⟨hz,mem_univ _,χ.map_source hx⟩,
    (hG.contDiffOn hO).mono inter_subset_left,fun w hw => ?_⟩
  exact integral_congr_ae (.of_forall fun ξ => he w ⟨⟨hw.1.1,hw.2.2.2⟩,hw.2.1⟩ ξ)

variable {m : ℕ} (hg : Integrable (fun ξ => (1 + ‖ξ‖) ^ m • g ξ) volume)
include hg

/-- With one moment of order m the phase integral is of class `C^m` up to the caps, and its
derivatives in a product chart are the integrals of the derivatives. -/
theorem phaseIntegral_jet : Regular E J m (phaseIntegral (joined u) (joined a) g) ∧
    ∀ χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M, ∀ z ∈ region J χ, ∀ j ≤ m,
      Integrable (fun ξ => iteratedFDerivWithin ℝ j
        (coord χ fun p => integrand (joined u) (joined a) g p ξ) (region J χ) z) volume ∧
      iteratedFDerivWithin ℝ j (coord χ (phaseIntegral (joined u) (joined a) g)) (region J χ) z =
        ∫ ξ, iteratedFDerivWithin ℝ j
          (coord χ fun p => integrand (joined u) (joined a) g p ξ) (region J χ) z := by
  refine ⟨fun χ hχ z hz => ?_,fun χ hχ z hz j hj => ?_⟩
  · obtain ⟨O,G,hO,hzO,hG,he⟩ := exists_slab_model hu ha (m := m) (lower_moments hg) hχ hz
    have h := ((hG.contDiffOn hO).contDiffAt (hO.mem_nhds hzO)).contDiffWithinAt (s := region J χ)
    refine h.congr_of_eventuallyEq ?_ (integral_congr_ae (.of_forall fun ξ =>
      (he z ⟨hz,hzO⟩ ξ).symm))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hzO)] with w hw hw'
    exact integral_congr_ae (.of_forall fun ξ => (he w ⟨hw,hw'⟩ ξ).symm)
  · obtain ⟨O,G,hO,hzO,hG,he⟩ := exists_slab_model hu ha (m := m) (lower_moments hg) hχ hz
    have hj' : (j:ℕ∞) ≤ (m:ℕ∞) := by exact_mod_cast hj
    have hi : (fun ξ => iteratedFDerivWithin ℝ j
        (coord χ fun p => integrand (joined u) (joined a) g p ξ) (region J χ) z) =ᵐ[volume]
          fun ξ => iteratedFDeriv ℝ j (fun w => G w ξ) z :=
      hG.smooth.mono fun ξ hξ => derivative_extension hO hξ (fun w hw => he w hw ξ) ⟨hz,hzO⟩ hj
    refine ⟨(hG.integrable hj' hzO).congr hi.symm,?_⟩
    rw [integral_congr_ae hi,← hG.iteratedFDeriv_integral hO hj' hzO]
    exact derivative_extension hO (hG.contDiffOn hO)
      (fun w hw => integral_congr_ae (.of_forall fun ξ => he w hw ξ)) ⟨hz,hzO⟩ hj

end Integral
end Slab
end Curvature.Aggregation.AssembledError
