import Curvature.Bel.Boundary.Basic
import Curvature.Fourier.HyperplaneTrace.Slices
import Curvature.Harmonic.RestrictedMetric
import Curvature.Optical.ShortNull.Slab.Section

/-!
# The interior of a short null slab as a null hypersurface

For `st:short-null:setting` (2). The null normal is smooth along the chart up to the caps.
Away from the caps the transported chart realizes the hypersurface as an embedded open subset
of `ℝ³`, with the tangent hyperplane `L^⊥`, as needed for the null measure of `st:bel:boundary`.
-/

open Filter Set Manifold Module TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ShortNull
open Heat.Plane (X)

/-- The open strip, which is the closed strip without the caps. -/
abbrev Core (t₀ t₁ : ℝ) : Set (ℝ × X) := Ioo t₀ t₁ ×ˢ univ

theorem core_open {t₀ t₁ : ℝ} : IsOpen (Core t₀ t₁) := isOpen_Ioo.prod isOpen_univ

theorem core_subset {t₀ t₁ : ℝ} : Core t₀ t₁ ⊆ Strip t₀ t₁ :=
  prod_mono Ioo_subset_Icc_self subset_rfl

namespace Slab

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
    {t₀ t₁ C : ℝ} (S : Slab I g t t₀ t₁ C) {z : ℝ × X}

local notation "𝓒" => 𝓘(ℝ,ℝ × X)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "𝓥" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 3))
local notation "D" => Strip t₀ t₁

/-- The null normal is smooth along the chart up to the caps, in every ambient chart. -/
theorem normal_smooth (hz : z ∈ D) {a : M} (ha : S.Ψ z ∈ (extChartAt I a).source) :
    ContDiffWithinAt ℝ ∞ (fun y => chartD I a (S.Ψ y) (S.L (S.Ψ y))) D z := by
  have hp : ContDiffWithinAt ℝ ∞ (extChartAt I a ∘ S.Ψ) D z := (S.extension z hz a ha).regular hz
  have hd : ContDiffWithinAt ℝ ∞
      (fun y => fderivWithin ℝ (extChartAt I a ∘ S.Ψ) D y ((1,0) : ℝ × X)) D z :=
    (hp.fderivWithin_right S.unique (m := ∞) (by simp) hz).clm_apply contDiffWithinAt_const
  refine (((S.lapse_smooth z hz).inv (S.lapse_pos _).ne').smul hd).congr_of_eventuallyEq_of_mem
    ?_ hz
  filter_upwards [self_mem_nhdsWithin,
    (S.smooth.continuousOn z hz).eventually (extChartAt_source_mem_nhds' ha)] with y hy hm
  have he : fderivWithin ℝ (extChartAt I a ∘ S.Ψ) D y =
      (chartD I a (S.Ψ y)).comp (S.push y) := by
    rw [← mfderivWithin_eq_fderivWithin]
    exact mfderiv_comp_mfderivWithin y
      (mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I]))
      ((S.smooth y hy).mdifferentiableWithinAt (by simp)) (S.unique y hy).uniqueMDiffWithinAt
  change _ = (lapse I g t (S.Ψ y))⁻¹ • fderivWithin ℝ (extChartAt I a ∘ S.Ψ) D y (1,0)
  rw [he]
  change _ = (lapse I g t (S.Ψ y))⁻¹ • chartD I a (S.Ψ y) (S.push y (1,0))
  rw [S.push_axis hy,map_smul,inv_smul_smul₀ (S.lapse_pos _).ne']

/-- A continuous map into the hypersurface lifts to the strip. -/
theorem exists_strip_lift {Q : Type*} [TopologicalSpace Q] {j : Q → M} (hj : Continuous j)
    (hr : ∀ q, j q ∈ S.carrier) :
    ∃ θ : Q → ℝ × X, Continuous θ ∧ (∀ q, θ q ∈ D) ∧ ∀ q, S.Ψ (θ q) = j q := by
  choose θ h₁ h₂ using fun q => S.exists_chart (hr q)
  let f : Q → D := fun q => ⟨θ q,h₁ q⟩
  have hf : Continuous f := S.embedding.continuous_iff.mpr (by
    have : (Strip t₀ t₁).restrict S.Ψ ∘ f = j := funext h₂
    rwa [this])
  exact ⟨θ,continuous_subtype_val.comp hf,h₁,h₂⟩

/-- The null normal is continuous along every realization of a part of the hypersurface. -/
theorem normal_continuous {Q : Type*} [TopologicalSpace Q] {j : Q → M} (hj : Continuous j)
    (hr : ∀ q, j q ∈ S.carrier) :
    Bel.Boundary.ContinuousAlong I j (fun q => S.L (j q)) := by
  obtain ⟨θ,hc,h₁,h₂⟩ := S.exists_strip_lift hj hr
  obtain rfl : (fun q => S.Ψ (θ q)) = j := funext h₂
  intro a q hq
  have h := (S.normal_smooth (h₁ q) hq).continuousWithinAt
  exact (h.tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hc.continuousAt,.of_forall h₁⟩)).mono_left nhdsWithin_le_nhds

theorem core_smooth (hz : z ∈ Core t₀ t₁) : ContMDiffAt 𝓒 I ∞ S.Ψ z :=
  S.smooth.contMDiffAt (mem_of_superset (core_open.mem_nhds hz) core_subset)

theorem core_deriv (hz : z ∈ Core t₀ t₁) : mfderiv 𝓒 I S.Ψ z = S.push z :=
  (mfderivWithin_of_mem_nhds (mem_of_superset (core_open.mem_nhds hz) core_subset)).symm

/-- The open strip as an open subset of `ℝ³`. -/
def coreOpens (t₀ t₁ : ℝ) : Opens E₃ :=
  ⟨(prependTime 2).symm ⁻¹' Core t₀ t₁,core_open.preimage (prependTime 2).symm.continuous⟩

/-- The realization of the interior of the hypersurface by its chart. -/
def realize (x : coreOpens t₀ t₁) : M := S.Ψ ((prependTime 2).symm (x : E₃))

theorem realize_embedding : Topology.IsEmbedding S.realize := by
  have hc : Topology.IsEmbedding (fun x : coreOpens t₀ t₁ => (prependTime 2).symm (x : E₃)) :=
    (prependTime 2).symm.toHomeomorph.isEmbedding.comp Topology.IsEmbedding.subtypeVal
  exact S.embedding.comp (hc.codRestrict D fun x => core_subset x.2)

theorem realize_range : range S.realize = S.Ψ '' Core t₀ t₁ := by
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,x.2,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    refine ⟨⟨prependTime 2 z,?_⟩,congrArg S.Ψ ((prependTime 2).symm_apply_apply z)⟩
    change (prependTime 2).symm (prependTime 2 z) ∈ Core t₀ t₁
    rwa [ContinuousLinearEquiv.symm_apply_apply]

theorem realize_smooth : ContMDiff 𝓥 I ∞ S.realize := fun x =>
  (S.core_smooth x.2).comp x (((prependTime 2).symm.contDiff.contMDiff (x : E₃)).comp x
    (contMDiff_subtype_val x))

theorem realize_deriv (x : coreOpens t₀ t₁) (v : E₃) : mfderiv 𝓥 I S.realize x v =
    S.push ((prependTime 2).symm (x : E₃)) ((prependTime 2).symm v) := by
  have h₁ := Harmonic.inclusion_derivative (coreOpens t₀ t₁) x
  have h₂ : mfderiv 𝓥 𝓒 (prependTime 2).symm (x : E₃) =
      ((prependTime 2).symm : E₃ →L[ℝ] ℝ × X) := by
    rw [mfderiv_eq_fderiv]
    exact (prependTime 2).symm.fderiv
  have hs := (contMDiff_subtype_val («I» := 𝓥) (U := coreOpens t₀ t₁) (n := ∞) x).mdifferentiableAt
    (by simp)
  have ht := ((prependTime 2).symm.contDiff.contMDiff (x : E₃)).mdifferentiableAt
    (one_ne_zero (α := WithTop ℕ∞))
  have hc := mfderiv_comp x ((S.core_smooth x.2).mdifferentiableAt (by simp)) (ht.comp x hs)
  have hd := mfderiv_comp x ht hs
  rw [hd,h₁,h₂] at hc
  refine (DFunLike.congr_fun hc v).trans ?_
  exact DFunLike.congr_fun (S.core_deriv x.2) ((prependTime 2).symm v)

/-- The interior of the hypersurface with its null normal, in the form of `st:bel:boundary`. -/
theorem realize_surface :
    Bel.Boundary.Surface 𝓥 I g S.realize (fun x => S.L (S.realize x)) where
  dim := S.ambient.dim
  lorentz := S.ambient.metric
  smooth := S.realize_smooth
  immersion x u v h := by
    rw [S.realize_deriv,S.realize_deriv] at h
    exact (prependTime 2).symm.injective (S.immersion (core_subset x.2) h)
  tangent x := by
    have hz : (prependTime 2).symm (x : E₃) ∈ D := core_subset x.2
    refine Eq.trans ?_ (S.tangent hz)
    ext w
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨(prependTime 2).symm v,(S.realize_deriv x v).symm⟩
    · rintro ⟨v,rfl⟩
      refine ⟨prependTime 2 v,(S.realize_deriv x _).trans ?_⟩
      rw [ContinuousLinearEquiv.symm_apply_apply]
      rfl
  continuous := S.normal_continuous S.realize_smooth.continuous
    fun x => S.mem (core_subset x.2)

/-- The unit normal T of the leaves is a normalized transversal. -/
theorem time_normalized {Q : Type*} [TopologicalSpace Q] {j : Q → M} (hj : Continuous j)
    (hr : ∀ q, j q ∈ S.carrier) :
    Bel.Boundary.Normalized g (fun q => S.L (j q)) (fun q => normal I g t (j q)) where
  continuous a q hq := by
    obtain ⟨F,U,hF⟩ := S.ambient.smooth_normal (j q) a hq
    have hc : ContinuousAt (fun p => extChartAt I a (j p)) q :=
      (continuousAt_extChartAt' hq).comp hj.continuousAt
    have hd : ContinuousAt (F ∘ fun p => extChartAt I a (j p)) q :=
      ContinuousAt.comp (hF.smooth.continuousOn.continuousAt (hF.isOpen.mem_nhds hF.mem)) hc
    refine hd.continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ hq
    filter_upwards [self_mem_nhdsWithin,
      hc.continuousWithinAt.eventually (hF.isOpen.mem_nhds hF.mem)] with p hp hU
    exact (hF.eval hp hU).symm
  pairing q := S.normalized (hr q)

end Slab
end Curvature.Optical.ShortNull
