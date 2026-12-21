import Curvature.Green.Capacity.Chain.Connected
import Curvature.Green.Capacity.Chain.Patch

/-!
# Relatively compact chart cubes and connected chains

For `st:green:core-capacity`, choose the local comparison by
maximizing and minimizing the metric on a compact cube times the
unit sphere. For any compact set and any selected first point
there is a finite connected chain covering the compact set.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal Topology ContDiff Manifold Real
noncomputable section

namespace Curvature.Green.Capacity
open Harmonic (X volumeMeasure)
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    {g : BilinearField I M} {ι : Type*}

structure Chain (g : BilinearField I M) (ι : Type*) where
  patch : ι → Patch g
  first : ι
  connected : Joined (fun i => (patch i).region) first univ

namespace Chain
variable (P : Chain g ι)

def region := ⋃ i, (P.patch i).region

theorem sub (i : ι) : (P.patch i).region ⊆ P.region := subset_iUnion (fun j => (P.patch j).region) i

theorem isOpen : IsOpen P.region := isOpen_iUnion fun i => (P.patch i).isOpen

theorem nonempty : P.region.Nonempty := (P.patch P.first).nonempty.mono (P.sub _)

end Chain

variable [IsManifold I ∞ M] (hg : IsRiemannian I g)

include hg

theorem compact_comparison {χ : OpenPartialHomeomorph M X} (ha : χ ∈ maximalAtlas I ∞ M)
    {K : Set X} (hk : IsCompact K) (hn : K.Nonempty) (hs : K ⊆ χ.target) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ x ∈ K, ∀ v, Λ⁻¹ * ‖v‖^2 ≤ Atlas.coefficients χ g x v v ∧
      Atlas.coefficients χ g x v v ≤ Λ * ‖v‖^2 := by
  let G := Atlas.coefficients χ g
  let S := K ×ˢ sphere (0:X) 1
  let F (z : X × X) := G z.1 z.2 z.2
  have hc : ContinuousOn F S :=
    ((((hg.chart_metric ha).smooth.continuousOn).comp continuous_fst.continuousOn
      (fun _ hz => hs hz.1)).clm_apply continuous_snd.continuousOn).clm_apply
        continuous_snd.continuousOn
  have hp (z) (hz : z ∈ S) : 0 < F z := by
    have hv : z.2 ≠ 0 := norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hz.2).trans_ne one_ne_zero)
    obtain ⟨p,hp,hx⟩ := χ.surjOn (hs hz.1)
    change 0 < Atlas.coefficients χ g z.1 z.2 z.2
    rw [← hx,Atlas.coefficients_apply ha hp]
    exact hg.positive _ _ ((map_ne_zero_iff _ (Atlas.differential ha hp).symm.injective).mpr hv)
  have hcpt := hk.prod (isCompact_sphere (0:X) 1)
  have hne : S.Nonempty := hn.prod ⟨Sobolev.axis 0,mem_sphere_zero_iff_norm.mpr
    (Sobolev.norm_axis _)⟩
  obtain ⟨u,hu,h₁⟩ := hcpt.exists_isMinOn hne hc
  obtain ⟨w,_,h₂⟩ := hcpt.exists_isMaxOn hne hc
  let Λ := max 1 (max (F u)⁻¹ (F w))
  have hl : 1 ≤ Λ := le_max_left _ _
  have hh : Λ⁻¹ ≤ F u :=
    (inv_le_comm₀ (zero_lt_one.trans_le hl) (hp u hu)).mpr
      ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨Λ,hl,fun x hx v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  let e := ‖v‖⁻¹ • v
  have he : (x,e) ∈ S := ⟨hx,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hv)⟩
  have heq : Atlas.coefficients χ g x v v = F (x,e) * ‖v‖^2 := by
    have ha : ‖v‖ • e = v := smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v
    conv_lhs => rw [← ha]
    rw [map_smul (Atlas.coefficients χ g x),smul_apply,map_smul,smul_eq_mul,smul_eq_mul]
    change ‖v‖ * (‖v‖ * F (x,e)) = _
    ring
  rw [heq]
  exact ⟨mul_le_mul_of_nonneg_right (hh.trans (h₁ he)) (sq_nonneg _),
    mul_le_mul_of_nonneg_right ((h₂ he).trans ((le_max_right _ _).trans (le_max_right _ _)))
      (sq_nonneg _)⟩

theorem patch_inside {O : Set M} (ho : IsOpen O) {p : M} (hp : p ∈ O) :
    ∃ P : Patch g, p ∈ P.region ∧ P.cap ⊆ O := by
  let χ := chartAt X p
  have hχ : χ ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas p
  have hs : p ∈ χ.source := mem_chart_source _ _
  have hx : χ p ∈ χ.target ∩ χ.symm ⁻¹' O := ⟨χ.map_source hs,by rw [mem_preimage,χ.left_inv hs]; exact hp⟩
  obtain ⟨Q,hQ,hsub⟩ := Cube.exists_inside (χ.isOpen_inter_preimage_symm ho) hx
  have ht := hsub.trans inter_subset_left
  obtain ⟨Λ,hΛ,hc⟩ := compact_comparison hg hχ Q.compact (Q.nonempty.mono Q.subset) ht
  exact ⟨⟨χ,hχ,Q,ht,Λ,hΛ,hc⟩,⟨χ p,hQ,χ.left_inv hs⟩,
    image_subset_iff.mpr fun _ h => (hsub h).2⟩

variable [ConnectedSpace M]

theorem chain_cover {K : Set M} (hk : IsCompact K) :
    ∃ s : Finset M, ∃ P : Chain g s, K ⊆ P.region := by
  choose Q hQ _ using fun p => patch_inside hg isOpen_univ (mem_univ p)
  obtain ⟨r⟩ := (inferInstance : Nonempty M)
  obtain ⟨s,h,hc⟩ := Joined.finite_cover (fun p => (Q p).region) r
    (fun p => (Q p).isOpen) (fun p => (Q p).nonempty) (fun p => ⟨p,hQ p⟩) hk
  refine ⟨s,⟨fun i => Q i.val,⟨r,h.root⟩,h.subtype⟩,?_⟩
  intro x hx
  obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (hc hx)
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,hu⟩

end Curvature.Green.Capacity
