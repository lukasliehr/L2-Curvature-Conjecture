import Curvature.Registration.Crossing.Common.Basic

/-!
# Width of the two-sided layer around a positive cut

For `sc:registration:crossing-cap`, choose the new width after the
neighbourhood and the lower comparison width are fixed. Use the same
radius function on both sides.
-/

open Filter Metric Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.CommonInverse
open Harmonic (X)
open Temporal (Model)

def layer (b d : ℝ) (R : ℝ → ℝ) : Set Model :=
  {z | |z.1-b| < d ∧ ‖z.2‖ < R z.1}

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {t : M → ℝ} {Y : M → Einstein.X}
    {U₁ : Set Einstein.X} {R₀ Cb b T d δ : ℝ} {R : ℝ → ℝ}
    {ψ : Model → M} {ψb : X → M} {W : Set M} {e : OpenPartialHomeomorph M Model}

theorem layer_open (b d : ℝ) (hr : Continuous R) : IsOpen (layer b d R) :=
  (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
    (isOpen_lt continuous_snd.norm (hr.comp continuous_fst))

theorem layer_lower (hd : 0 < d) {z : Model}
    (hz : z ∈ graphDomain (b-d) T R) (ht : z.1 ≤ b) : z ∈ layer b d R :=
  ⟨abs_lt.mpr ⟨by linarith [hz.1.1],by linarith⟩,hz.2⟩

theorem layer_radius (hR : Radius R₀ Cb b T) (hb : 0 < b) (hδ : 0 < δ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ δ ∧ d < b ∧ Radius R₀ Cb (b-d) T := by
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp
    (hR.continuous.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hR.positive))
  let d := min δ (min r (b/2))
  have hd : 0 < d := lt_min hδ (lt_min hr (by linarith))
  have hd' : d ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hd'' : d ≤ b/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨d,hd,min_le_left _ _,by linarith,hR.initial,hR.speed,
    ⟨by linarith,by linarith [hR.lower.2]⟩,hr' ?_⟩
  rw [mem_closedBall,Real.dist_eq,abs_le]
  constructor <;> linarith

theorem width (h : CommonInverse I t Y U₁ b T (radius R₀ Cb T) ψ ψb W e)
    (hR : Radius R₀ Cb b T) (hb : 0 < b) (hδ : 0 < δ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ δ ∧ d < b ∧ Radius R₀ Cb (b-d) T ∧
      layer b d (radius R₀ Cb T) ⊆ e.target ∧
      ∀ z ∈ layer b d (radius R₀ Cb T), b < z.1 →
        z ∈ graphDomain b T (radius R₀ Cb T) ∧ e.symm z = ψ z := by
  obtain ⟨r,hr,hr'⟩ := h.box hR.continuous.continuousAt hR.positive
  obtain ⟨ε,hε,hε',hu⟩ := h.upper
  obtain ⟨d,hd,hmin,hdb,hR'⟩ := layer_radius hR hb (lt_min hδ (lt_min hr hε))
  obtain ⟨hdδ,hmin'⟩ := le_min_iff.mp hmin
  obtain ⟨hdr,hdε⟩ := le_min_iff.mp hmin'
  refine ⟨d,hd,hdδ,hdb,hR',fun z hz =>
    hr' z (hz.1.le.trans hdr) (hz.2.le.trans (le_max_right _ _)),?_⟩
  intro z hz hzb
  have ht : z.1 < b + ε := by linarith [(abs_lt.mp hz.1).2]
  exact ⟨⟨⟨hzb,(ht.trans hε').le⟩,hz.2⟩,(hu z ⟨hzb,ht⟩ hz.2).2⟩

end Curvature.Registration.CommonInverse
