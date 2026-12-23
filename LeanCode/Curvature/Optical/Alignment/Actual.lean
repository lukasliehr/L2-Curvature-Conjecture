import Curvature.Optical.Alignment.Dispersive
import Curvature.Optical.Alignment.Gradients
import Curvature.Optical.Alignment.TimeCut

/-!
# Uniform alignment and angular Besov bounds on translated patches

Theorem `st:a16-alignment:actual`. One constant C, chosen after the profiles, `K` and `Λ`, bounds
the cut shear `ϑ_mC_v` and the cut section differentials `ϑ_md_P[g(W,E_i)]` of every alignment
datum in `𝓑⁰ = 𝒫_∞`, gives one isometry at every point, and yields (D1)-(D5) at `1/800` with
alignment at `1/2400` once `η ≤ (4800C)⁻²`. For `S > 0` all conclusions hold on every subinterval
with the inherited labels and cutoffs, and the leaf norms are bounded at every single time. The
conclusions are stated for a background with label charts and planar settings on its graph faces.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt)
open AngularCutoff.Translated (graphCutoff)
open Dispersive (Aligned)
open Dispersive.Rays (TransportedDatum)
open Heat (Profiles)
open Optical.NormalData (Sign)
open PhaseSlab.SliceTangent (form)
open Planar.Bands (Pq)
open Sharp.Frame (SlabField)
open Strategy.Provisional

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {K K₀ Λ S η : ℝ}

/-- The norm `𝓑⁰ = 𝒫_∞` of a field on a face is at most M on the whole interval and on every
subinterval in the same labels, and its leaf norm is at most M at every single time. -/
structure FaceSetting.BesovBound {T : TransportedDatum S} {σ : Sign} {θ : Sphere}
    {C : FaceChart T σ θ} {c : ℝ} (Q : FaceSetting C c K) (p : Profiles) {k : ℕ}
    (F : SlabField 0 k) (M : ℝ) : Prop where
  full : Pq p ⊤ (Q.A.toSlab Q.coordinates.density) F ≤ ENNReal.ofReal M
  intervals : ∀ J ⊆ Icc 0 S, J.OrdConnected →
    blocksOn p ⊤ (Q.A.toSlab Q.coordinates.density) J F ≤ ENNReal.ofReal M
  times : ∀ (t : ℝ) (ht : t ∈ Icc 0 S),
    leafBesov p (Q.A.leaf t ht) (fun y => F (t,y)) ≤ ENNReal.ofReal M

namespace Background
variable (B : Background Λ S) (L : LabelCharts B.uniform) (K : ℝ) (σ : Sign) (θ : Sphere) (c : ℝ)
  (x₀ : Space) (m : ℕ) (v : planeAt θ)

/-- The translated cutoff `ϑ_m` with center `x₀` on the face `v_σ = c`, in the graph labels, for
the graph constant K and the metric bound Λ. -/
def patch : R₂ → ℝ :=
  graphCutoff (L.plane σ θ).repr.symm (fun y => ⟪θ.val,L.graph σ θ 0 (c,y)⟫) x₀ K Λ m

/-- The cut field `ϑ_mC_v` on the face, for `C_v = Π(d_ωχ[v])Π`. -/
def patchShear : SlabField 0 2 := fun z =>
  B.patch L K σ θ c x₀ m z.2 • (L.graphChart σ θ).planeField c (B.shear σ θ v) z

/-- The cut section differential `ϑ_md_P[g(W,E_i)]` on the face, for `W = d_ωN[v]`. -/
def patchGradient (i : Fin 3) : SlabField 0 1 := fun z =>
  B.patch L K σ θ c x₀ m z.2 • (L.graphChart σ θ).planeField c (B.compD σ θ v i) z

/-- The conclusions of `st:a16-alignment:actual` for `S > 0` with the constant C, for the graph
labels L, the planar settings Q on the graph faces and the cutoffs with graph constant K. -/
structure Outputs {B : Background Λ S} {L : LabelCharts B.uniform}
    (Q : ∀ (σ : Sign) (θ : Sphere) (c : ℝ), FaceSetting (L.graphChart σ θ) c K₀) (p : Profiles)
    (K C η : ℝ) : Prop where
  shear : ∀ (σ : Sign) (θ : Sphere) (c : ℝ) (v : planeAt θ), ‖v‖ = 1 → ∀ x₀ : Space, ∀ m ≤ 3,
    (Q σ θ c).BesovBound p (B.patchShear L K σ θ c x₀ m v) (C*η)
  gradients : ∀ (σ : Sign) (θ : Sphere) (c : ℝ) (v : planeAt θ), ‖v‖ = 1 → ∀ x₀ : Space,
    ∀ m ≤ 2, ∀ i : Fin 3, (Q σ θ c).BesovBound p (B.patchGradient L K σ θ c x₀ m v i) (C*η)
  isometry : ∀ σ : Sign, ∀ t ∈ Icc 0 S, ∀ x : Space, ∃ Q : Space →L[ℝ] Space,
    (∀ u w, B.datum.slab.slice (t,x) (Q u) (Q w) = ⟪u,w⟫) ∧
      ∀ θ : Sphere, alignmentError (B.sliceMetric t) x (B.datum.V σ (t,x)) Q θ ≤ C * (√η+η)
  dispersive : η ≤ ((4800*C)^2)⁻¹ → ∀ σ : Sign, ∀ J ⊆ Icc 0 S, J.OrdConnected →
    (B.family σ).Hypotheses J (1/800) ∧ Aligned (B.family σ) J (1/2400)

end Background

/-- The conclusions of `st:a16-alignment:actual` for `S = 0` with the constant C. The norm `𝓑⁰` is
the leaf norm of the single slice. -/
structure CapData.Outputs (D : CapData K Λ η) (p : Profiles) (C : ℝ) : Prop where
  shear : ∀ (σ : Sign) (θ : Sphere) (c : ℝ) (v : planeAt θ), ‖v‖ = 1 → ∀ x₀ : Space, ∀ m ≤ 3,
    leafBesov p (D.leaf σ θ c) (D.cutShear σ θ c x₀ m v) ≤ ENNReal.ofReal (C*η)
  gradients : ∀ (σ : Sign) (θ : Sphere) (c : ℝ) (v : planeAt θ), ‖v‖ = 1 → ∀ x₀ : Space,
    ∀ m ≤ 2, ∀ i : Fin 3,
      leafBesov p (D.leaf σ θ c) (D.cutGradient σ θ c x₀ m v i) ≤ ENNReal.ofReal (C*η)
  isometry : ∀ (σ : Sign) (x : Space), ∃ Q : Space →L[ℝ] Space,
    (∀ u w, form D.g x (Q u) (Q w) = ⟪u,w⟫) ∧
      ∀ θ : Sphere, alignmentError D.g x (fun ν => D.V σ ν x) Q θ ≤ C * (√η+η)
  dispersive : η ≤ ((4800*C)^2)⁻¹ → ∀ σ : Sign,
    D.DispersiveSlice σ (1/800) ∧ D.AlignedSlice σ (1/2400)

/-- The bounds on the full interval and at every time give all bounds of a field on a face. -/
theorem FaceSetting.besovBound {T : TransportedDatum S} {σ : Sign} {θ : Sphere}
    {C : FaceChart T σ θ} {c : ℝ} (Q : FaceSetting C c K) {p : Profiles} {k : ℕ}
    {F : SlabField 0 k} {M M' : ℝ} (hM : M ≤ M')
    (h : Pq p ⊤ (Q.A.toSlab Q.coordinates.density) F ≤ ENNReal.ofReal M)
    (ht : ∀ (t : ℝ) (ht : t ∈ Icc 0 S),
      leafBesov p (Q.A.leaf t ht) (fun y => F (t,y)) ≤ ENNReal.ofReal M) : Q.BesovBound p F M' :=
  have hM := ENNReal.ofReal_le_ofReal hM
  ⟨h.trans hM,fun _ _ _ => ((blocksOn_le _ _ _ _ _).trans h).trans hM,fun t h => (ht t h).trans hM⟩

/-- **Theorem** `st:a16-alignment:actual`. The constant C only depends on the heat profiles, `K` and
`Λ`. It serves all data with `0 ≤ S ≤ 1`, all signs, levels, angles, round unit vectors and
centers, and all subintervals of times. -/
theorem actual_alignment (p : Profiles) (K Λ : ℝ) : ∃ C : ℝ, 1 ≤ C ∧
    (∀ {S η : ℝ} (D : SlabData p K Λ S η), Background.Outputs D.planar p K C η) ∧
    ∀ {η : ℝ} (D : CapData K Λ η), D.Outputs p C := by
  obtain ⟨M₁,-,h₁,h₁'⟩ := localized_shear Heat.Bands.Cutoff.standard p K Λ
  obtain ⟨M₂,-,h₂,h₂'⟩ := component_gradients Heat.Bands.Cutoff.standard p K Λ
  obtain ⟨C₃,hC₃,h₃,h₃'⟩ := pointwise_isometries p K Λ
  obtain ⟨C₄,hC₄,h₄,h₄'⟩ := dispersive_conditions p K Λ
  let C := max (max M₁ M₂) (max C₃ C₄)
  have c₁ : M₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have c₂ : M₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have c₃ : C₃ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have c₄ : C₄ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hi {η : ℝ} (hη : 0 ≤ η) : C₃ * (√η+η) ≤ C * (√η+η) :=
    mul_le_mul_of_nonneg_right c₃ (add_nonneg (Real.sqrt_nonneg _) hη)
  have hs {η : ℝ} (h : η ≤ ((4800*C)^2)⁻¹) : η ≤ ((4800*C₄)^2)⁻¹ :=
    h.trans (inv_anti₀ (by positivity) (by gcongr))
  refine ⟨C,hC₃.trans c₃,fun {S η} D => ?_,fun {η} D => ?_⟩
  · have hm {a : ℝ} (h : a ≤ C) : a * η ≤ C * η := mul_le_mul_of_nonneg_right h D.range.1
    refine ⟨fun σ θ c v hv x₀ m hm' => ?_,fun σ θ c v hv x₀ m hm' i => ?_,fun σ t ht x => ?_,
      fun hη σ J hJ hc => ?_⟩
    · obtain ⟨-,b,b'⟩ := h₁ D σ θ c x₀ v hv m hm'
      exact (D.planar σ θ c).besovBound (hm c₁) b b'
    · obtain ⟨b,b'⟩ := h₂ D σ θ c v hv x₀ m hm' i
      exact (D.planar σ θ c).besovBound (hm c₂) (le_add_self.trans b) b'
    · obtain ⟨Q,hQ,h⟩ := h₃ D σ t ht x
      exact ⟨Q,hQ,fun θ => (h θ).trans (hi D.range.1)⟩
    · obtain ⟨h,h'⟩ := (h₄ D σ).2 (hs hη)
      exact ⟨h.mono hc hJ le_rfl (by norm_num),h'.mono hc hJ le_rfl (by norm_num)⟩
  · have hm {a : ℝ} (h : a ≤ C) : ENNReal.ofReal (a * η) ≤ ENNReal.ofReal (C * η) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h D.range.1)
    refine ⟨fun σ θ c v hv x₀ m hm' => ?_,fun σ θ c v hv x₀ m hm' i => ?_,fun σ x => ?_,
      fun hη σ => (h₄' D σ).2 (hs hη)⟩
    · obtain ⟨_,-,b⟩ := h₁' D σ θ c x₀ v hv m hm'
      exact b.trans (hm c₁)
    · obtain ⟨_,b⟩ := h₂' D σ θ c v hv x₀ m hm' i
      exact (le_add_self.trans b).trans (hm c₂)
    · obtain ⟨Q,hQ,h⟩ := h₃' D σ x
      exact ⟨Q,hQ,fun θ => (h θ).trans (hi D.range.1)⟩

end Curvature.Optical.Alignment
