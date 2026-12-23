import Curvature.Strategy.PrefixWaves.Statement

/-!
# The optical conclusions on one prefix

Step 2 of `st:a28-optical-prefix:main`. On a prefix with the conclusions of `st:fd152-4:bootstrap`,
face records on the given labels with their optical estimates, and the conclusions of
`st:fd152-4:alignment` all linear bounds hold with one constant `C_opt`. It is at least
`K_f(1+C_br)`, `C_s`, the constant `C_b` of the angular charts and the alignment constant.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Sphere)
open Dispersive.Rays (TransportedDatum)
open Heat (Profiles)
open Optical.NormalData (Sign)
open Sharp.Frame (SlabField)
open Strategy.Provisional

variable {K K₀ Λ S η C C' : ℝ}

/-- A bound in `𝓑⁰` on a face with a larger number. -/
theorem FaceSetting.BesovBound.mono {T : TransportedDatum S} {σ : Sign} {θ : Sphere}
    {E : FaceChart T σ θ} {c : ℝ} {Q : FaceSetting E c K} {p : Profiles} {k : ℕ}
    {F : SlabField 0 k} {M M' : ℝ} (H : Q.BesovBound p F M) (h : M ≤ M') : Q.BesovBound p F M' :=
  have h' := ENNReal.ofReal_le_ofReal h
  ⟨H.full.trans h',fun J hJ hc => (H.intervals J hJ hc).trans h',
    fun t ht => (H.times t ht).trans h'⟩

/-- The conclusions of `st:a16-alignment:actual` with a larger constant. -/
theorem Background.Outputs.mono {B : Background Λ S} {L : LabelCharts B.uniform}
    {Q : ∀ (σ : Sign) (θ : Sphere) (c : ℝ), FaceSetting (L.graphChart σ θ) c K₀} {p : Profiles}
    (H : Background.Outputs Q p K C η) (h₀ : 0 < C) (h : C ≤ C') (hη : 0 ≤ η) :
    Background.Outputs Q p K C' η where
  shear σ θ c v hv x₀ m hm :=
    (H.shear σ θ c v hv x₀ m hm).mono (mul_le_mul_of_nonneg_right h hη)
  gradients σ θ c v hv x₀ m hm i :=
    (H.gradients σ θ c v hv x₀ m hm i).mono (mul_le_mul_of_nonneg_right h hη)
  isometry σ t ht x := by
    obtain ⟨U,hU,hb⟩ := H.isometry σ t ht x
    exact ⟨U,hU,fun θ => (hb θ).trans
      (mul_le_mul_of_nonneg_right h (add_nonneg (Real.sqrt_nonneg _) hη))⟩
  dispersive hs := H.dispersive (hs.trans (inv_anti₀ (by positivity) (by gcongr)))

end Curvature.Optical.Alignment

namespace Curvature.Strategy.PrefixWaves

open Angular (Sphere)
open Dispersive (Aligned)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (CutoffInput Parameters)
open Optical.Alignment (Background FaceSetting)
open Optical.NormalData (Sign)
open Provisional

attribute [local instance] Time.Domain.charts Time.Domain.manifold

theorem nearIdentity_mono {S : ℝ} {T : TransportedDatum S} {σ : Sign} {θ : Sphere}
    {C : FaceChart T σ θ} {r r' : ℝ} (H : C.NearIdentity r) (h : r ≤ r') : C.NearIdentity r' :=
  fun t ht q v w => (H t ht q v w).trans (mul_le_mul_of_nonneg_right h (by positivity))

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {S d : ℝ} {z : Sizes}

/-- The optical conclusions on one prefix from the broad-row bootstrap, the face records F on its
labels and the alignment lemma with the constant C, when `C_opt` dominates the constants. -/
theorem PrefixOutputs.of_records {w : OpticalConstants} {I : Inputs P D hs S d z}
    {N : NormalRecord I w.record.distortion} {R : I.Qualitative N.comparison} {C : ℝ}
    (hp : w.record.profiles = P.seed.heat)
    (h₁ : w.bootstrap.frame * (1 + w.bootstrap.broad) ≤ w.linear)
    (h₂ : w.bootstrap.sharp ≤ w.linear) (h₃ : w.record.label ≤ w.linear) (h₄ : 1 ≤ C)
    (h₅ : C ≤ w.linear) (B : PrefixBootstrap w.bootstrap w.h I N R) {F : FaceRecords w.record I}
    (hF : F.labels = R) (O : PrefixOptics F w.chart_le w.linear w.trace₁ w.trace₂)
    (G : ∀ Q : F.labels.toPrefixLabels.PlanarSettings w.bootstrap.frame,
      SharpBounds Q w.record.profiles w.bootstrap.sharp z.η →
      Background.Outputs (B := I.alignmentBackground F.normal.comparison)
        (L := F.labels.toLabelCharts) (fun σ θ c => FaceSetting.ofPlanar (Q σ θ c))
          w.record.profiles w.patch C z.η ∧ AlignedPhases I) : PrefixOutputs w I N R := by
  subst hF
  have hη : 0 ≤ z.η := z.η_mem.1.le
  have size {a : ℝ} (h : a ≤ w.linear) :
      ENNReal.ofReal (a * z.η) ≤ ENNReal.ofReal (w.linear * z.η) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h hη)
  have hf : w.bootstrap.frame ≤ w.linear :=
    (le_mul_of_one_le_right (zero_le_one.trans w.bootstrap.one_frame)
      (le_add_of_nonneg_right (zero_le_one.trans w.bootstrap.one_broad))).trans h₁
  have hl : w.record.label * z.η ≤ w.linear * z.η := mul_le_mul_of_nonneg_right h₃ hη
  have hQ (Q : F.labels.toPrefixLabels.PlanarSettings w.bootstrap.frame) :
      SharpBounds Q w.record.profiles w.bootstrap.sharp z.η := by
    rw [hp]
    exact B.sharp Q
  obtain ⟨Q₀⟩ := B.exists_setting
  refine ⟨B,fun σ θ v => ?_,fun σ θ v => (B.full σ θ v).mono h₂,fun Q => ⟨?_,?_⟩,
    fun σ θ => ⟨nearIdentity_mono (F.metric σ θ) hl,fun y hy => (F.frame σ y hy θ).trans hl⟩,
    ⟨F,rfl,O⟩,(G Q₀ (hQ Q₀)).2⟩
  · obtain ⟨b₁,b₂,b₃⟩ := B.frame_bounds σ θ v
    exact ⟨b₁.trans (size h₁),b₂.trans (size hf),b₃.trans (size hf)⟩
  · exact SharpBounds.mono (B.sharp Q) h₂ hη le_rfl
  · rw [← hp]
    exact (G Q (hQ Q)).1.mono (zero_lt_one.trans_le h₄) h₅ hη

end Curvature.Strategy.PrefixWaves
