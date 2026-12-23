import Curvature.Strategy.Provisional.Bootstrap.Monotone
import Curvature.Strategy.Provisional.Bootstrap.Rays
import Curvature.Strategy.Provisional.Bootstrap.Sources

/-!
# The sharp theorem on all faces of a prefix

For `st:fd152-4:bootstrap`. The hypotheses of the graph labels give the sharp prefix at
`(K_sh,h,η)`. The sharp theorem at this comparison gives on every face the bounds and the two
decompositions. They contain the pointwise ray sum, the splittings of `st:fd152-2:sharp-bounds` in
every planar setting of the labels, and the primitive data of `nρ`.
-/

open Filter Function MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional.PrefixLabels.SharpInputs

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Heat (Profiles)
open Optical
open Optical.Bootstrap.SharpEstimate (Conclusion Full)
open Optical.FixedFace.Traces (Primitive)
open Optical.NormalData (Event Sign plus)

variable {S Λ D d : ℝ} {G : Geometry S d} {h : UniformDatum G.transported Λ}
  {o : G.transported.slab.Oriented} {L : PrefixLabels h o} {p : Profiles}
  {C C_o C_ℓ a m η r K K' B : ℝ} (I : L.SharpInputs p D C C_o C_ℓ a m η r) (hK : 1 ≤ K)
  (F : Sharp.Cutoff) (hη : 0 < η)

/-- The sharp theorem on all faces of the prefix. -/
theorem all_full {h₀ η₀ : ℝ} (H : Conclusion F p (sharpCost Λ D K C C_o C_ℓ) h₀ η₀ B)
    (hr : r ≤ h₀) (hη' : η ≤ η₀) :
    ∃ hl : r + η ≤ Optical.Bootstrap.threshold (sharpCost Λ D K C C_o C_ℓ),
      ∀ (σ : Sign) (θ : Sphere) (c : ℝ), Full (I.face hK F hη hl σ θ c) B := by
  obtain ⟨θ₀⟩ : Nonempty Sphere := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  obtain ⟨hl,-⟩ := H.positive (I.sharpPrefix hK F) hr hη' G.length hη plus θ₀ 0
  refine ⟨hl,fun σ θ c => ?_⟩
  obtain ⟨_,hf⟩ := H.positive (I.sharpPrefix hK F) hr hη' G.length hη σ θ c
  exact hf

variable (hl : r + η ≤ Optical.Bootstrap.threshold (sharpCost Λ D K C C_o C_ℓ))
  {σ : Sign} {θ : Sphere} {c : ℝ} (H : Full (I.face hK F hη hl σ θ c) B)
include H

/-- The pointwise ray sum of the face is at most `Bη`. -/
theorem full_rays : rayRow G.transported σ θ c S ≤ ENNReal.ofReal (B*η) := by
  obtain ⟨_,_,_,_,hb,_,_⟩ := H
  exact (I.rayRow_le_six hK F hη hl σ θ c).trans hb.six

/-- The primitive data of `nρ` of size at most `Bη`. -/
theorem full_source : ∃ Q : Primitive S (L.source σ θ c), Q.size ≤ ENNReal.ofReal (B*η) := by
  obtain ⟨_,_,_,_,hb,_,_⟩ := H
  exact I.face_primitive hK F hη hl σ θ c hb.pair

/-- The two decompositions in every planar setting of the face. -/
theorem full_splittings (Q : (L.graphChart σ θ).PlanarSetting c K') :
    (∃ P E, Q.Splitting p (chiField G.transported σ θ) (B*η) P E) ∧
      ∃ P E, Q.Splitting p (zetaField G.transported σ θ) (B*η) P E := by
  obtain ⟨_,_,_,_,hb,hχ,hζ⟩ := H
  exact ⟨⟨_,_,I.face_splitting hK F hη hl σ θ c Q
      (CutTrace.chi_smooth (I.face hK F hη hl σ θ c).setting)
      (fun z hz => L.chi_eq I.comparison σ θ c hz) hχ hb.chi_bound⟩,
    ⟨_,_,I.face_splitting hK F hη hl σ θ c Q (I.face hK F hη hl σ θ c).setting.zeta_smooth
      (fun z hz => L.zeta_eq I.comparison σ θ c hz) hζ hb.zeta_bound⟩⟩

omit H in
/-- The sharp bounds of `st:fd152-2:sharp-bounds` in the graph labels. -/
theorem sharp_bounds (hB : 1 ≤ B)
    (H : ∀ (σ : Sign) (θ : Sphere) (c : ℝ), Full (I.face hK F hη hl σ θ c) B)
    (Q : L.PlanarSettings K') : SharpBounds Q p B η where
  one := hB
  rays σ θ c := I.full_rays hK F hη hl (H σ θ c)
  chi σ θ c := (I.full_splittings hK F hη hl (H σ θ c) (Q σ θ c)).1
  zeta σ θ c := (I.full_splittings hK F hη hl (H σ θ c) (Q σ θ c)).2

end Curvature.Strategy.Provisional.PrefixLabels.SharpInputs
