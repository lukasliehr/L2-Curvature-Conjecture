import Curvature.Preparation.Initial.Partitions
import Curvature.Preparation.Parameters

/-!
# Extension and common initial choices

Lemma `st:ff208-1:initial`. The choices are made in the order of the text: the extension parameters
`δ_c = α = 1/8` with the explicit transition, the selected extension, one family of annulus
witnesses with a radial cutoff and `η₀ = δ_*/2`, the real profile of order 64, the strip constants
`C_p = √2 C_data` with one improvement witness, the five tensor types, the frames and partitions of
`st:ff208-1:partitions` and the geometry exponent `1/4`. The pair of inverse witnesses and the
thresholds of the prepared input come last. All of them precede the input of the extension.
-/

open Set
noncomputable section

namespace Curvature.Preparation

open Initial.ScalarAssembly (frames)

/-- The extension parameters `δ_c = α = 1/8` with the explicit transition function. -/
def initialExtension : Extension.Classical.Choices where
  width := 1/8
  width_range := by norm_num
  α := 1/8
  α_range := by norm_num
  transition := Extension.Radial.standardTransition

/-- The collection of the five tensor types `(0,0),(1,0),(0,1),(1,1),(0,2)`. -/
def initialTypes : Initial.ForcedStrip.Types :=
  ⟨{(0,0),(1,0),(0,1),(1,1),(0,2)},by decide,by decide,by decide,by decide,by decide⟩

/-- **Lemma** `st:ff208-1:initial`. An initial tuple exists with the extension parameters
`δ_c = α = 1/8` and the geometry exponent `1/4`. It uses `η₀ = δ_*/2`, `C_p = √2 C_data`, the five
tensor types and the frames and partitions of `st:ff208-1:partitions`. No input of the extension
occurs in the statement. -/
theorem exists_initial : ∃ I : InitialParameters,
    (I.extension.width = 1/8 ∧ I.extension.α = 1/8 ∧ I.choices.β = 1/4) ∧
    I.annulus.η₀ = I.setup.δ_star / 2 ∧
    I.choices.seed.strip.Cp = √2 * I.choices.seed.strip.Cdata ∧
    I.choices.types = initialTypes ∧ I.choices.frames = frames ∧
      I.choices.partitions = initialPartitions := by
  obtain ⟨S⟩ := Extension.Classical.setup_exists initialExtension
  obtain ⟨χ⟩ := Initial.Annulus.cutoff_exists
  have hδ := S.δ_star_range.1
  let p : Initial.Annulus.Parameters S :=
    ⟨Initial.Annulus.witness S,χ,S.δ_star / 2,half_pos hδ,half_lt_self hδ⟩
  obtain ⟨n,hn⟩ := Heat.profile_exists 64
  obtain ⟨CD,T,hC,hT,hd⟩ := Initial.Annulus.normalized_data p
  have hc : 1 ≤ √2 * CD := one_le_mul_of_one_le_of_one_le (by norm_num) hC
  obtain ⟨D₀,CL,CG,εL,hw⟩ := Initial.SpatialImprovement.improve p _ hc
  let strip : Initial.SelectedStrip.Preparation p :=
    ⟨⟨n,hn,Heat.Bands.Cutoff.standard⟩,CD,T,hC,hT,hd,√2 * CD,D₀,CL,CG,εL,le_rfl,hw⟩
  let Q : Optical.PreparedInitial.Seed.Choices p := ⟨strip,rfl,Heat.Bands.Cutoff.standard,
    strip.dyadic.profiles,Initial.CutoffData.Spatial.standard⟩
  let P : Strategy.Provisional.Preparation p := ⟨Q,initialTypes,
    Initial.StripSelection.Frame.standard,Heat.Bands.Cutoff.standard,frames,initialPartitions,1/4,
    by norm_num,Initial.FrequencyCutoff.standard⟩
  obtain ⟨W⟩ := Strategy.Provisional.exists_inverse P
  obtain ⟨V⟩ := Terminal.exists_thresholds Q
  exact ⟨⟨initialExtension,S,p,⟨P,W⟩,V,rfl⟩,⟨rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

end Curvature.Preparation
