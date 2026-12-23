import Curvature.Initial.SelectedGeometry
import Curvature.Optical.PreparedInitial.Seed

/-!
# Choices made before a prepared input

Definition 131.19, `st:fm198-2:prepared`, first part. The low data constant, the strip constant, one
improvement witness, the profile and the cutoffs are those of the cap seed of Part 10. The
thresholds of the Cartesian buffer and of the selected geometry are taken for the same strip
preparation and the same spatial cutoff. They depend on the seed choices only, so that they can be
added to every preparation with this seed.
-/

open Set
open scoped ContDiff Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal

open Initial
open Annulus (CutoffInput Parameters)
open Optical.PreparedInitial (Seed.Choices)
open StripSelection (Frame)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- Constants of `st:initial-cont:cartesian-buffer:derivatives` and of
`st:initial-bounds:selected-phase:geometry` for the strip preparation, the profile and the spatial
cutoff of the seed choices `Q`. They are fixed before every input. -/
structure ThresholdWitness (Q : Seed.Choices p) where
  /-- The constants `C_G`, `(C_j)`, `(C'_j)` and the threshold `ε_b` of the Cartesian buffer. -/
  buffer : CartesianBuffer.Constants Q.strip
  /-- The angular constant and its threshold for the physical seed. -/
  M : ℝ
  δ : ℝ
  bound : 1 ≤ M
  range : δ ∈ Ioc (0:ℝ) Q.strip.threshold
  estimates : ∀ D : CutoffInput p, 0 < D.d.η.toReal → D.d.η.toReal ≤ δ →
    ∀ (S : NormalPacket.Member Q.strip D) (B : Frame),
      SelectedAngular.Estimates Q.strip D S B M
  /-- The constants of the auxiliary and the physical graph geometry. -/
  graphs : SelectedGraphs.Constants Q.strip Q.spatial

/-- Both threshold witnesses exist for all seed choices. -/
theorem exists_thresholds (Q : Seed.Choices p) : Nonempty (ThresholdWitness Q) := by
  obtain ⟨W⟩ := CartesianBuffer.constants Q.strip
  obtain ⟨M,hM,δ,hδ,he⟩ := SelectedAngular.uniform Q.strip
  obtain ⟨L⟩ := SelectedGraphs.constants Q.strip Q.spatial
  exact ⟨⟨W,M,δ,hM,hδ,he,L⟩⟩

namespace ThresholdWitness
variable {Q : Seed.Choices p} (W : ThresholdWitness Q)

/-- The physical seed estimates as a choice over the low parameters of `Q`, on the strip
preparation of `Q` itself. -/
def base : PhysicalSeed.Choice Q.buffer Q.spatial where
  strip := Q.strip
  profile := rfl
  M := W.M
  δ := W.δ
  bound := W.bound
  range := W.range
  estimates := W.estimates

/-- The pair `(C_geom,ε_geom)` of the selected geometry theorem. -/
def geometry : PacketInput.Parameters := SelectedGeometry.parameters W.base W.graphs

/-- The threshold `ε_b` of the Cartesian buffer. -/
def εb : ℝ := W.buffer.δ

/-- The threshold `ε_geom` of the selected geometry. -/
def εgeom : ℝ := W.geometry.ε₀

theorem εb_mem : W.εb ∈ Ioc (0:ℝ) 1 := ⟨W.buffer.small.1,W.buffer.unit⟩

theorem εgeom_mem : W.εgeom ∈ Ioc (0:ℝ) 1 := W.geometry.range

end ThresholdWitness

/-- **Definition** `st:fm198-2:prepared`, the choices made before the input. The parameters `p` hold
the extension choices with one set of annulus witnesses at all orders, the cutoff `χ` and `η₀`. The
seed choices hold `C_data`, `C₀^strip`, one improvement witness, the order-64 profile with the
planar and the spectral cutoff, and the spatial cutoff `φ`. -/
structure InputChoices (p : Parameters A) where
  seed : Seed.Choices p
  β : ℝ
  range : β ∈ Ioo (0:ℝ) (1/2)
  witness : ThresholdWitness seed

namespace InputChoices
variable (P : InputChoices p)

/-- The low parameters `(C₀^strip,D₀,C_L,ε_L)`, the profile and the cutoffs in the cutoff
definition `st:fm057-2:cutoff-data`. -/
abbrev low : CutoffData.Choices p := P.seed.buffer

/-- The heat profile and the spectral cutoff of `st:initial-dyadic:profile-def`. -/
abbrev dyadic : Initial.Dyadic := P.seed.strip.dyadic

/-- The spatial cutoff `φ`. -/
abbrev spatial : CutoffData.Spatial := P.seed.spatial

/-- The threshold `ε₁` of the strip theorem. -/
def ε₁ : ℝ := P.seed.threshold

/-- The threshold of a prepared input, the minimum of `η₁`, `ε₁`, `ε_b` and `ε_geom`. -/
def εprep : ℝ := min p.η₁ (min P.ε₁ (min P.witness.εb P.witness.εgeom))

/-- The constants before the input. `C_data` is the low data constant of the normalized-data theorem
for the annulus witnesses, `C₀^strip ≥ √2 C_data`, and `(D₀,C_L,C_G,ε_L)` is one improvement witness
at this constant. The ranges of the low parameters follow. -/
theorem constants :
    (1 ≤ P.seed.strip.Cdata ∧
      ∀ D : CutoffInput p, Annulus.Defects.Conclusion D P.seed.strip.Cdata P.seed.strip.T) ∧
    (√2 * P.seed.strip.Cdata ≤ P.seed.strip.Cp ∧ 1 ≤ P.seed.strip.Cp) ∧
    Improvement.Witness p P.seed.strip.Cp P.seed.strip.D₀ P.seed.strip.CL P.seed.strip.CG
      P.seed.strip.εL ∧
    (2 ≤ P.seed.strip.D₀ ∧ P.seed.strip.D₀^3 ≤ P.seed.strip.CL ∧ 1 ≤ P.seed.strip.CG ∧
      P.seed.strip.εL ∈ Ioc (0:ℝ) 1) ∧
    P.low.C₀ = P.seed.strip.Cp ∧ P.low.D = P.seed.strip.D₀ ∧ P.low.CL = P.seed.strip.CL ∧
      P.low.εL = P.seed.strip.εL :=
  have h := P.seed.strip.witness
  ⟨⟨P.seed.strip.one,P.seed.strip.normalized⟩,⟨P.seed.strip.dominates,h.constant⟩,h,
    ⟨h.bootstrap,h.local_bound,h.geometric,h.threshold⟩,rfl,rfl,rfl,rfl⟩

/-- The five types, the profile of mass one with vanishing Laurent moments for `1 ≤ |k| ≤ 64`, the
prescribed planar cutoff with its spectral cutoff, and the plateaus of `φ`. The low parameters and
the dyadic definition use the same profile and cutoff. -/
theorem profiles :
    CutoffData.types.members = {(0,0),(1,0),(0,1),(1,1),(0,2)} ∧
    Heat.Moments 64 P.dyadic.n ∧ P.low.dyadic = P.dyadic ∧
    (∀ x, P.dyadic.cutoff.χF x = Real.smoothTransition ((4 - ‖x‖^2)/3) ∧
      P.dyadic.cutoff.χF x = P.dyadic.cutoff.χ ‖x‖) ∧
    ContDiff ℝ ∞ P.spatial.φ ∧ (∀ x, P.spatial.φ x ∈ Icc (0:ℝ) 1) ∧
    (∀ x, ‖x‖ ≤ 5/4 → P.spatial.φ x = 1) ∧ (∀ x, 3/2 ≤ ‖x‖ → P.spatial.φ x = 0) :=
  ⟨rfl,P.dyadic.moments,rfl,fun x => ⟨P.low.planar x,P.low.cutoffs.2.2.2.2.1 x⟩,
    P.spatial.smooth,P.spatial.range,P.spatial.one,P.spatial.zero⟩

/-- `ε₁ = min(ε_L,1,ε_*/(3C₀^strip))` for the numerical threshold `ε_*` of the graph equation. -/
theorem ε₁_eq : P.ε₁ = min P.seed.strip.εL
    (min 1 (Parabolic.Continuation.Threshold.ε / (3 * P.seed.strip.Cp))) :=
  P.seed.strip.threshold_eq

theorem ε₁_pos : 0 < P.ε₁ := P.seed.threshold_pos

/-- All four entries of the minimum are positive. -/
theorem εprep_pos : 0 < P.εprep :=
  lt_min p.eta_range.1 (lt_min P.ε₁_pos (lt_min P.witness.εb_mem.1 P.witness.εgeom_mem.1))

theorem le_εprep_iff {e : ℝ} : e ≤ P.εprep ↔
    e ≤ p.η₁ ∧ e ≤ P.ε₁ ∧ e ≤ P.witness.εb ∧ e ≤ P.witness.εgeom := by
  simp only [εprep,le_min_iff]

theorem εprep_le : P.εprep ≤ p.η₁ ∧ P.εprep ≤ P.ε₁ ∧ P.εprep ≤ P.witness.εb ∧
    P.εprep ≤ P.witness.εgeom := P.le_εprep_iff.mp le_rfl

/-- The threshold lies below `η₁ ≤ η₀ < δ_*` and below one. -/
theorem εprep_range : P.εprep ∈ Ioc (0:ℝ) 1 ∧ P.εprep ≤ p.η₀ ∧ P.εprep < A.δ_star :=
  have h := P.εprep_le.1
  ⟨⟨P.εprep_pos,h.trans p.eta_range.2.2⟩,h.trans p.eta_range.2.1,
    (h.trans p.eta_range.2.1).trans_lt p.range.2⟩

end InputChoices

/-- The choices exist for given seed choices and every exponent. -/
theorem exists_inputChoices (Q : Seed.Choices p) {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) (1/2)) :
    ∃ P : InputChoices p, P.seed = Q ∧ P.β = β := by
  obtain ⟨W⟩ := exists_thresholds Q
  exact ⟨⟨Q,β,hβ,W⟩,rfl,rfl⟩

/-- The choices exist for all parameters `p` in the order of the definition. The low data constant
depends on `p` only. After it `C₀^strip ≥ √2 C_data` is arbitrary, and so are the profile of order
64, the cutoff `φ`, the exponent `β` and the cap profiles that the seed carries. -/
theorem exists_inputChoices_at (p : Parameters A) :
    ∃ (CD : ℝ) (T : ℕ → ℝ), 1 ≤ CD ∧ ∀ C₀ : ℝ, √2 * CD ≤ C₀ →
      ∀ {n : ℝ → ℝ} (_ : Heat.Moments 64 n) (φ : CutoffData.Spatial) (F : Sharp.Cutoff)
        (H : Heat.Profiles) {β : ℝ} (_ : β ∈ Ioo (0:ℝ) (1/2)),
        ∃ P : InputChoices p, P.seed.strip.Cdata = CD ∧ P.seed.strip.T = T ∧
          P.seed.strip.Cp = C₀ ∧ P.dyadic.n = n ∧ P.spatial = φ ∧ P.seed.fourier = F ∧
          P.seed.heat = H ∧ P.β = β := by
  obtain ⟨CD,T,hC,hT,hd⟩ := Annulus.normalized_data p
  refine ⟨CD,T,hC,fun C₀ h₀ n hn φ F H β hβ => ?_⟩
  have hc : 1 ≤ C₀ := (one_le_mul_of_one_le_of_one_le (by norm_num) hC).trans h₀
  obtain ⟨D₀,CL,CG,εL,hw⟩ := SpatialImprovement.improve p _ hc
  let S : SelectedStrip.Preparation p :=
    ⟨⟨n,hn,Heat.Bands.Cutoff.standard⟩,CD,T,hC,hT,hd,C₀,D₀,CL,CG,εL,h₀,hw⟩
  let Q : Seed.Choices p := ⟨S,rfl,F,H,φ⟩
  obtain ⟨W⟩ := exists_thresholds Q
  exact ⟨⟨Q,β,hβ,W⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Curvature.Terminal
