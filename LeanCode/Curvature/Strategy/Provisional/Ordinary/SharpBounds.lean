import Curvature.Strategy.Provisional.Ordinary.PlanarFace

/-!
# Sharp bounds in the parallel graph frame

Definition `st:fd152-2:sharp-bounds`. For planar settings in the graph labels of a prefix, on every
face the pointwise ray sum `Q(χ) + Q(d) + Q(κ̄) + Q(ζ)` is at most `C_sη`. For `F = χ, ζ` there are
real Borel fields with `∇_P(nF) = D_tP_F + G_F` in the parallel components on the open cylinder and
`E_pl(P_F) + 𝒫(G_F) ≤ C_sη`.
-/

open MeasureTheory Set
open scoped Curvature.Optical.Slab ENNReal
noncomputable section

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.NormalData (Event Sign)

variable {S Λ K : ℝ}

/-- The planar settings on all graph faces of the labels, with the constant K. -/
abbrev PrefixLabels.PlanarSettings {T : TransportedDatum S} {h : UniformDatum T Λ}
    {o : T.slab.Oriented} (L : PrefixLabels h o) (K : ℝ) :=
  ∀ (σ : Sign) (θ : Sphere) (c : ℝ), (L.graphChart σ θ).PlanarSetting c K

/-- The sharp bounds in the graph labels with the constant C at the size η, for the heat profiles p.
The settings carry the parallel frame with the positive cap value. -/
structure SharpBounds {T : TransportedDatum S} {h : UniformDatum T Λ} {o : T.slab.Oriented}
    {L : PrefixLabels h o} (Q : L.PlanarSettings K) (p : Heat.Profiles) (C η : ℝ) : Prop where
  one : 1 ≤ C
  rays : ∀ (σ : Sign) (θ : Sphere) (c : ℝ), rayRow T σ θ c S ≤ ENNReal.ofReal (C*η)
  chi : ∀ (σ : Sign) (θ : Sphere) (c : ℝ), ∃ P G,
    (Q σ θ c).Splitting p (chiField T σ θ) (C*η) P G
  zeta : ∀ (σ : Sign) (θ : Sphere) (c : ℝ), ∃ P G,
    (Q σ θ c).Splitting p (zetaField T σ θ) (C*η) P G

theorem SharpBounds.mono {T : TransportedDatum S} {h : UniformDatum T Λ} {o : T.slab.Oriented}
    {L : PrefixLabels h o} {Q : L.PlanarSettings K} {p : Heat.Profiles} {C C' η η' : ℝ}
    (B : SharpBounds Q p C η) (hC : C ≤ C') (h0 : 0 ≤ η) (hη : η ≤ η') :
    SharpBounds Q p C' η' := by
  have h₀ : C*η ≤ C'*η' := mul_le_mul hC hη h0 (zero_le_one.trans (B.one.trans hC))
  refine ⟨B.one.trans hC,fun σ θ c => (B.rays σ θ c).trans (ENNReal.ofReal_le_ofReal h₀),
    fun σ θ c => ?_,fun σ θ c => ?_⟩
  · obtain ⟨P,G,H⟩ := B.chi σ θ c
    exact ⟨P,G,H.mono _ h₀⟩
  · obtain ⟨P,G,H⟩ := B.zeta σ θ c
    exact ⟨P,G,H.mono _ h₀⟩

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {d : ℝ} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {z : Sizes}

/-- The sharp bounds of prefix inputs, with the heat profiles of the preparation and the size η. -/
def Inputs.Sharp (I : Inputs P D hs S d z) {hc : Compared I.toFramed Λ} {L : I.Labels hc}
    (Q : L.PlanarSettings K) (C : ℝ) : Prop := SharpBounds Q P.seed.heat C z.η

end Curvature.Strategy.Provisional
