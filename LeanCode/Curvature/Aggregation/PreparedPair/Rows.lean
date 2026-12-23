import Curvature.Aggregation.OrientedGram.PairTerms
import Curvature.Aggregation.PreparedPair.Datum
import Curvature.Optical.HessianProjection.Second.Angles

/-!
# The rows of a prepared pair in the two orders

Definition `st:fd144-2:rows`. With `d = k(N,N) - N(log n)`, `H = τ - Lq/q` and the canonical
coefficient `C_B = τ/q - χ'(U,U)/q² + 2Ξ'(U)/q + k(N',N')`, put `Y = Lf + d f`, `Y' = L'f' + d'f'`
and `𝒮 = Yf' + fY'`. The rows are `A_tr = I[c₊𝒮]`, `B_t(f,f') = I_t[c₊ff']`,
`D₁(f,f') = I[iaf N'f'/λ']` and `C₂(f,f') = I[iaC_Bff'/λ']`. They are functions of the datum of a
prepared pair, so in the opposite order all fields are evaluated anew. The coefficient `H` is
`OrientedGram.firstCoefficient`, and the multiplier of `C₂` is the canonical coefficient amplitude.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Initial.Differentiate (unit)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open OrientedGram (firstCoefficient)
open Slab (side)

/-! ### The multipliers -/

namespace PreparedPair

section Symbols

variable {J : Time.Domain} {D : NormalSlab J Space Space} (P : SpherePhase D)
    (F G : Event → Sphere → ℝ) (q : Event)

/-- The scalar `Y = LF + d F` with the nonaffinity `d = k(N,N) - N(log n)`. -/
def nullSlope (θ : Sphere) : ℝ :=
  diff J (fun p => F p θ) q (P.L q θ) + Canonical.nonaffinity P q θ * F q θ

/-- The sum `𝒮 = YG' + FY'` for the two scalars `F` and `G` in the two slots. -/
def slopeSum (θ θ' : Sphere) : ℝ := nullSlope P F q θ * G q θ' + F q θ * nullSlope P G q θ'

variable (z : Space × Space)

/-- The multiplier `c₊𝒮`. -/
def transportSymbol : ℂ := Canonical.cPlus P q (unit z.1) (unit z.2) ‖z.2‖ *
  (slopeSum P F G q (unit z.1) (unit z.2) : ℂ)

/-- The multiplier `c₊FG'`. -/
def traceSymbol : ℂ := Canonical.cPlus P q (unit z.1) (unit z.2) ‖z.2‖ *
  ((F q (unit z.1) * G q (unit z.2) : ℝ) : ℂ)

/-- The multiplier `c₊F U(G')` of the seed. -/
def seedSymbol : ℂ := Canonical.cPlus P q (unit z.1) (unit z.2) ‖z.2‖ *
  ((F q (unit z.1) * diff J (fun p => G p (unit z.2)) q
    ((0:ℝ),Canonical.U P q (unit z.1) (unit z.2)) : ℝ) : ℂ)

/-- The multiplier `iaF N'G'/λ'`. -/
def normalSymbol : ℂ := Complex.I * (Canonical.a P q (unit z.1) : ℂ) / (‖z.2‖ : ℂ) *
  ((F q (unit z.1) * diff J (fun p => G p (unit z.2)) q
    ((0:ℝ),PhaseSlab.normal P q (unit z.2)) : ℝ) : ℂ)

/-- The multiplier `iaC_BFG'/λ'`, the canonical coefficient amplitude. -/
def coefficientSymbol : ℂ := Canonical.amplitude P q (unit z.1) (unit z.2) ‖z.2‖
  (fun p => F p (unit z.1)) fun p => G p (unit z.2)

end Symbols
end PreparedPair

open PreparedPair

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {κ : ProductConstants}

namespace PairDatum

variable (d : PairDatum C κ)

/-! ### The rows -/

section Rows

variable (F G : Event → Sphere → ℝ)

/-- **Definition** `st:fd144-2:rows`. The row `A_tr = I[c₊𝒮]` for the scalars `f` and `f'`. -/
def Atr : ℂ := d.I (transportSymbol d.phase d.f d.f)

/-- The row `B_t(F,G) = I_t[c₊FG']` on the slice `Σ_t`. -/
def Bt (t : ℝ) : ℂ := d.It t (traceSymbol d.phase F G)

/-- The row `D₁(F,G) = I[iaF N'G'/λ']`. -/
def D₁ : ℂ := d.I (normalSymbol d.phase F G)

/-- The row `C₂(F,G) = I[iaC_BFG'/λ']`. -/
def C₂ : ℂ := d.I (coefficientSymbol d.phase F G)

end Rows

/-! ### The coefficients and the scalars -/

/-- The coefficients of the rows. The second fundamental form is `k(X,Y) = -g(D_XT,Y)`, the
nonaffinity is `d = k(N,N) - N(log n)` and `H = τ - Lq/q`. In `C_B` occur the null form and the
torsion of the second slot and `Ξ' = ζ' + (α')^♭/2`, `α' = ∇_{N'}N'`. All screen forms are extended
by the projection `Π'`. -/
theorem row_coefficients {q : Event} (hq : q.1 ∈ Icc 0 d.S) (θ θ' : Sphere) :
    let D := d.X.datum.slab
    let P := d.phase
    (∀ Y Z, D.k q Y Z = -D.metric q (D.cov q D.T (0,Y)) (0,Z)) ∧
    Canonical.nonaffinity P q θ = D.k q (d.X.N q θ) (d.X.N q θ) -
      diff d.X.time (fun p => Real.log (D.n p)) q ((0:ℝ),d.X.N q θ) ∧
    firstCoefficient P q θ θ' = d.X.tau q θ -
      diff d.X.time (fun p => Canonical.q P p θ θ') q (d.X.L q θ) / Canonical.q P q θ θ' ∧
    Canonical.F P q θ θ' = d.X.tau q θ / Canonical.q P q θ θ' -
      Canonical.chi P q θ' (Canonical.U P q θ θ') (Canonical.U P q θ θ') /
        Canonical.q P q θ θ' ^ 2 +
      2 * Canonical.Xi P q θ' (Canonical.U P q θ θ') / Canonical.q P q θ θ' +
      D.k q (d.X.N q θ') (d.X.N q θ') ∧
    (∀ Y, Canonical.Xi P q θ' Y = Canonical.zeta P q θ' Y +
      D.slice q (Canonical.alpha P q θ') (PhaseSlab.projN P q θ' Y) / 2) ∧
    Canonical.alpha P q θ' = PhaseSlab.nabla D hq (fun x => d.X.N (q.1,x) θ') q.2 (d.X.N q θ') ∧
    ∀ Y Z, Canonical.chi P q θ' (PhaseSlab.projN P q θ' Y) (PhaseSlab.projN P q θ' Z) =
        Canonical.chi P q θ' Y Z ∧
      Canonical.zeta P q θ' (PhaseSlab.projN P q θ' Y) = Canonical.zeta P q θ' Y ∧
      Canonical.Xi P q θ' (PhaseSlab.projN P q θ' Y) = Canonical.Xi P q θ' Y := by
  intro D P
  refine ⟨fun _ _ => rfl,rfl,rfl,rfl,fun Y => ?_,Canonical.nablaN_slice P hq (mem_univ _) _,
    fun Y Z => ?_⟩
  · change Canonical.zeta P q θ' Y + (1/2:ℝ) *
      D.slice q (Canonical.alpha P q θ') (PhaseSlab.projN P q θ' Y) = _
    ring
  · obtain ⟨h₁,h₂,-,h₃⟩ := Canonical.extended P hq (mem_univ θ') Y Z
    exact ⟨h₁,h₂,h₃⟩

/-- Over the closed slab and the two closed annular caps `h = 1-s² > 0` and `q < 0`, so the product
lies in the domain of the canonical coefficient. -/
theorem row_domain {q : Event} (hq : q.1 ∈ Icc 0 d.S) {z : Space × Space} (hz : z ∈ d.caps) :
    q ∈ Canonical.domain d.phase (unit z.1) (unit z.2) ∧
      Canonical.q d.phase q (unit z.1) (unit z.2) ≠ 0 :=
  ⟨⟨⟨hq,mem_univ _⟩,(d.across hq hz).2.2.2.2.2⟩,(d.across hq hz).2.2.2.2.1.ne⟩

/-- The scalars of the rows are the classical ones. The function `f` is jointly smooth on the closed
slab times the sphere, in particular up to the two time faces. With its derivatives and `Y` it
vanishes off the compact cylinder over the support of `χ₀`. -/
theorem row_scalars : d.phase.JointFunction d.f ∧
    (∀ θ, ContDiffOn ℝ ∞ (fun q => d.f q θ) (side (Icc 0 d.S) Space)) ∧
    IsCompact (tsupport C.χ₀) ∧ ∀ q : Event, q.1 ∈ Icc 0 d.S → q.2 ∉ tsupport C.χ₀ → ∀ θ,
      d.f q θ = 0 ∧ (∀ v : ℝ × Space, diff d.X.time (fun p => d.f p θ) q v = 0) ∧
        nullSlope d.phase d.f q θ = 0 := by
  refine ⟨d.record.symbol.f_joint,d.record.symbol.f_smooth,C.compact,fun q hq hx θ => ?_⟩
  have h₀ (r : Event) (hr : r.2 ∉ tsupport C.χ₀) : d.f r θ = 0 := by
    change C.χ₀ r.2 * _ * _ = 0
    rw [image_eq_zero_of_notMem_tsupport hr,zero_mul,zero_mul]
  have h₁ : (fun r => d.f r θ) =ᶠ[𝓝[side (Icc 0 d.S) Space] q] fun _ => 0 :=
    mem_nhdsWithin_of_mem_nhds (mem_of_superset ((isClosed_tsupport _).isOpen_compl.preimage
      continuous_snd |>.mem_nhds hx) h₀)
  have h₂ (v : ℝ × Space) : diff d.X.time (fun r => d.f r θ) q v = 0 := by
    have h : fderivWithin ℝ (fun r => d.f r θ) (side (Icc 0 d.S) Space) q = 0 := by
      rw [h₁.fderivWithin_eq (h₀ q hx)]
      exact fderivWithin_const_apply (0:ℝ)
    exact DFunLike.congr_fun h v
  refine ⟨h₀ q hx,h₂,?_⟩
  change diff d.X.time (fun r => d.f r θ) q _ + _ * d.f q θ = 0
  rw [h₂,h₀ q hx,mul_zero,add_zero]

end PairDatum
end Curvature.Aggregation
