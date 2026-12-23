import Curvature.Aggregation.CapRows.Symbols
import Curvature.Aggregation.PreparedPair.SpatialRows

/-!
# The commutator and the coefficient of the second null adjoint

The first identity of Lemma `st:fd137-2:spatial-monomials` in the notation of the second adjoint. On
a prepared pair the rows `C F[L',U]G` and `C H F U(G)` with `C = 1/(λλ'q²)` and
`H = τ'-d'-2L'q/q` have the sum `C F g_t(∇log n,U)L'G + FM/(λλ')`, because `C q² = 1/(λλ')`. All
four integrals converge absolutely, so that the same identity holds for the integrals over the slab.
-/

open Set
open scoped ContDiff
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Initial.Differentiate (unit)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open OrientedGram (bracket secondCoefficient secondRow)

/-! ### The common notation -/

namespace PreparedPair

variable {J : Time.Domain} {D : NormalSlab J Space Space} (P : SpherePhase D) (q : Event)
    (θ θ' : Sphere)

/-- The coefficient `H = τ'-d'-2L'q/q` of the spatial lemma is the one of the second adjoint. -/
theorem transport_second : Canonical.transportH P q θ θ' = secondCoefficient P q θ θ' := rfl

/-- The vector `X' = (d_{P'}G)^♯` of the spatial lemma is the one of the prepared pair. -/
theorem dual_gradient (G : Event → Sphere → ℝ) :
    Canonical.screenDual P (fun p => G p θ) q θ = screenGradient P G q θ := rfl

/-- The bracket `[L',U]` on the slab is the bracket of the coordinate fields. -/
theorem bracket_slab : Canonical.slabBracket J (fun r => P.L r θ')
    (fun r => ((0:ℝ),Canonical.U P r θ θ')) q = bracket P q θ θ' := by
  have h (Y : Event → ℝ × Space) : rep (preferred q) Y = Y :=
    funext fun z => frame_preferred z (Y z)
  rw [Canonical.slabBracket,h,h]
  rfl

end PreparedPair

/-! ### The rows of a prepared pair -/

namespace PairDatum

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {κ : ProductConstants}
    {d : PairDatum C κ}

/-- `C F[L',U]G + C H F U(G) = C F g_t(∇log n,U) L'G + FM/(λλ')` on the closed slab and the closed
caps. -/
theorem commutator_rows {q : Event} (hq : q.1 ∈ Icc 0 d.S) {z : Space × Space} (hz : z ∈ d.caps) :
    secondRow d.phase d.F d.F q z 4 + secondRow d.phase d.F d.F q z 5 =
      CapRows.temporalRow d q z + d.spatialMultiplier q z := by
  obtain ⟨-,⟨h₁,h₂⟩,⟨a₁,a₂⟩,-,h₃,-⟩ := d.across hq hz
  have hf := PrefixHeat.joint_symbol d.X d.pair.r
  have hq' : q ∈ Slab.side (Icc 0 d.S) Space := ⟨hq,mem_univ _⟩
  have e (v : ℝ × Space) : diff d.X.time (fun p => d.F p (unit z.2)) q v =
      (diff d.X.time (fun p => d.f p (unit z.2)) q v : ℂ) :=
    OrientedGram.deriv_real hq'
      (OrientedGram.point_differentiable hq' (OrientedGram.joint_smooth hf (unit z.2))) v
  have hN : PhaseSlab.normal d.phase q (unit z.1) ≠ PhaseSlab.normal d.phase q (unit z.2) :=
    PreparedPair.cap_normals d.record.toGeometryPair hq
      ((d.record_eq.1 0).2.2.1.symm ▸ a₁) ((d.record_eq.1 1).2.2.1.symm ▸ a₂)
  have h := (Canonical.angles_spatial d.phase (fun p => d.f p (unit z.2)) hq
    (mem_univ (unit z.1)) (mem_univ (unit z.2)) hN).1
  let P := d.phase
  let θ := unit z.1
  let θ' := unit z.2
  let g (p : Event) : ℝ := d.f p θ'
  let r : ℝ := Canonical.q P q θ θ'
  let u : ℝ := d.X.datum.slab.slice q (Canonical.logGrad d.X.datum.slab q) (Canonical.U P q θ θ')
  let M : ℝ := Canonical.spatialM P g q θ θ'
  have k : diff d.X.time g q (bracket P q θ θ') +
      secondCoefficient P q θ θ' * diff d.X.time g q ((0:ℝ),Canonical.U P q θ θ') =
        u * diff d.X.time g q (P.L q θ') + r ^ 2 * M := by
    rw [← PreparedPair.bracket_slab]
    exact h
  have hr : r ≠ 0 := h₃.ne
  have hl : ‖z.1‖ ≠ 0 := h₁.ne'
  have hl' : ‖z.2‖ ≠ 0 := h₂.ne'
  have hc : Canonical.cPair P q θ θ' ‖z.1‖ ‖z.2‖ * (d.f q θ * (r ^ 2 * M)) =
      d.f q θ * M / (‖z.1‖ * ‖z.2‖) := by
    change 1 / (‖z.1‖ * ‖z.2‖ * r ^ 2) * _ = _
    field_simp
  have b₁ : secondRow d.phase d.F d.F q z 4 = ((Canonical.cPair P q θ θ' ‖z.1‖ ‖z.2‖ *
      (d.f q θ * diff d.X.time g q (bracket P q θ θ')) : ℝ) : ℂ) := by
    change (Canonical.cPair P q θ θ' ‖z.1‖ ‖z.2‖ : ℂ) *
      ((d.f q θ : ℂ) * diff d.X.time (fun p => d.F p θ') q (bracket P q θ θ')) = _
    rw [e]
    push_cast
    rfl
  have b₂ : secondRow d.phase d.F d.F q z 5 = ((Canonical.cPair P q θ θ' ‖z.1‖ ‖z.2‖ *
      (secondCoefficient P q θ θ' * (d.f q θ *
        diff d.X.time g q ((0:ℝ),Canonical.U P q θ θ'))) : ℝ) : ℂ) := by
    change (Canonical.cPair P q θ θ' ‖z.1‖ ‖z.2‖ : ℂ) * ((secondCoefficient P q θ θ' : ℂ) *
      ((d.f q θ : ℂ) * diff d.X.time (fun p => d.F p θ') q ((0:ℝ),Canonical.U P q θ θ'))) = _
    rw [e]
    push_cast
    rfl
  have b₃ : CapRows.temporalRow d q z = ((Canonical.cPair P q θ θ' ‖z.1‖ ‖z.2‖ *
      (d.f q θ * u * diff d.X.time g q (P.L q θ')) : ℝ) : ℂ) := by
    change (Canonical.cPair P q θ θ' ‖z.1‖ ‖z.2‖ : ℂ) *
      ((d.f q θ : ℂ) * (u : ℂ) * diff d.X.time (fun p => d.F p θ') q (P.L q θ')) = _
    rw [e]
    push_cast
    rfl
  have b₄ : d.spatialMultiplier q z = ((d.f q θ * M / (‖z.1‖ * ‖z.2‖) : ℝ) : ℂ) := rfl
  rw [b₁,b₂,b₃,b₄,← Complex.ofReal_add,← Complex.ofReal_add,← hc]
  refine congrArg _ ?_
  linear_combination Canonical.cPair P q θ θ' ‖z.1‖ ‖z.2‖ * d.f q θ * k

/-- The temporal commutator converges absolutely, and the integrals of the two rows have the sum of
the integrals of `C F g_t(∇log n,U) L'G` and of `FM/(λλ')`. -/
theorem commutator_integrals (h : d.Admissible d.X.dV d.spatialMultiplier) :
    d.Admissible d.X.dV (CapRows.temporalRow d) ∧
      (d.I fun q z => secondRow d.phase d.F d.F q z 4) +
        (d.I fun q z => secondRow d.phase d.F d.F q z 5) =
          d.I (CapRows.temporalRow d) + d.I d.spatialMultiplier := by
  haveI := d.physical.1.1
  have h₁ := (CapRows.second_convergent d).1
  have h₂ := (h₁ 4).bulk.add (h₁ 5).bulk
  have h₃ : d.Admissible d.X.dV (CapRows.temporalRow d) := by
    refine (h₂.add (h.smul (-1))).congr d.physical.1.2 fun q hq z hz => ?_
    rw [commutator_rows hq hz]
    ring
  refine ⟨h₃,?_⟩
  rw [← I_add (h₁ 4).bulk (h₁ 5).bulk,← I_add h₃ h]
  exact I_congr fun q hq z hz => commutator_rows hq hz

end PairDatum
end Curvature.Aggregation
