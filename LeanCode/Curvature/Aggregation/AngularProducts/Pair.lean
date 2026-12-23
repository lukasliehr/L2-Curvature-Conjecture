import Curvature.Aggregation.AngularProducts.Field

/-!
# The scalar, geometric and normal records of an ordered pair

Definition `st:angular:products`. Field (4) supplies for every ordered separated pair the scalar cap
pair, the first-geometry data with the chord constant `K_ch`, and the normal data, on the two caps
of the individual requirements. The opposite order gives the same data with the centres exchanged.
The coefficient `q = g_t(N,N') - 1` is negative on the product of the two closed caps. The pairings
use the product of the two annular caps, the datum product `η_ν h₀(ξ) conj (η_ν' h₀(ξ'))` and the
phase `Φ = λu_ω - λ'u_ω'`, with `dV` in the slab and `dμ_0`, `dμ_S` on the time faces.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology ComplexConjugate
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open CapInputs (NormalPair PhysicalCap)
open Initial.Differentiate (unit)
open Optical Optical.AngularGeometry
open Optical.NormalData (Event)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {S η : ℝ} {X : SignedPrefix C S η}
    {κ : ProductConstants} {Xo Yo : Event → Sphere → Tensor Space 0 2} {lo hi : ℝ}

namespace ProductField

variable (h : ProductField κ X Xo Yo lo hi)

/-- The physical cap of a centre, with the individual constants of the lapse row. -/
def physical (s : CapChoice X) :
    PhysicalCap X.charted (h.interval.symbol s.r) s.annular κ.single where
  toChordCap := s.chordCap κ.single.one_le_K (h.caps s).chord
  estimates := (h.caps s).lapse

/-- The records of an ordered pair. The scalar cap pair, the geometry on it with the chord constant
`K_ch`, and the normal data have the caps, the split and the constants of the individual bounds. -/
def pair (o : PairChoice X) : NormalPair κ.toNormalConstants X.charted where
  symbol := h.interval.symbol o.r
  width := h.length
  spectral := o.annular
  cap m := h.physical (o.cap m)
  separated := C.caps.one_le_r.trans o.separated.2
  bounds m := (h.caps (o.cap m)).scalar
  vacuum := X.datum.vacuum
  maximal := X.datum.maximal
  frame := X.frame
  margin := h.threshold ▸ h.single.margins.degree
  far := h.threshold.trans_le o.separated.2
  sign q hq θ hθ θ' hθ' :=
    (h.single.chord o.j o.k _ o.mem θ (Or.inl ((o.cap 0).weighted_spec.1 ▸ hθ))
      θ' (Or.inr ((o.cap 1).weighted_spec.1 ▸ hθ')) q hq).2.2
  chord q hq θ hθ θ' hθ' := by
    have he (θ : Sphere) (hθ : θ ∈ (o.cap 0).weighted.cap ∪ (o.cap 1).weighted.cap) :
        θ ∈ (X.system o.j).B (o.ν 0) ∪ (X.system o.j).B (o.ν 1) :=
      hθ.imp (fun h => (o.cap 0).weighted_spec.1 ▸ h) fun h => (o.cap 1).weighted_spec.1 ▸ h
    have h₁ := h.single.chord o.j o.k _ o.mem θ (he θ hθ) θ' (he θ' hθ') q hq
    exact ⟨h₁.1,h₁.2.1⟩
  X := Xo
  Y := Yo
  geometry m := (h.caps (o.cap m)).geometry
  centres := h.centres o
  normal m := (h.caps (o.cap m)).normal

/-- The opposite order of the pair gives the same records with the centres exchanged. -/
theorem pair_swap (o : PairChoice X) : h.pair o.swap = (h.pair o).swap := rfl

/-- The records of a pair use the centres, the angular weights, the closed caps, the masses and the
datum of the prefix, and the amplitude `f = χ₀τ(b-1)^p` with the size `e = ηκ^p`. -/
theorem pair_spec (o : PairChoice X) (m : Fin 2) (q : Event) (θ : Sphere) :
    (h.pair o).ν m = o.ν m ∧ (h.pair o).η m = (X.system o.j).η (o.ν m) ∧
    (h.pair o).B m = (X.system o.j).B (o.ν m) ∧
    (h.pair o).γ m = (X.system o.j).γ o.h (o.ν m) ∧ (h.pair o).spectral.v = o.h ∧
    (h.pair o).symbol.f q θ = X.f o.r q θ ∧ (h.pair o).symbol.e = X.e o.r ∧
    (h.pair o).gap = ‖(o.ν 0 : Space) - o.ν 1‖ :=
  ⟨rfl,rfl,(o.cap m).weighted_spec.1,(o.cap m).weighted_spec.2.2.1,rfl,rfl,rfl,rfl⟩

include h in
/-- On the product of the closed caps `q = g_t(N,N') - 1 = -|N-N'|²/2` is negative, by the unit
length of the normals and the lower chord bound. -/
theorem q_neg (o : PairChoice X) {q : Event} (hq : q.1 ∈ Icc 0 S) {θ θ' : Sphere}
    (hθ : θ ∈ (X.system o.j).B (o.ν 0)) (hθ' : θ' ∈ (X.system o.j).B (o.ν 1)) :
    Canonical.q X.phase q θ θ' = -(X.datum.slab.length q (X.N q θ - X.N q θ') ^ 2 / 2) ∧
      ‖(o.ν 0 : Space) - o.ν 1‖ / (2 * κ.K) ≤ X.datum.slab.length q (X.N q θ - X.N q θ') ∧
      Canonical.q X.phase q θ θ' < 0 := by
  have h₁ := (h.pair o).across_caps hq ((o.cap 0).weighted_spec.1.symm ▸ hθ)
    ((o.cap 1).weighted_spec.1.symm ▸ hθ')
  exact ⟨h₁.2.1,h₁.1,h₁.2.2.1⟩

end ProductField

/-! ### The product measures -/

namespace PairChoice

variable (o : PairChoice X)

/-- The closed annular cap `𝒜_σ = {ξ ∈ 𝒜_Λ : ξ/|ξ| ∈ B_σ}` of the centre `σ`. -/
def annularCap (m : Fin 2) : Set Space :=
  {ξ | ξ ∈ Spectral.annulus ((2:ℝ) ^ o.j) ∧ unit ξ ∈ (X.system o.j).B (o.ν m)}

/-- The integral of `e^{iΦ} B` with the datum product `η_ν h₀(ξ) conj (η_ν' h₀(ξ'))` over the
product of the frequencies and a measure `μ` on the slab. -/
def pairing (μ : Measure Event) (B : Event → Space × Space → ℂ) : ℂ :=
  CapInputs.pairing X.phase ((X.system o.j).η (o.ν 0)) ((X.system o.j).η (o.ν 1)) o.h μ B

/-- The slice measure `dμ_t` as a measure on the time face `Σ_t` of the slab. -/
def timeFace (X : SignedPrefix C S η) (t : ℝ) : Measure Event :=
  (X.sliceMeasure t).map (Prod.mk t)

/-- The pairing is the integral over the product `𝒜_ν × 𝒜_ν'` of the restricted Lebesgue measures.
The inner integral is zero at a point where the integrand is not absolutely integrable. -/
theorem pairing_eq (μ : Measure Event) (B : Event → Space × Space → ℂ) : o.pairing μ B =
    ∫ q, (∫ z, Complex.exp (Complex.I *
        ↑(‖z.1‖ * X.phase.phase (unit z.1) q - ‖z.2‖ * X.phase.phase (unit z.2) q)) *
      ((((X.system o.j).η (o.ν 0) (unit z.1) * (X.system o.j).η (o.ν 1) (unit z.2) : ℝ) : ℂ) *
        (o.h z.1 * conj (o.h z.2)) * B q z)
      ∂(volume.restrict (o.annularCap 0)).prod (volume.restrict (o.annularCap 1))) ∂μ := by
  refine integral_congr_ae (.of_forall fun q => ?_)
  change (∫ z, CapInputs.pairDensity X.phase _ _ o.h B q z) = _
  rw [Measure.prod_restrict]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
  have hw (m : Fin 2) (ξ : Space) (hξ : ξ ∉ o.annularCap m) :
      o.h ξ = 0 ∨ (X.system o.j).η (o.ν m) (unit ξ) = 0 := by
    by_contra! hn
    refine hξ ⟨?_,by_contra fun h₁ => hn.2 ((X.system o.j).η_off (o.cap m).centre h₁)⟩
    exact (by_contra fun h₁ => hn.1 (o.datum.off ξ fun h₂ => h₁ h₂) :
      ξ ∈ (X.system o.j).cell ((X.system o.j).Ω o.k)).1
  have hz' : z.1 ∉ o.annularCap 0 ∨ z.2 ∉ o.annularCap 1 := not_and_or.mp hz
  rcases hz' with h₁ | h₁
  · rcases hw 0 z.1 h₁ with h₂ | h₂ <;>
      simp [CapInputs.pairDensity,CapInputs.pairWeight,h₂]
  · rcases hw 1 z.2 h₁ with h₂ | h₂ <;>
      simp [CapInputs.pairDensity,CapInputs.pairWeight,h₂]

/-- In the opposite order the pairing is the conjugate one with the symbol evaluated anew. -/
theorem pairing_swap (μ : Measure Event) (B : Event → Space × Space → ℂ) :
    conj (o.pairing μ B) = o.swap.pairing μ fun q z => conj (B q z.swap) :=
  CapInputs.pairing_conj

/-- The pairing is the one of the scalar cap pair of field (4). -/
theorem pairing_pair (h : ProductField κ X Xo Yo lo hi) (μ : Measure Event)
    (B : Event → Space × Space → ℂ) : (h.pair o).pairing μ B = o.pairing μ B := rfl

/-- On the time faces the integral is taken with the slice measure `dμ_t`. -/
theorem pairing_face (t : ℝ) (B : Event → Space × Space → ℂ) :
    o.pairing (timeFace X t) B = ∫ x, CapInputs.pairSection X.phase ((X.system o.j).η (o.ν 0))
      ((X.system o.j).η (o.ν 1)) o.h B (t,x) ∂X.sliceMeasure t :=
  CapInputs.pairing_slice t

end PairChoice
end Curvature.Aggregation
