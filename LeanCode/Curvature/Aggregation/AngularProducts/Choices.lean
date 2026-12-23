import Curvature.Aggregation.AngularProducts.Slab
import Curvature.Aggregation.PrefixData.Caps
import Curvature.Aggregation.Prepared.Labels

/-!
# The caps and ordered pairs of a signed prefix

Definition `st:angular:products`. The choices of `p`, `j`, `Ω` and of a spectral datum `h₀` on the
cell of `Ω` are the same for all caps. A cap belongs to a centre of `Γ(Ω)`, also if the centre has
no partner, and an ordered pair consists of two separated centres of the same `Γ(Ω)`. The angular
weight, the closed cap of radius `δ = c_* Λ^(-1/2)`, the radial data `(λ/Λ)^ρ h₀` and the mass are
those of the cap system. They give the cap data of the lapse row and of the transport records.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open CapInputs (AnnularDatum ChordCap WeightedCap)
open Initial.Differentiate (unit)
open Optical.NormalData (Event)
open Spectral (Datum)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {S η : ℝ}

/-- The scale `Λ = 2^j`, the exponent `p = r`, the cell `Ω = Ω_k`, and a spectral datum `h₀`,
represented by a Borel function which vanishes off the cell of `Ω` in the annulus. -/
structure SpectralChoice (X : SignedPrefix C S η) where
  j : ℕ
  r : ℕ
  k : Fin C.caps.K₀
  h : Space → ℂ
  datum : Datum ((X.system j).cell ((X.system j).Ω k)) h

/-- A centre `ν ∈ Γ(Ω)` for the choices of `p,j,Ω,h₀`. -/
structure CapChoice (X : SignedPrefix C S η) extends SpectralChoice X where
  ν : Sphere
  mem : ν ∈ (X.system j).centres ((X.system j).Ω k)

/-- An ordered pair `(ν,ν')` of separated centres of `Γ(Ω)` for the choices of `p,j,Ω,h₀`. -/
structure PairChoice (X : SignedPrefix C S η) extends SpectralChoice X where
  ν : Fin 2 → Sphere
  mem : (ν 0,ν 1) ∈ (X.system j).orderedPairs ((X.system j).Ω k)

variable {X : SignedPrefix C S η}

namespace PairChoice

variable (o : PairChoice X)

/-- The two caps of an ordered pair. -/
def cap (m : Fin 2) : CapChoice X where
  toSpectralChoice := o.toSpectralChoice
  ν := o.ν m
  mem := by
    have h := CapSystem.mem_orderedPairs.mp o.mem
    fin_cases m
    exacts [h.1,h.2.1]

/-- The opposite order of a pair. -/
def swap : PairChoice X where
  toSpectralChoice := o.toSpectralChoice
  ν m := o.ν m.rev
  mem := CapSystem.orderedPairs_swap o.mem

theorem swap_swap : o.swap.swap = o := by
  obtain ⟨s,ν,h⟩ := o
  simp only [swap,Fin.rev_rev]

/-- The scaled distance `r = √Λ|ν-ν'|` of the centres is at least `r_*`. -/
theorem separated : o.ν 0 ≠ o.ν 1 ∧
    C.caps.r ≤ √((2:ℝ) ^ o.j) * ‖(o.ν 0 : Space) - o.ν 1‖ := by
  have h := (CapSystem.mem_orderedPairs.mp o.mem).2.2
  refine ⟨h.1,h.2.trans_eq ?_⟩
  rw [Real.sqrt_eq_rpow]
  rfl

end PairChoice

/-- A requirement on all caps in the sense of `st:angular:choices`. -/
theorem everyCap_iff {Q : ℕ → ℕ → (Space → ℂ) → Sphere → Prop} :
    X.EveryCap Q ↔ ∀ s : CapChoice X, Q s.j s.r s.h s.ν :=
  ⟨fun H s => H s.j s.r s.k s.h s.datum s.ν s.mem,
    fun H j r k h d ν hν => H ⟨⟨j,r,k,h,d⟩,ν,hν⟩⟩

/-- A requirement on all ordered pairs in the sense of `st:angular:choices`. -/
theorem everyPair_iff_choice {Q : ℕ → ℕ → (Space → ℂ) → Sphere → Sphere → Prop} :
    X.EveryPair Q ↔ ∀ o : PairChoice X, Q o.j o.r o.h (o.ν 0) (o.ν 1) :=
  ⟨fun H o => H o.j o.r o.k o.h o.datum _ o.mem,
    fun H j r k h d o ho => H ⟨⟨j,r,k,h,d⟩,![o.1,o.2],ho⟩⟩

/-- Without separated pairs there is no requirement on pairs, and the caps are unchanged. -/
theorem pairChoice_empty (H : ∀ j k, (X.system j).orderedPairs ((X.system j).Ω k) = ∅) :
    IsEmpty (PairChoice X) :=
  ⟨fun o => by have h := o.mem; rw [H] at h; exact Finset.notMem_empty _ h⟩

/-! ### The data of a cap -/

/-- The annular datum `h₀` at the scale `Λ = 2^j` with the aperture `c_*`. -/
def SpectralChoice.annular (s : SpectralChoice X) : AnnularDatum where
  j := s.j
  c := C.caps.c
  c_pos := C.caps.c_mem.1
  c_le := C.caps.c_mem.2.trans (by norm_num)
  v := s.h
  borel := s.datum.borel
  square := s.datum.square
  annular ξ hξ := s.datum.off ξ fun h => hξ ⟨h.1.1,h.1.2⟩

namespace CapChoice

variable (s : CapChoice X)

theorem centre : s.ν ∈ (X.system s.j).Γ := ((X.system s.j).mem_centres.mp s.mem).1

/-- The centre with its angular weight `η_ν`. -/
def weighted : WeightedCap s.annular where
  ν := s.ν
  η := (X.system s.j).η s.ν
  borel_η := (X.system s.j).borel s.ν s.centre
  mem_η := (X.system s.j).mem s.ν s.centre
  off_cap θ hθ := (X.system s.j).η_off s.centre fun h => hθ (by
    rw [CapSystem.B,(C.caps.δ_eq s.j).1] at h
    exact h)

/-- The closed cap `B_ν`, its radius and its mass `γ_ν` are those of the cap system. -/
theorem weighted_spec : s.weighted.cap = (X.system s.j).B s.ν ∧
    s.weighted.datum.δ = C.caps.δ s.j ∧
    s.weighted.γ = (X.system s.j).γ s.h s.ν ∧
    s.weighted.γ = √(∫ ξ, (X.system s.j).η s.ν (unit ξ) * ‖s.h ξ‖ ^ 2) :=
  ⟨congrArg (closedBall s.ν) (C.caps.δ_eq s.j).1.symm,(C.caps.δ_eq s.j).1.symm,
    ((X.system s.j).γ_eq s.centre s.datum).symm,rfl⟩

/-- The radial data `h_ρ = (λ/Λ)^ρ h₀` vanish off the cell, in particular off the annulus. -/
theorem radial (a : ℤ) (ξ : Space) :
    s.weighted.datum.h a ξ = ((‖ξ‖ / (2:ℝ) ^ s.j) ^ a : ℝ) * s.h ξ ∧
      (ξ ∉ (X.system s.j).cell ((X.system s.j).Ω s.k) → s.weighted.datum.h a ξ = 0) := by
  refine ⟨rfl,fun h => ?_⟩
  change ((‖ξ‖ / (2:ℝ) ^ s.j) ^ a : ℝ) * s.h ξ = 0
  rw [s.datum.off ξ h,mul_zero]

/-- The chord bound `|N_ω - N_ν| ≤ K|ω - ν|` on the closed cap and the closed slab. -/
def Chord (K : ℝ) : Prop := ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ ∈ (X.system s.j).B s.ν,
  X.datum.slab.length q (X.N q θ - X.N q s.ν) ≤ K * ‖(θ : Space) - s.ν‖

variable {s} in
theorem Chord.mono {K K' : ℝ} (h : s.Chord K) (hK : K ≤ K') : s.Chord K' := fun q hq θ hθ =>
  (h q hq θ hθ).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))

/-- The cap of the lapse row and of the pair records, with the chord constant `K`. -/
def chordCap {K : ℝ} (hK : 1 ≤ K) (h : s.Chord K) : ChordCap X.charted s.annular K where
  toWeightedCap := s.weighted
  one_le := hK
  chord q hq θ hθ := h q hq θ (s.weighted_spec.1 ▸ hθ)

/-- The cap of the transport record, with the same centre, weight and datum. -/
def transportCap {K : ℝ} (hK : X.ComparedAt K) (h : s.Chord K) :
    TransportCap.Cap (X.transportAt hK) where
  toDatum := s.weighted.datum
  j := s.j
  dyadic := rfl
  chord q hq θ hθ := h q hq θ (s.weighted_spec.1 ▸ hθ)

end CapChoice

/-- The centres of the cells give caps which cover the sphere at every scale. -/
theorem exists_capChoice (j r : ℕ) (θ : Sphere) : ∃ s : CapChoice X, s.j = j ∧ s.r = r ∧
    θ ∈ (X.system j).Ω s.k ∧ θ ∈ (X.system j).B s.ν := by
  obtain ⟨k,hk,-⟩ := ((X.system j).macrocaps θ).1
  obtain ⟨ν,hν,hB⟩ := (X.system j).exists_centre θ
  exact ⟨⟨⟨j,r,k,0,⟨measurable_const,fun _ _ => rfl,MemLp.zero⟩⟩,ν,
    (X.system j).mem_centres.mpr ⟨hν,θ,hB,hk⟩⟩,rfl,rfl,hk,hB⟩

end Curvature.Aggregation
