import Curvature.Aggregation.PreparedPrefix.Connection
import Curvature.Aggregation.Prepared.SameBuffers
import Curvature.Optical.Buffer.CapEstimates

/-!
# The hypotheses of the passage from the angular to the physical estimates

For Lemma `st:fd147-1:angular`. The data of `st:fm147-2:physical-data` up to and including field (1)
form one structure and the requirements of field (2) with `h_br = h` form a predicate. Together they
are a datum of that definition. On the branch `u₋` a prepared buffer has the signed cap, the pair
and the frame of the datum, `R_* = R`, `ι = χ₀` and the radius bound `c_F` of the fixed choices. At
every `j ≥ 0` it gives the record of `st:fd115-2:notation` with `r_*,d_in,c_*` and the powers
`-3,…,3`. On the closed slab the phase, `b`, `N`, `L`, `τ` and the measures of the buffer are the
ones of the prefix, the angular scalar is `b⁻¹τ = -c`, and `c = □u`.
-/

open MeasureTheory Set
open scoped ENNReal Manifold
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Initial.Annulus (Parameters)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (AngularCap Preparation PreparedBuffer SamePhase SameSlab SameValues SliceFrame
  aperture)
open Optical.Lapse.FixedExterior (Envelope ExteriorBounds)
open Optical.NormalData (Sign minus plus)
open Optical.PhaseSlab (sliceVolume)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-! ### The data and the requirements of field (2) -/

/-- The data of Definition `st:fm147-2:physical-data` up to and including field (1). -/
structure PhysicalInput (C : PhysicalChoices p) (S η : ℝ) extends
    SignedPrefix C.toPrefixChoices S η where
  M : ℝ
  C₀ : ℝ
  ϵ : ℝ
  one_le_M : 1 ≤ M
  one_le_C₀ : 1 ≤ C₀
  ϵ_pos : 0 < ϵ
  η_eq : η = C₀ * M * ϵ
  branch_eq : branch = minus
  frame : SliceFrame datum.slab
  input_le : toSignedPrefix.inputSize ≤ ϵ
  E : ℤ → ℝ
  envelope : Envelope C.R₀ (C.Ke * η) E
  exterior : ExteriorBounds datum.slab (normalEnd C.R₀) (datum.u minus) C.Ke C.R₀ E

namespace PhysicalInput

variable {C : PhysicalChoices p} {S η h : ℝ} (D : PhysicalInput C S η)

/-- Field (2) of Definition `st:fm147-2:physical-data` with `h_br = h`. The bound of the aperture
is a condition on the fixed choices, and `c = □u = -b⁻¹τ` holds for every signed prefix. -/
structure Tests (h : ℝ) : Prop where
  distortion : h ≤ C.tests.h
  reflection : ∀ t ∈ Icc 0 S, ∀ (x : Space) (θ : Sphere),
    D.datum.u minus (t,x,θ) = -D.datum.u plus (t,x,-θ)
  connection : ∀ i k l : Fin 3, ∀ t ∈ Icc 0 S,
    eLpNorm (fun x => frameEntry D.frame i k l (t,x)) 2 (sliceVolume D.datum.slab t) +
      eLpNorm (fun x => D.datum.slab.length (t,x) (D.datum.slab.grad (t,x)
        (frameEntry D.frame i k l))) 2 (sliceVolume D.datum.slab t) ≤ ENNReal.ofReal η
  bounds : η ≤ C.tests.ηsym → D.toSignedPrefix.SymbolBounds C.tests.phys

/-- The data with field (2) are a datum of Definition `st:fm147-2:physical-data`. -/
def complete {D : PhysicalInput C S η} (H : D.Tests h) : PhysicalData C S η where
  __ := D
  distortion := h
  distortion_le := H.distortion
  reflection := H.reflection
  connection := H.connection
  bounds := H.bounds

/-- Conversely the data up to field (1) of a datum satisfy the requirements of field (2). -/
theorem complete_surjective (Y : PhysicalData C S η) :
    ∃ (D : PhysicalInput C S η) (H : D.Tests Y.distortion), complete H = Y :=
  ⟨{ Y with },⟨Y.distortion_le,Y.reflection,Y.connection,Y.bounds⟩,rfl⟩

/-- The increasing phase of the prefix is `u₋`. -/
theorem phase_eq (q : ℝ × Space) (θ : Sphere) :
    D.phase.u (q.1,q.2,θ) = D.datum.u minus (q.1,q.2,θ) := by
  rw [SignedPrefix.phase,D.branch_eq]
  exact increasing_minus D.datum (q.1,q.2,θ)

/-! ### The prepared buffer -/

/-- The prepared buffer of Lemma `st:fd147-1:angular` with the chart size `h_br = h`. It has the
cap `(O,g_in,qk_in)`, the slab, the pair `(u₋,u₊)` and the frame of the datum at the times of
`[0,S]`, with `R_* = R`, `ι = χ₀` and the common upper size `η`. The number `c_F` of its records is
the one of the fixed choices. -/
structure Buffer (h : ℝ) where
  P : Preparation p
  radius_eq : P.R = C.R
  cutoff_eq : P.ι = C.χ₀
  I₀ : ℝ
  aperture_eq : C.tests.cF = aperture P I₀
  buffer : PreparedBuffer P S h η I₀
  cap_eq : buffer.cap = D.signedCap
  slab : SameSlab buffer.slab D.datum.slab
  phases : ∀ t ∈ Icc 0 S, ∀ (x : Space) (θ : Sphere),
    buffer.u (t,x,θ) = D.datum.u minus (t,x,θ) ∧ buffer.plus (t,x,θ) = D.datum.u plus (t,x,θ)
  frame_eq : ∀ i, ∀ q : ℝ × Space, q.1 ∈ Icc 0 S → buffer.frame.E i q = D.frame.E i q

namespace Buffer

variable {D} (K : D.Buffer h)

/-- The actual size of the buffer is the size `ε` of the signed input, and `0 ≤ ε ≤ ϵ ≤ η`. -/
theorem sizes : K.buffer.cap.d.η.toReal = D.inputSize ∧ 0 ≤ D.inputSize ∧ D.inputSize ≤ D.ϵ ∧
    D.ϵ ≤ η := by
  refine ⟨?_,ENNReal.toReal_nonneg,D.input_le,?_⟩
  · rw [K.cap_eq]
    exact D.inputSize_spec.2.2.2
  · have h1 : 1 ≤ D.C₀ * D.M := one_le_mul_of_one_le_of_one_le D.one_le_C₀ D.one_le_M
    have h2 := mul_le_mul_of_nonneg_right h1 D.ϵ_pos.le
    rwa [one_mul,← D.η_eq] at h2

/-- The record of Definition `st:fd115-2:notation` at the frequency `2^j`, with the numbers
`r_*,d_in,c_*` and the powers `-3,…,3` of the fixed choices. -/
def record (j : ℕ) : AngularCap K.P C.capChoices S h η K.I₀ C.caps.c j where
  toPreparedBuffer := K.buffer
  η_pos := D.size.1
  size_le := K.sizes.1.trans_le (K.sizes.2.2.1.trans K.sizes.2.2.2)
  cs_mem := ⟨C.caps.c_mem.1,(C.aperture.trans (min_le_left _ _)).trans_eq K.aperture_eq⟩

/-- The phase of the buffer has the values of the phase of the prefix on the closed slab. -/
theorem samePhase : SamePhase K.buffer.phase D.phase where
  slab := K.slab
  phase t ht x θ := (K.phases t ht x θ).1.trans (D.phase_eq (t,x) θ).symm

include K in
/-- The antipodal identity of the pair on the closed slab. -/
theorem reflection {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) (θ : Sphere) :
    D.datum.u minus (t,x,θ) = -D.datum.u plus (t,x,-θ) := by
  rw [← (K.phases t ht x θ).1,← (K.phases t ht x (-θ)).2]
  exact K.buffer.pair t ht x θ

/-- The null lapse, the normal, the null generator and the expansion of the buffer are the ones of
the prefix, up to both time faces. The angular scalar `b⁻¹τ` is `-c`, also after `d`. -/
theorem fields {q : ℝ × Space} (hq : q.1 ∈ Icc 0 S) (θ : Sphere) :
    K.buffer.b q θ = D.b q θ ∧ K.buffer.N q θ = D.N q θ ∧ K.buffer.phase.L q θ = D.L q θ ∧
      Optical.PhaseSlab.tau K.buffer.phase q θ = D.tau q θ ∧
      Optical.PhaseSlab.amplitude K.buffer.phase q θ = -D.wave q θ ∧
      diff D.time (fun q => Optical.PhaseSlab.amplitude K.buffer.phase q θ) q = -D.dwave q θ := by
  have hK := K.samePhase
  have key (r : ℝ × Space) (hr : r.1 ∈ Icc 0 S) :
      Optical.PhaseSlab.amplitude K.buffer.phase r θ = -D.wave r θ := by
    rw [hK.amplitude hr,D.wave_eq hr,neg_neg]
    rfl
  refine ⟨hK.b hq θ,congrArg Prod.snd (hK.N hq θ),hK.L hq θ,hK.tau hq θ,key q hq,?_⟩
  rw [Optical.Buffer.diff_same (J := D.time) key hq]
  exact fderivWithin_fun_neg (Optical.Buffer.side_unique D.time _ ⟨hq,mem_univ _⟩)

include K in
/-- The connection estimate of field (2) for the frame of the datum. -/
theorem connection (i k l : Fin 3) {t : ℝ} (ht : t ∈ Icc 0 S) :
    eLpNorm (fun x => frameEntry D.frame i k l (t,x)) 2 (sliceVolume D.datum.slab t) +
      eLpNorm (fun x => D.datum.slab.length (t,x) (D.datum.slab.grad (t,x)
        (frameEntry D.frame i k l))) 2 (sliceVolume D.datum.slab t) ≤ ENNReal.ofReal η := by
  let F := K.buffer.frame.transfer K.slab
  have h₁ (x : Space) : frameEntry F i k l (t,x) = frameEntry D.frame i k l (t,x) := by
    have hE (i : Fin 3) : F.E i (t,x) = D.frame.E i (t,x) := K.frame_eq i (t,x) ht
    have hc : Optical.PhaseSlab.covE D.datum.slab (t,x) (F.E k) =
        Optical.PhaseSlab.covE D.datum.slab (t,x) (D.frame.E k) :=
      SameSlab.covE (D := D.datum.slab) (D' := D.datum.slab) (p := (t,x))
        ⟨fun _ _ => rfl,fun _ _ => rfl⟩ ht (K.frame_eq k)
    rw [frameEntry,frameEntry,hE i,hE l,hc]
  have h₂ (x : Space) : D.datum.slab.grad (t,x) (frameEntry F i k l) =
      D.datum.slab.grad (t,x) (frameEntry D.frame i k l) :=
    congrArg (fun f : Space → ℝ => gradient 𝓘(ℝ,Space) (D.datum.slab.h t) f x) (funext h₁)
  have h₃ := SliceFrame.entry_le (K.buffer.frame.transfer_small K.slab K.buffer.small) i k l ht
  refine le_trans (le_of_eq ?_) h₃
  refine congrArg₂ (· + ·) (congrArg (fun f => eLpNorm f 2 (sliceVolume D.datum.slab t))
    (funext fun x => (h₁ x).symm)) (congrArg (fun f => eLpNorm f 2 (sliceVolume D.datum.slab t))
      (funext fun x => ?_))
  exact congrArg (D.datum.slab.length (t,x)) (h₂ x).symm

end Buffer
end PhysicalInput
end Curvature.Aggregation
