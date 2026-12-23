import Curvature.Aggregation.PrefixData.Witnesses
import Curvature.Aggregation.Prepared.Choices
import Curvature.Aggregation.Prepared.SameBuffers
import Curvature.Aggregation.Single.Field
import Curvature.Optical.Buffer.Assembly.Input
import Curvature.Optical.Buffer.CapSystems

/-!
# Field (1) of a prepared prefix, angular and buffered estimates

Definition `st:angular:sectors`. The datum is an input of the angular assembly on the product of the
signed prefix, with the pair `(u₋,u₊)`, the cap input `(O,g_in,qk_in)` and the actual size `ε`, and
one split of the shear. At every frequency `2^j` it gives a record of `st:fd115-2:notation` with the
same prepared buffer and the aperture `c_*` of the caps. The four groups of estimates are required
at numbers which are fixed before the prefix. By the antipodal identity both increasing branches of
the prefix are the phase `u₋` of the buffer.
-/

open MeasureTheory Set
open scoped ContDiff ENNReal Manifold
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Initial.Annulus (Parameters)
open Initial.SignedChart (argument argument_minus argument_plus)
open Optical.AngularGeometry
open Optical.Buffer (AngularCap AssemblyInput SamePhase SameSlab SliceFrame aperture)
open Optical.NormalData (Sign minus plus)
open Spectral (annulus Datum)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- **Definition** `st:angular:sectors`, the datum. All its objects belong to the product, the
phases, the cap and the size of the given signed prefix. The choices `C` fix the seed, the radius
`R_* = R` and the cutoff `ι = χ₀`. -/
structure SectorDatum (C : OpticalChoices p) {S η : ℝ} (X : SignedPrefix C.toPrefixChoices S η)
    (h : ℝ) where
  /-- The input of `st:fm115-2:assembly-input` with its prepared buffer at `h_br = h`, the common
  upper size `η` and the actual size `ε = ‖g_in - I‖_{H²(B₁)} + ‖k_in‖_{H¹(B₁)}`. It contains the
  initial lapse, the broad record and the sharp graphs on the same product. -/
  input : AssemblyInput C.assembly S h η X.inputSize
  /-- The cap input of the buffer is `(O,g_in,qk_in)`. -/
  cap_eq : input.buffer.cap = X.signedCap
  /-- The buffer has the lapse and the metric of the prefix, and its signed pair is `(u₋,u₊)`. -/
  slab : SameSlab input.buffer.slab X.datum.slab
  phases : ∀ t ∈ Icc 0 S, ∀ (x : Space) (θ : Sphere),
    input.buffer.u (t,x,θ) = X.datum.u minus (t,x,θ) ∧
      input.buffer.plus (t,x,θ) = X.datum.u plus (t,x,θ)
  /-- The representatives `X = U` and `Z = iV` of the split `(X,V) = (𝔻₂+i)⁻¹F_τ`. -/
  U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ
  Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ

namespace SectorDatum

variable {C : OpticalChoices p} {S η h : ℝ} {X : SignedPrefix C.toPrefixChoices S η}
    (D : SectorDatum C X h)

/-- The record of `st:fd115-2:notation` at the frequency `Λ = 2^j`. It is formed from the prepared
buffer of the datum, from `r_*` and the aperture `c_*` of the caps and from the list `𝓕` and the
upper diameter `d_in` of the tests. -/
def record (T : AngularTests) (j : ℕ) :
    AngularCap C.assembly.toPreparation (C.capChoices T) S h η C.assembly.I₀ C.caps.c j where
  toPreparedBuffer := D.input.buffer
  η_pos := D.input.size.1
  size_le := D.input.capSize.trans (min_le_right _ _)
  cs_mem := C.aperture_mem.1

/-- The requirements of `st:angular:sectors` at the thresholds and bounds of the tests `T`. All
groups use the same buffer, angles, levels and powers, and the shear estimates concern the
representatives of the datum. Several lists of powers have separate tests. -/
structure Estimates (T : AngularTests) : Prop where
  /-- `d₀ ≤ d_in` and `c_* ≤ c_{*,ang}`. -/
  admits : C.Admits T
  /-- `h_br = h ≤ h_*` and `η ≤ η_ang`. -/
  chart : h ≤ T.h
  size : η ≤ T.η
  /-- Group (1), the localized shear estimates on the full product. -/
  shear : D.input.buffer.ShearBounds C.χ₀ D.U η T.shear D.Z
  /-- Group (2), the cutoff torsion with one constant `C_half` at every level. -/
  heat : ∀ j, (D.record T j).HeatEstimates T.half
  /-- Group (3), the symbols and their increments for all `0 < r ≤ c_F`. -/
  symbols : ∀ j, (D.record T j).SymbolEstimates T.sym T.weight
  /-- Group (4), the fixed-time and the centre-ray estimates. -/
  fixed : ∀ j, (D.record T j).FixedEstimates T.fixed T.B₀
  rays : ∀ j, (D.record T j).RayEstimates T.ray T.C₁ T.Kr

end SectorDatum

/-- **Definition** `st:angular:sectors`. Field (1) holds for a signed prefix if there is a datum
with some chart size `h_br` which satisfies the requirements at the common choices. -/
def SectorField (C : OpticalChoices p) {S η : ℝ} (X : SignedPrefix C.toPrefixChoices S η) : Prop :=
  ∃ (h : ℝ) (D : SectorDatum C X h), D.Estimates C.tests

namespace SectorDatum

variable {C : OpticalChoices p} {S η h : ℝ} {X : SignedPrefix C.toPrefixChoices S η}
    (D : SectorDatum C X h) {T T' : AngularTests}

/-! ### The common product, pair and frame -/

include D in
/-- The antipodal identity `u₋(t,x,ω) = -u₊(t,x,-ω)` of the prefix. -/
theorem reflection {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) (θ : Sphere) :
    X.datum.u minus (t,x,θ) = -X.datum.u plus (t,x,-θ) := by
  rw [← (D.phases t ht x θ).1,← (D.phases t ht x (-θ)).2]
  exact D.input.buffer.pair t ht x θ

include D in
/-- Both increasing-time branches `u₋(t,x,ω)` and `-u₊(t,x,-ω)` are the phase `u₋`. -/
theorem branches (σ : Sign) {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) (θ : Sphere) :
    (increasing X.datum σ).u (t,x,θ) = X.datum.u minus (t,x,θ) := by
  rcases Optical.NormalData.signs σ with rfl | rfl
  · exact (increasing_plus X.datum _).trans (D.reflection ht x θ).symm
  · exact increasing_minus X.datum _

/-- The phase of the buffer has the values of both increasing branches on the same metric. -/
theorem same (σ : Sign) : SamePhase D.input.buffer.phase (increasing X.datum σ) where
  slab := D.slab
  phase t ht x θ := (D.phases t ht x θ).1.trans (D.branches σ ht x θ).symm

/-- The phase of the buffer has the values of the phase of the prefix. -/
theorem samePhase : SamePhase D.input.buffer.phase X.phase := D.same X.branch

/-- The adapted frame of the prepared buffer on the slab of the prefix. -/
def frame : SliceFrame X.datum.slab := D.input.buffer.frame.transfer D.slab

/-- The frame satisfies the buffer field (3) on the slab of the prefix. -/
theorem frame_small : D.frame.Small η :=
  D.input.buffer.frame.transfer_small D.slab D.input.buffer.small

/-- The broad record and the sharp graphs live on the product of the prefix, with the same frame and
the same signed phases. -/
theorem product : SameSlab D.input.broad.slab.product X.datum.slab ∧
    ∀ t ∈ Icc 0 S, ∀ x : Space,
      (∀ i, D.input.broad.slab.frame (t,x) i = D.frame.vec i (t,x)) ∧
      (∀ (σ : Sign) (θ : Sphere), D.input.broad.u σ (t,x,θ) = X.datum.u σ (t,x,θ)) ∧
      ∀ (σ : Sign) (w : Sphere), let G := D.input.graph.branch σ w
        G.d.ambient.n (t,x) = X.datum.slab.n (t,x) ∧ G.d.ambient.h t = X.datum.slab.h t ∧
          G.u (t,x) = X.datum.u σ (t,x,w) := by
  refine ⟨D.input.product.trans D.slab,fun t ht x => ⟨fun i => ?_,fun σ θ => ?_,fun σ w =>
    ⟨(D.input.graph.lapse σ w t ht x).trans (D.slab.lapse (t,x) ht),
      (D.input.graph.metric σ w t ht).trans (D.slab.slices t ht),?_⟩⟩⟩
  · exact (D.input.frame t ht x i).trans
      (D.input.buffer.frame.transfer_vec D.slab (q := (t,x)) ht i).symm
  · obtain ⟨h₁,h₂⟩ := D.input.phases t ht x θ
    obtain ⟨h₃,h₄⟩ := D.phases t ht x θ
    rcases Optical.NormalData.signs σ with rfl | rfl
    exacts [h₂.trans h₄,h₁.trans h₃]
  · obtain ⟨h₃,h₄⟩ := D.phases t ht x w
    rcases Optical.NormalData.signs σ with rfl | rfl
    exacts [(D.input.graph.decreasing w t ht x).trans h₄,
      (D.input.graph.increasing w t ht x).trans h₃]

/-! ### The estimates -/

/-- The four groups are the angular estimates of the records at all frequencies. -/
theorem Estimates.angular {D : SectorDatum C X h} (H : D.Estimates T) (j : ℕ) :
    PrefixData.AngularEstimates T (D.record T j) where
  shear := ⟨T.shear_pos,D.U,D.Z,by
    change D.input.buffer.ShearBounds C.assembly.ι D.U η T.shear D.Z
    rw [C.cutoff_eq]
    exact H.shear⟩
  heat := H.heat j
  symbols := H.symbols j
  fixed := H.fixed j
  rays := H.rays j

/-- Conversely the angular estimates of the records and the bounds of the split give field (1). -/
theorem estimates_of_angular (h₁ : C.Admits T) (h₂ : h ≤ T.h) (h₃ : η ≤ T.η)
    (hs : D.input.buffer.ShearBounds C.χ₀ D.U η T.shear D.Z)
    (H : ∀ j, PrefixData.AngularEstimates T (D.record T j)) : D.Estimates T where
  admits := h₁
  chart := h₂
  size := h₃
  shear := hs
  heat j := (H j).heat
  symbols j := (H j).symbols
  fixed j := (H j).fixed
  rays j := (H j).rays

/-- For two lists the separate requirements imply the ones of the common minima on the caps, the
chart size and the size. -/
theorem Estimates.minima {D : SectorDatum C X h} (H : D.Estimates T) (H' : D.Estimates T') :
    C.Admits (T.common T') ∧ h ≤ min T.h T'.h ∧ η ≤ min T.η T'.η :=
  ⟨(C.admits_common T T').mpr ⟨H.admits,H'.admits⟩,le_min H.chart H'.chart,le_min H.size H'.size⟩

/-- The cap of the record at the centre ν is the cap `B_ν` of the prefix with the radius
`δ = c_*Λ^{-1/2} ≤ c_F`. -/
theorem radius (T : AngularTests) (j : ℕ) (ν : Sphere) :
    ((D.record T j).spectral ν).δ = C.caps.δ j ∧
      ((D.record T j).spectral ν).cap = (X.system j).B ν ∧
      C.caps.δ j ∈ Ioc 0 (aperture C.assembly.toPreparation C.assembly.I₀) := by
  have h₁ := (D.record T j).spectral_spec ν
  have h₂ : ((D.record T j).spectral ν).δ = C.caps.δ j := h₁.2.1
  refine ⟨h₂,Set.ext fun θ => ?_,?_⟩
  · rw [(X.system j).mem_B,(D.record T j).mem_cap,h₂]
  · rw [← h₂]
    exact ⟨h₁.2.2.1,h₁.2.2.2.1.trans h₁.2.2.2.2.1⟩

/-- The partitioned cap estimates for the cap systems of the prefix. For every centre and every
annular datum f the fixed-time estimates, also at `t = 0,S`, and the centre-ray estimates hold for
the input `η_νf` with the original spectral mass `γ_ν(f)`. The supported versions are the fields
`fixed` and `rays`. -/
theorem Estimates.system {D : SectorDatum C X h} (H : D.Estimates T) (j : ℕ) {ν : Sphere}
    (hν : ν ∈ (X.system j).Γ) {f : Space → ℂ} (d : Datum (annulus (2^j)) f) :
    let K := D.record T j
    let F := K.systemFamily (X.system j) ν f
    (K.FixedBounds T.fixed T.B₀ ν F ((X.system j).γ f ν) ∧
      K.SquareBounds T.fixed T.B₀ ν F ((X.system j).γ f ν)) ∧
      K.RayBounds T.ray T.C₁ T.Kr ν F ((X.system j).γ f ν) :=
  ⟨(H.fixed j).caps rfl (X.system j) hν d,(H.rays j).caps rfl (X.system j) hν d⟩

end SectorDatum
end Curvature.Aggregation
