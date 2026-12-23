import Curvature.Connection.Equations.First
import Curvature.LowReference.ReferenceProduct
import Curvature.Recovery.CapSetting
import Curvature.Recovery.Datum.Quantities
import Curvature.Recovery.Order.SpatialData
import Curvature.Recovery.TemporalVector
import Curvature.ReferenceLapse.Low.Hessian

/-!
# Low estimates and recovery norms on a normal product

Definition `st:fd179-1:low`. The three fields (a), (b), (c) are separate structures on a framed
product, since (a), (b) and (c) are established separately and some statements use only two of
them. By `FramedProduct.reference` the product is a reference slab, and `time_time` is the
identity `T²B = H_sc - G`. The arrays have one index raised, which only changes signs of rows and
therefore no norm. The last part contains the recovery quantities on a closed cut.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.LowReference

open Connection (Setting)
open Green (Covector WeakDifferential covectorLength)
open Harmonic (X volumeMeasure)
open LeafInverse (LeafEquation)
open Recovery
open ReferenceLapse (tensorH1)

/-! ### Scalar estimates on a leaf -/

/-- Field (c) of `st:fd179-1:low` on one leaf with the labels `X = ℝ³`. The input (E2) is the
field `bounds.second` of (LB2). -/
structure LeafEstimates {b : BilinearField 𝓘(ℝ,X) X} (hb : IsRiemannian 𝓘(ℝ,X) b)
    (F : LeafInverse.Frame b) (K : ℝ) : Prop where
  /-- (LB2) of `st:universal-order:setting`, including (E2) -/
  bounds : ScalarBounds hb F K
  /-- (S) of `st:remainder-flux:setting` -/
  sobolev : SobolevInput hb K
  /-- (E3) of `st:remainder-flux:setting` -/
  second : SecondOrderInput hb F K 2
  /-- (b) of `st:fm177-1:cap-setting` -/
  cap : CapInequalities hb F K K
  /-- the two scalar Sobolev premises of `st:fd176-1:product` -/
  weak : WeakSobolev hb K K
  /-- the energy identity for a weak solution of `Δu = f` -/
  energy : ∀ (u : X → ℝ) (q : Covector X) (f : X → ℝ), WeakDifferential hb univ u q →
    MemLp u 6 (volumeMeasure hb) → MemLp (covectorLength b q) 2 (volumeMeasure hb) →
    MemLp f (6/5) (volumeMeasure hb) → LeafEquation F hb 0 q f 0 →
    ∫ x, covectorLength b q x ^ 2 ∂volumeMeasure hb = -∫ x, u x * f x ∂volumeMeasure hb
  /-- the gradient bound for a weak solution of `Δu = f` -/
  gradient : ∀ (u : X → ℝ) (q : Covector X) (f : X → ℝ), WeakDifferential hb univ u q →
    MemLp u 6 (volumeMeasure hb) → MemLp (covectorLength b q) 2 (volumeMeasure hb) →
    MemLp f (6/5) (volumeMeasure hb) → LeafEquation F hb 0 q f 0 →
    MemLp f (3/2) (volumeMeasure hb) →
    eLpNorm (covectorLength b q) 2 (volumeMeasure hb) +
        eLpNorm (covectorLength b q) 3 (volumeMeasure hb) ≤
      ENNReal.ofReal K * (eLpNorm f (6/5) (volumeMeasure hb) + eLpNorm f (3/2) (volumeMeasure hb))

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}

/-! ### The source of the wave equation -/

section Source

variable (C : Setting I g t) (B : Cartan.Potential I M)

/-- The array `H_sc = Δ_g B + a_i e_i B` of the entries of the potential. -/
def scalarSource (p : M) (a : Fin 3 × Fin 4 × Fin 4) : ℝ :=
  C.lap (fun q => matrices B.B q a) p + C.dotA (fun q => matrices B.B q a) p

/-- The identity `T²B = H_sc - G` with `G = □B`, at every point. -/
theorem time_time (p : M) (a : Fin 3 × Fin 4 × Fin 4) :
    time C (time C (matrices B.B)) p a =
      scalarSource C B p a - waveField C (matrices B.B) p a := by
  have h := C.wave_splitting (f := fun q => matrices B.B q a) (B.smooth a.1 a.2.1 a.2.2) p
  have hw : waveField C (matrices B.B) p a = C.box (fun q => matrices B.B q a) p := rfl
  have ht : time C (time C (matrices B.B)) p a = C.T (C.T fun q => matrices B.B q a) p := rfl
  rw [hw,ht,h,scalarSource]
  ring

end Source

/-! ### The fields (a) and (b) -/

variable {C : Setting I g t} {a b Λ : ℝ} (P : FramedProduct C a b Λ)

/-- The whole interval of a product as a closed cut. -/
abbrev whole : ClosedCut P.J := .whole P.lt.le rfl

/-- The estimates of field (a) of `st:fd179-1:low`. By `FramedProduct.reference` and
`FramedProduct.lapse_range` the product is a reference slab with lapse in `[1/2,1]`. -/
structure ProductEstimates (K η : ℝ) : Prop where
  /-- the first sum on every leaf -/
  leaf : ∀ s : P.J, P.slab.geometricSize η 0 s +
      tensorH1 (C.spatial (P.slab.level s)) (Tensor.ofFormField (C.leafK 𝓘(ℝ,X) (P.leaf s))) +
      P.slab.leaves.meet (secondField C) [3,6] s + P.slab.leaves.slice 2 (curvatureField C) s +
      P.slab.leaves.meet (spatialField C) [2,3,6] s +
      P.slab.leaves.slice 2 (full C (spatialField C)) s +
      P.slab.leaves.meet (connectionField C) [4,6] s +
      P.slab.leaves.meet (accelerationField C) [2,3,6,⊤] s +
      P.slab.leaves.slice 3 (grad C (accelerationField C)) s +
      P.slab.leaves.slice 3 (time C (accelerationField C)) s +
      P.slab.leaves.meet (grad C (single (lapse I g t))) [2,⊤] s +
      P.slab.leaves.meet (grad C (lapseField C)) [2,3] s ≤ ENNReal.ofReal (K * η)
  /-- the norms of `A₀` on every leaf -/
  temporal : ∀ s : P.J, P.slab.leaves.meet (temporalField C) [4,6] s +
      P.slab.leaves.meet (grad C (temporalField C)) [2,3] s +
      P.slab.leaves.slice (3/2) (jet C 2 (temporalField C)) s ≤ ENNReal.ofReal (K * η ^ 2)
  /-- the mixed norms of `A₀` -/
  mixed : P.slab.leaves.mixed 2 ⊤ (temporalField C) +
      P.slab.leaves.mixed 2 (42/13) (time C (temporalField C)) +
      P.slab.leaves.mixed 2 (14/9) (grad C (time C (temporalField C))) ≤
    ENNReal.ofReal (K * η ^ 2)

variable (B : Cartan.Potential I M)

/-- The second norm of the covariant Hessian of a function on a leaf. -/
def hessianSize (f : M → ℝ) (s : P.J) : ℝ≥0∞ :=
  eLpNorm (fun x => (C.spatial (P.slab.level s)).tensorNorm (Tensor.hessian Initial.basis
    (C.spatial (P.slab.level s)).toSmoothMetric (fun y => f (P.leaf s y)) x)) 2
      (volumeMeasure (C.spatial (P.slab.level s)))

/-- The estimates of field (b) of `st:fd179-1:low` with `G = □B` and
`H_sc = Δ_g B + a_i e_i B`. The identity `T²B = H_sc - G` is `time_time`. -/
structure WaveEstimates (K η : ℝ) : Prop where
  /-- the derivatives of the potential on every leaf -/
  leaf : ∀ s : P.J, P.slab.leaves.meet (grad C (matrices B.B)) [2,6] s +
      P.slab.leaves.slice 6 (time C (matrices B.B)) s +
      P.slab.leaves.slice 2 (jet C 2 (matrices B.B)) s +
      P.slab.leaves.slice 2 (grad C (time C (matrices B.B))) s ≤ ENNReal.ofReal (K * η)
  /-- the derivatives of `E₀` on every leaf -/
  error : ∀ s : P.J, P.slab.leaves.meet (grad C (curlError C B.B)) [2,3] s +
      P.slab.leaves.slice (3/2) (jet C 2 (curlError C B.B)) s ≤ ENNReal.ofReal (K * η ^ 2)
  /-- the bounds for each scalar entry -/
  entry : ∀ c : Fin 3 × Fin 4 × Fin 4, ⨆ s : P.J,
      (hessianSize P (fun p => matrices B.B p c) s +
        P.slab.leaves.slice 2 (grad C (time C (single fun p => matrices B.B p c))) s +
        P.slab.leaves.slice 2 (grad C (single fun p => matrices B.B p c)) s) ≤
    ENNReal.ofReal (K * η)
  /-- the bound for `N₀ + S₀` -/
  energy : P.slab.sizeN (whole P) B 0 + P.slab.sizeS (whole P) B 0 ≤ ENNReal.ofReal (K * η)
  /-- the bound for `K₀ + J₀ + ‖G‖_{2,6}` -/
  wave : P.slab.sizeK (whole P) B + P.slab.sizeJ (whole P) B 0 +
      P.slab.leaves.mixed 2 6 (waveField C (matrices B.B)) ≤ ENNReal.ofReal (K * η ^ 2)
  /-- the second norm of `H_sc` -/
  scalar : P.slab.leaves.sup 2 (scalarSource C B) ≤ ENNReal.ofReal (K * η)

/-! ### The low estimates -/

/-- **Definition** `st:fd179-1:low`. The normal product `[0,S] × ℝ³` with `0 < S ≤ 1`, the leaf
metrics between `I/2` and `2I`, the normalized potential, the two phases with all face labels and
the fields (a), (b), (c) at the size `η` with the constant `K`. -/
structure LowEstimates {S : ℝ} (P : FramedProduct C 0 S 2) (B : Cartan.Potential I M)
    (Φ : FaceFamily I g t) (K η : ℝ) : Prop where
  positive : 0 < η
  small : η ≤ 1
  one_le : 1 ≤ K
  /-- `-ΔB = curl A` on compact tests, `B ∈ L⁶` and `dB ∈ L²` on every leaf -/
  normalized : P.slab.Normalized B
  faces : Φ.labels = univ
  /-- (a) -/
  product : ProductEstimates P K η
  /-- (b) -/
  wave : WaveEstimates P B K η
  /-- (c) -/
  leaf : ∀ s : P.J, LeafEstimates (C.spatial (P.slab.level s)) (spatialFrame C (P.slab.level s)) K

end Curvature.LowReference

/-! ### The recovery quantities on a closed cut -/

namespace Curvature.Recovery

open Connection (Setting)
open Harmonic (X)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}

/-- The array `w = T E₀`. -/
abbrev errorRate (C : Setting I g t) (B : Cartan.Potential I M) :
    M → Fin 3 × Fin 4 × Fin 4 → ℝ := time C (curlError C B.B)

variable {C : Setting I g t} {J : Time.Interval} {P : J → Type*}
  [∀ s, TopologicalSpace (P s)] [∀ s, ChartedSpace X (P s)]
  [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)] [∀ s, SecondCountableTopology (P s)]
  [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)] {j : ∀ s, P s → M}
  (h : FramedSlab C J P j) (K : ClosedCut J) (B : Cartan.Potential I M)

namespace FramedSlab

/-- `V_m(v)` for `v = (d(Tn),Tq)` with the rotational block `q` of `A₀`. -/
abbrev sizeV₁ (m : ℕ) : ℝ≥0∞ := h.sizeV K (temporalVector C) m

/-- `X_m`, the norms of the derivatives of `E_m` and of `A₀`. -/
def sizeX (m : ℕ) : ℝ≥0∞ := h.sizeR K B m +
  (h.over K).mixedMeet (jet C (m + 1) (temporalField C)) ⊤ [2,3] +
  (h.over K).mixed ⊤ (3/2) (jet C (m + 2) (temporalField C))

/-- `Y_m`, the norms of `T E_m` and of the derivatives of `w = T E₀`. -/
def sizeY (m : ℕ) : ℝ≥0∞ := (h.over K).mixed ⊤ 3 (time C (jetError C B.B m)) +
  (h.over K).mixedMeet (jet C m (errorRate C B)) ⊤ [2,3] +
  (h.over K).mixed ⊤ (3/2) (jet C (m + 1) (errorRate C B))

end FramedSlab

end Curvature.Recovery
