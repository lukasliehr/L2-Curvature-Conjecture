import Curvature.Recovery.FramedProduct
import Curvature.Recovery.Order.Quantities
import Curvature.Recovery.Order.Scalar

/-!
# Data for spatial recovery

Definition `st:fd175-1:spatial-data`. The parameters are fixed before the datum. A datum of the
order `m` consists of a slab with a global transported normal chart onto `J × ℝ³`, a potential with
the leafwise normalization and (LB1), scalar estimates on every leaf, and bounds for `N_j` and `D_j`
of the lower orders. The structure is stated for a framed slab and a closed cut of its times. For a
reference slab and its whole interval it is the definition of the text, and a cut can be used
without a new manifold. No condition involves the face norms.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Connection (Setting)
open Connection.Temporal (ProductChart)
open Green (covectorLength)
open Harmonic (X laplacian volumeMeasure)

/-- The parameters `C₀, C_low, C_sc` and `C₁, C₂, …` of spatial recovery. At the order `m` only the
numbers `C_j` with `1 ≤ j < m` are used. -/
structure SpatialConstants where
  zero : ℝ
  low : ℝ
  scalar : ℝ
  step : ℕ → ℝ
  one_le_zero : 1 ≤ zero
  one_le_low : 1 ≤ low
  one_le_scalar : 1 ≤ scalar
  one_le_step : ∀ j, 1 ≤ step j

/-! ### Scalar estimates on a leaf -/

section Leaf

variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] {b : BilinearField 𝓘(ℝ,X) N}
  (hb : IsRiemannian 𝓘(ℝ,X) b) (F : LeafInverse.Frame b)

/-- Item (2) of `st:fd175-1:spatial-data` on one leaf, with the constant `K = C_sc`. -/
structure SpatialInputs (K : ℝ) : Prop where
  /-- (S) -/
  sobolev : SobolevInput hb K
  /-- (E2) -/
  second_low : SecondOrderInput hb F K (3/2)
  /-- (E3) -/
  second_two : SecondOrderInput hb F K 2
  energy : ∀ u : N → ℝ, ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ u → MemLp u 6 (volumeMeasure hb) →
    MemLp (covectorLength b (mvfderiv 𝓘(ℝ,X) u)) 2 (volumeMeasure hb) →
    MemLp (laplacian hb u) (6/5) (volumeMeasure hb) →
    ∫ x, covectorLength b (mvfderiv 𝓘(ℝ,X) u) x ^ 2 ∂volumeMeasure hb =
      -∫ x, u x * laplacian hb u x ∂volumeMeasure hb
  gradient : ∀ u : N → ℝ, ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ u → MemLp u 6 (volumeMeasure hb) →
    MemLp (covectorLength b (mvfderiv 𝓘(ℝ,X) u)) 2 (volumeMeasure hb) →
    MemLp (laplacian hb u) (6/5) (volumeMeasure hb) →
    MemLp (laplacian hb u) (3/2) (volumeMeasure hb) →
    slope hb 2 u + slope hb 3 u ≤ ENNReal.ofReal K *
      (eLpNorm (laplacian hb u) (6/5) (volumeMeasure hb) +
        eLpNorm (laplacian hb u) (3/2) (volumeMeasure hb))

end Leaf

/-! ### Notation -/

section Arrays

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t)

/-- The array `W = (A,a)`. The arrays `𝐑`, `𝒜 = (A,A₀)`, `E₀` and `E_I` of the definition are
`curvatureField`, `connectionField`, `curlError` and `wordError`. -/
def frontField (p : M) : (Fin 3 × Fin 4 × Fin 4) ⊕ Fin 3 → ℝ :=
  Sum.elim (spatialField C p) (accelerationField C p)

/-- The rotation `q^j_i = (A₀)^j_i` of the temporal connection. -/
def rotationField (p : M) (a : Fin 3 × Fin 3) : ℝ := C.q p a.1 a.2

/-- The signed time bracket coefficient `R_ij = k_ij + q^j_i`. -/
def bracketField (p : M) (a : Fin 3 × Fin 3) : ℝ := C.R a.1 a.2 p

theorem notation_smooth : SmoothArray I (frontField C) ∧ SmoothArray I (rotationField C) ∧
    SmoothArray I (bracketField C) := by
  have hq (a : Fin 3 × Fin 3) : SmoothScalar I fun p => rotationField C p a :=
    C.smooth_A 0 a.1.succ a.2.succ
  refine ⟨?_,hq,fun a => (C.smooth_k a.1 a.2).add (hq (a.2,a.1))⟩
  rintro (a | i)
  exacts [(fields_smooth C).1 a,(fields_smooth C).2.2.2.2.1 i]

end Arrays

/-! ### The datum -/

section Slab

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {J : Time.Interval} {P : J → Type*}
  [∀ s, TopologicalSpace (P s)] [∀ s, ChartedSpace X (P s)]
  [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)] [∀ s, SecondCountableTopology (P s)]
  [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)] {j : ∀ s, P s → M}
  (h : FramedSlab C J P j) (K : ClosedCut J)

/-- **Definition** `st:fd175-1:spatial-data`. The datum of the order `m` and the size `η` on the
cut `K`, with the global transported normal chart `Q`. The text has a reference slab `h` with
`h.framed` and `K = h.whole`. -/
structure SpatialDatum (Q : ProductChart C (J.carrier ×ˢ univ)) (B : Cartan.Potential I M)
    (Λ : SpatialConstants) (m : ℕ) (η : ℝ) : Prop where
  order : 1 ≤ m
  positive : 0 < η
  small : η ≤ 1
  /-- item (1) -/
  long : K.left < K.right
  comparable : ∀ s ∈ J.carrier, ∀ x v : X,
    2⁻¹ * ‖v‖ ^ 2 ≤ Q.h (s,x) v v ∧ Q.h (s,x) v v ≤ 2 * ‖v‖ ^ 2
  normalized : h.Normalized B
  leaf : h.LeafBounds B Λ.low η
  /-- item (2) -/
  inputs : ∀ s, SpatialInputs (C.spatial (h.level s)) (spatialFrame C (h.level s)) Λ.scalar
  /-- item (3) -/
  finite : h.sizeN K B m < ⊤ ∧ h.sizeD K η m < ⊤
  initial : h.sizeD K η 0 ≤ ENNReal.ofReal (Λ.zero * η)
  fields : h.sizeN K B 0 ≤ ENNReal.ofReal (Λ.low * η)
  temporal : (h.over K).mixedMeet (grad C (temporalField C)) ⊤ [2,3] ≤ ENNReal.ofReal (Λ.low * η)
  lower : ∀ i, 1 ≤ i → i < m →
    h.sizeN K B i + (h.over K).mixedMeet (jet C (i + 1) (temporalField C)) ⊤ [2,3] ≤
      ENNReal.ofReal (Λ.step i) * h.sizeD K η i

end Slab

end Curvature.Recovery
