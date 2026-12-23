import Curvature.Atoms.Setting
import Curvature.Strategy.SignedFamily.Fixed
import Curvature.Strichartz.Parametrix.Phase

/-!
# A pair of phases with one birth time

For `st:improve2:phases` and `st:fd149-2:predicates`. A framed maximal slab over `[0,T]` is a slab
for phase families. Two jointly smooth phases with the signs `±1`, restricted to `{t ≥ r}`, form a
signed family for the counting measure on the signs, with the constant birth time `r`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Strategy

open Angular (Sphere)
open Harmonic (X)
open Temporal (Leaf inclusion)

local notation "A₄" => 𝓡∂ 4

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] {g : BilinearField (𝓡∂ 4) M} {t : M → ℝ} {T : ℝ} {hT : 0 < T}
    [∀ s : Time.Domain.closedInterval hT, ChartedSpace X (Leaf (Time.Domain.closedInterval hT) t s)]

/-- A framed maximal slab over `[0,T]` as a slab for phase families. -/
def PhaseSlab.ofFramed [T2Space M]
    [∀ s : Time.Domain.closedInterval hT,
      IsManifold 𝓘(ℝ,X) ∞ (Leaf (Time.Domain.closedInterval hT) t s)]
    {o : DivCurl.TimeOrientation A₄ g}
    (F : Atoms.FramedSlab g (Time.Domain.closedInterval hT) t 0 T o) : PhaseSlab g t hT where
  le_one := by simpa using F.duration
  space := F.slab.space
  clock := F.slab.clock
  flow := F.slab.product ⟨0,left_mem_Icc.mpr hT.le⟩
  product := F.slab.product_result ⟨0,left_mem_Icc.mpr hT.le⟩
  frame := F.frame
  orthonormal := F.orthonormal
  first := F.first
  smooth := F.smooth

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

omit [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] in
private theorem sign_measurable {f : Sign → M × Sphere → ℝ} (h : ∀ σ, Continuous (f σ)) :
    Measurable fun z : (Sign × Sphere) × M => f z.1.1 (z.2,z.1.2) := by
  have hf : Measurable fun y : Sign × (M × Sphere) => f y.1 y.2 :=
    measurable_from_prod_countable_right fun σ => (h σ).measurable
  exact hf.comp ((measurable_fst.comp measurable_fst).prodMk
    (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))

namespace PhaseSlab

variable (P : PhaseSlab g t hT) {u : Sign → M × Sphere → ℝ}

/-- Two signed phases with the counting measure on the signs and the common birth time `r`. -/
def pair (hu : ∀ σ : Sign, Strichartz.Phase A₄ g t σ.val (u σ)) {r : ℝ} (hr : r ∈ Icc 0 T) :
    SignedFamily P (Measure.count : Measure Sign) where
  sigmaFinite := inferInstance
  birth _ := r
  birth_mem _ := hr
  sign := id
  measurable_birth := measurable_const
  measurable_sign := measurable_id
  u σ θ p := u σ (p,θ)
  smooth σ θ := (hu σ).smooth.fixed θ
  measurable_u := (sign_measurable fun σ =>
    (Coarea.scalar_contMDiff (hu σ).smooth).continuous).comp measurable_subtype_coe
  measurable_derivative α := (sign_measurable
    (f := fun σ w => mvfderiv A₄ (fun q => u σ (q,w.2)) w.1 (P.frame w.1 α)) fun σ =>
      (Coarea.scalar_contMDiff ((hu σ).smooth.partial_field (P.smooth α))).continuous).comp
        measurable_subtype_coe
  positive σ θ p _ := (hu σ).positive p θ
  signed σ θ p _ := (hu σ).equation P.space.slab p θ

variable (hu : ∀ σ : Sign, Strichartz.Phase A₄ g t σ.val (u σ)) {r : ℝ} (hr : r ∈ Icc 0 T)
    (σ : Sign) (θ : Sphere)

omit [SecondCountableTopology M] in
theorem pair_b (p : M) : (P.pair hu hr).b σ θ p = (hu σ).b p θ := rfl

omit [SecondCountableTopology M] in
theorem pair_N (p : M) : (P.pair hu hr).N σ θ p = (hu σ).N p θ := rfl

omit [SecondCountableTopology M] in
/-- The null vector of the family is the one of the phase. -/
theorem pair_ell (p : M) : (P.pair hu hr).ell σ θ p = (hu σ).ell p θ := rfl

variable [∀ s : Time.Domain.closedInterval hT,
    IsManifold 𝓘(ℝ,X) ∞ (Leaf (Time.Domain.closedInterval hT) t s)]

/-- The face measure of the pair is the restriction of the measure of the level in the slab. -/
theorem pair_face (h : r < T) (v : ℝ) : (P.pair hu hr).faceMeasure σ θ v =
    (((hu σ).fixed P.space.slab P.clock θ).face v).restrict {p | t p ∈ Icc r T} := by
  have hm : (P.pair hu hr).faceMeasure σ θ v = _ := dif_pos h
  exact hm.trans (Coarea.SignedPhase.cut_face ((P.pair hu hr).cutting h) P.space
    ((P.pair hu hr).interval_subset h) ((hu σ).fixed P.space.slab P.clock θ) v)

end PhaseSlab
end Curvature.Strategy
