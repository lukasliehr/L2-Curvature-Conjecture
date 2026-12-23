import Curvature.Strategy.SignedFamily.Face

/-!
# Flux norms and bounds of a signed phase family

For `st:improve2:phases`: the square flux over all faces, the curvature array `R·ℓ`, and the
properties (P1)–(P4) with one constant. The slice norms are those of the leaves with their induced
volume. On a strip of positive length the trace class of (P2) and (P4) is the one of the birth
section in the coordinates of its face, and on a singleton strip it is the one of the level surface
in the last leaf. All sizes are in `[0,∞]`, so the inequalities of (P3) are empty when their right
sides are infinite.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Strategy

open Angular (Sphere)
open Coarea (leaf_countable slope)
open DivCurl (arrayNorm)
open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

universe u v

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {Γ : Type v} [MeasurableSpace Γ]
    {g : BilinearField (𝓡∂ 4) M} {t : M → ℝ} {T : ℝ} {hT : 0 < T}
    [∀ s : Time.Domain.closedInterval hT, ChartedSpace X (Leaf (Time.Domain.closedInterval hT) t s)]
    [∀ s : Time.Domain.closedInterval hT,
      IsManifold 𝓘(ℝ,X) ∞ (Leaf (Time.Domain.closedInterval hT) t s)]

namespace PhaseSlab

variable (D : PhaseSlab g t hT) {ι : Type*} [Fintype ι]

/-- The induced volume `μ_s` of a slice. -/
def μ (s : Time.Domain.closedInterval hT) :
    Measure (Leaf (Time.Domain.closedInterval hT) t s) :=
  volumeMeasure (D.space.slab.slice_metric s)

/-- The absolute spacetime volume. -/
def dM : Measure M := D.space.slab.dV (EuclideanSpace.basisFun (Fin 4) ℝ)

/-- The slice norm `‖U(s)‖_q` of an array. -/
def size (q : ℝ≥0∞) (U : ι → M → ℝ) (s : Time.Domain.closedInterval hT) : ℝ≥0∞ :=
  eLpNorm (fun x : Leaf (Time.Domain.closedInterval hT) t s => arrayNorm fun i => U i x.val) q
    (D.μ s)

/-- The slice norm `‖dU(s)‖_q` of the entrywise slice differential of an array. -/
def differentialSize (q : ℝ≥0∞) (U : ι → M → ℝ) (s : Time.Domain.closedInterval hT) : ℝ≥0∞ :=
  eLpNorm (fun x => arrayNorm fun i =>
    Atoms.Face.gradientLength (g := g) s (U i ∘ inclusion _ t s) x) q (D.μ s)

include D in
omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
/-- On a slice the length of the leaf differential of a scalar of the slab is `|∇f|`. -/
theorem gradient_slope {f : M → ℝ} (hf : SmoothScalar A₄ f) (s : Time.Domain.closedInterval hT)
    (x : Leaf (Time.Domain.closedInterval hT) t s) :
    Atoms.Face.gradientLength (g := g) s (f ∘ inclusion _ t s) x = slope A₄ g t f x.val := by
  have h := Atoms.spatial_on_leaf D.space.slab.metric.toSmoothMetric D.space.slab.timelike
    (D.space.slab.smooth s) (D.space.slab.slice_metric s) (D.space.slab.tangent_eq_ker s) hf x
  exact congrArg (fun v => √(g x.val v v)) h

end PhaseSlab

namespace SignedFamily

variable {D : PhaseSlab g t hT} {ν : Measure Γ} (F : SignedFamily D ν)

/-- The array `R(ℓ,e_i,e_j,e_k)`. -/
def curvatureL (γ : Γ) (θ : Sphere) (p : M) : Fin 4 × Fin 4 × Fin 4 → ℝ := fun a =>
  D.space.slab.metric.toSmoothMetric.four p (F.ell γ θ p) (D.frame p a.1) (D.frame p a.2.1)
    (D.frame p a.2.2)

/-- The square flux of an array through the part of the faces in `Ω`. -/
def fluxOn {ι : Type*} [Fintype ι] (Ω : Set M) (A : Γ → Sphere → M → ι → ℝ) : ℝ≥0∞ :=
  ⨆ (γ : Γ) (θ : Sphere) (v : ℝ),
    eLpNorm (fun p => arrayNorm (A γ θ p)) 2 ((F.faceMeasure γ θ v).restrict Ω)

/-- The square flux of an array through all faces. -/
def flux {ι : Type*} [Fintype ι] (A : Γ → Sphere → M → ι → ℝ) : ℝ≥0∞ := F.fluxOn univ A

/-- The slice `Σ_{s_γ}` of the birth. -/
abbrev birthTime (γ : Γ) : Time.Domain.closedInterval hT := ⟨F.birth γ,F.birth_mem γ⟩

/-- The supremum over the retained times of `‖U(t)‖₂ + ‖dU(t)‖_q`. -/
def stripSize {ι : Type*} [Fintype ι] (γ : Γ) (q : ℝ≥0∞) (U : ι → M → ℝ) : ℝ≥0∞ :=
  ⨆ (s : Time.Domain.closedInterval hT) (_ : F.birth γ ≤ s.val),
    D.size 2 U s + D.differentialSize q U s

variable [T2Space M]

/-- The properties (P1)–(P4) of a signed phase family with the constant `C`. -/
structure Bounds (C : ℝ) : Prop where
  one_le : 1 ≤ C
  slope_le : ∀ γ θ p, F.birth γ ≤ t p → (F.b γ θ p)⁻¹ ≤ C
  regular : ∀ γ θ (h : F.birth γ < T) (v : ℝ), (F.face θ h v).face.WeakRegular C
  face_two : ∀ γ θ (v : ℝ) (ι : Type) [Fintype ι] (U : ι → M → ℝ),
    (∀ i, ContMDiffOn A₄ 𝓘(ℝ,ℝ) ∞ (U i) (F.strip γ)) →
      eLpNorm (fun p => arrayNorm fun i => U i p) 2 (F.faceMeasure γ θ v) ≤
        ENNReal.ofReal C * F.stripSize γ (3/2) U
  face_power : ∀ γ θ (v : ℝ) (ι : Type) [Fintype ι] (U : ι → M → ℝ),
    (∀ i, ContMDiffOn A₄ 𝓘(ℝ,ℝ) ∞ (U i) (F.strip γ)) → ∀ p ∈ Icc (2 : ℝ≥0∞) 4,
      eLpNorm (fun p => arrayNorm fun i => U i p) p (F.faceMeasure γ θ v) ≤
        ENNReal.ofReal C * F.stripSize γ 2 U
  birth_trace : ∀ γ θ (h : F.birth γ < T) (v : ℝ)
    (f : Leaf (Time.Domain.closedInterval hT) t (F.birthTime γ) → ℝ), ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ f →
      MemLp f 2 (D.μ (F.birthTime γ)) →
      MemLp (Atoms.Face.gradientLength (g := g) (F.birthTime γ) f) 2 (D.μ (F.birthTime γ)) →
      ∃ r : ℝ, (F.face θ h v).trace f r ∧ ENNReal.ofReal r ≤ ENNReal.ofReal C *
        (eLpNorm f 2 (D.μ (F.birthTime γ)) +
          eLpNorm (Atoms.Face.gradientLength (g := g) (F.birthTime γ) f) 2 (D.μ (F.birthTime γ)))
  singleton_trace : ∀ γ θ, F.birth γ = T → ∀ (v : ℝ)
    (f : Leaf (Time.Domain.closedInterval hT) t (F.birthTime γ) → ℝ), ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ f →
      MemLp f 2 (D.μ (F.birthTime γ)) →
      MemLp (Atoms.Face.gradientLength (g := g) (F.birthTime γ) f) 2 (D.μ (F.birthTime γ)) →
      ∃ r : ℝ, D.space.slab.leafTrace (F.smooth γ θ)
          (F.slice_positive (r := F.birthTime γ) θ le_rfl) v (fun x => f x.val) r ∧
        ENNReal.ofReal r ≤ ENNReal.ofReal C *
        (eLpNorm f 2 (D.μ (F.birthTime γ)) +
          eLpNorm (Atoms.Face.gradientLength (g := g) (F.birthTime γ) f) 2 (D.μ (F.birthTime γ)))

/-- The real and imaginary parts of a complex array as one real array. -/
def realArray {ι : Type*} (U : ι → M → ℂ) : ι × Fin 2 → M → ℝ := fun a p =>
  if a.2 = 0 then (U a.1 p).re else (U a.1 p).im

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M] in
theorem realArray_norm {ι : Type*} [Fintype ι] (U : ι → M → ℂ) (p : M) :
    arrayNorm (fun a => realArray U a p) = √(∑ i, ‖U i p‖ ^ 2) := by
  rw [arrayNorm,Fintype.sum_prod_type]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
  rw [Fin.sum_univ_two,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [realArray,if_true,one_ne_zero,if_false]
  ring

omit [IsManifold (𝓡∂ 4) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [T2Space M] in
theorem realArray_smooth {ι : Type*} {U : ι → M → ℂ} {W : Set M}
    (h : ∀ i, ContMDiffOn A₄ 𝓘(ℝ,ℂ) ∞ (U i) W) (a : ι × Fin 2) :
    ContMDiffOn A₄ 𝓘(ℝ,ℝ) ∞ (realArray U a) W := by
  by_cases ha : a.2 = 0
  · have he : realArray U a = Complex.reCLM ∘ U a.1 := funext fun p => if_pos ha
    rw [he]
    exact Complex.reCLM.contMDiff.comp_contMDiffOn (h a.1)
  · have he : realArray U a = Complex.imCLM ∘ U a.1 := funext fun p => if_neg ha
    rw [he]
    exact Complex.imCLM.contMDiff.comp_contMDiffOn (h a.1)

/-- The bounds (P3) for complex arrays. Both slice norms are those of the real and imaginary parts,
so the values have the size `(∑ |U_i|²)^{1/2}` and the differentials the size
`(∑ |d Re U_i|² + |d Im U_i|²)^{1/2}`. -/
theorem Bounds.complex {F : SignedFamily D ν} {C : ℝ} (hF : F.Bounds C) (γ : Γ) (θ : Sphere) (v : ℝ)
    {ι : Type} [Fintype ι] {U : ι → M → ℂ}
    (hU : ∀ i, ContMDiffOn A₄ 𝓘(ℝ,ℂ) ∞ (U i) (F.strip γ)) :
    eLpNorm (fun p => √(∑ i, ‖U i p‖ ^ 2)) 2 (F.faceMeasure γ θ v) ≤
        ENNReal.ofReal C * F.stripSize γ (3/2) (realArray U) ∧
      ∀ p ∈ Icc (2 : ℝ≥0∞) 4, eLpNorm (fun p => √(∑ i, ‖U i p‖ ^ 2)) p (F.faceMeasure γ θ v) ≤
        ENNReal.ofReal C * F.stripSize γ 2 (realArray U) := by
  have h : (fun p => √(∑ i, ‖U i p‖ ^ 2)) = fun p => arrayNorm fun a => realArray U a p :=
    funext fun p => (realArray_norm U p).symm
  rw [h]
  exact ⟨hF.face_two γ θ v _ _ (realArray_smooth hU),
    fun p hp => hF.face_power γ θ v _ _ (realArray_smooth hU) p hp⟩

end SignedFamily
end Curvature.Strategy
