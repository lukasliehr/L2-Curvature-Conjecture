import Curvature.Connection.Temporal.ChartOperator
import Curvature.Connection.Words.Commutator
import Curvature.LeafHessian.Frame
import Curvature.Recovery.Setting.Norms

/-!
# Sobolev and elliptic inputs on a leaf

Item (6) of `st:remainder-flux:setting`. The inputs are statements about smooth real functions on
one Riemannian leaf with a smooth orthonormal frame: the Sobolev inequalities (S), the first
order estimate (E1) for the exponents 2 and 3, and the second order estimates (E2) and (E3) for
the ordered frame derivatives. They are recorded separately, since some callers use only a part.
All norms are extended norms. For the restriction of a function on the slab the length of the
differential, the ordered second derivatives and the leaf Laplacian are those of the frame arrays.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Connection (Level Setting)
open DivCurl (arrayNorm)
open Green (covectorLength)
open Harmonic (X laplacian volumeMeasure)
open LeafHessian (along second)

/-! ### The inputs -/

section Leaf

variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] {b : BilinearField 𝓘(ℝ,X) N}
  (hb : IsRiemannian 𝓘(ℝ,X) b) (F : LeafInverse.Frame b) (K : ℝ)

/-- The extended `L^p` norm of the differential of `u`. -/
def slope (p : ℝ≥0∞) (u : N → ℝ) : ℝ≥0∞ :=
  eLpNorm (covectorLength b (mvfderiv 𝓘(ℝ,X) u)) p (volumeMeasure hb)

/-- The Sobolev inputs (S) with the constant `K`. -/
structure SobolevInput : Prop where
  embedding : ∀ p q : ℝ≥0∞, p = 2 ∧ q = 6 ∨ p = 3/2 ∧ q = 3 → ∀ u : N → ℝ,
    ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ u →
    MemLp (covectorLength b (mvfderiv 𝓘(ℝ,X) u)) p (volumeMeasure hb) →
    (∃ r : ℝ≥0∞, 1 ≤ r ∧ r < ⊤ ∧ MemLp u r (volumeMeasure hb)) →
    eLpNorm u q (volumeMeasure hb) ≤ ENNReal.ofReal K * slope hb p u
  bounded : ∀ u : N → ℝ, ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ u → MemLp u 6 (volumeMeasure hb) →
    MemLp (covectorLength b (mvfderiv 𝓘(ℝ,X) u)) 6 (volumeMeasure hb) →
    eLpNorm u ⊤ (volumeMeasure hb) ≤
      ENNReal.ofReal K * (slope hb 6 u + eLpNorm u 6 (volumeMeasure hb))

/-- The first order input (E1) with the constant `K`. The exponent of `f` is `3p/(3+p)`. -/
def FirstOrderInput : Prop := ∀ p r : ℝ≥0∞, p = 2 ∧ r = 6/5 ∨ p = 3 ∧ r = 3/2 →
  ∀ (u f : N → ℝ) (Y : Fin 3 → N → ℝ), ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ u →
    ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ f → (∀ i, ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ (Y i)) →
    MemLp (covectorLength b (mvfderiv 𝓘(ℝ,X) u)) p (volumeMeasure hb) →
    MemLp f r (volumeMeasure hb) →
    MemLp (fun x => arrayNorm fun i => Y i x) p (volumeMeasure hb) →
    (∀ x, laplacian hb u x = f x + ∑ i, along F i (Y i) x) →
    slope hb p u ≤ ENNReal.ofReal K * (eLpNorm f r (volumeMeasure hb) +
      eLpNorm (fun x => arrayNorm fun i => Y i x) p (volumeMeasure hb))

/-- The second order input at the exponent `r` with the constant `K`, for the ordered frame
derivatives. It is (E2) for `r = 3/2` and (E3) for `r = 2`. -/
def SecondOrderInput (r : ℝ≥0∞) : Prop := ∀ u : N → ℝ, ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ u →
  MemLp u 6 (volumeMeasure hb) →
  MemLp (covectorLength b (mvfderiv 𝓘(ℝ,X) u)) 2 (volumeMeasure hb) →
  MemLp (laplacian hb u) r (volumeMeasure hb) →
  eLpNorm (second F u) r (volumeMeasure hb) ≤
    ENNReal.ofReal K * (eLpNorm (laplacian hb u) r (volumeMeasure hb) + slope hb 2 u)

/-- Item (6) of `st:remainder-flux:setting` on one leaf. -/
structure LeafInputs : Prop where
  sobolev : SobolevInput hb K
  first : FirstOrderInput hb F K
  second_low : SecondOrderInput hb F K (3/2)
  second_two : SecondOrderInput hb F K 2

end Leaf

/-! ### Restrictions of functions on the slab -/

section Restrict

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) {N : Type*} [TopologicalSpace N] [ChartedSpace X N]
  [IsManifold 𝓘(ℝ,X) ∞ N] {s : ℝ} {j : N → M} (L : Level I 𝓘(ℝ,X) t s j) {f : M → ℝ}

/-- The spatial frame `e₁, e₂, e₃` on a leaf. -/
def spatialFrame : LeafInverse.Frame (inducedField 𝓘(ℝ,X) I j g) where
  e := C.leafFrame L
  ortho := C.leafFrame_orthonormal L
  smooth i := by
    simpa only [C.leafFrame_apply L] using C.smooth_leafE L i

theorem along_leaf (u : N → ℝ) (i : Fin 3) (x : N) :
    along (spatialFrame C L) i u x = Connection.D 𝓘(ℝ,X) (C.leafE 𝓘(ℝ,X) j i) u x :=
  congrArg (mvfderiv 𝓘(ℝ,X) u x) (C.leafFrame_apply L x i)

theorem along_restrict (hf : SmoothScalar I f) (i : Fin 3) (x : N) :
    along (spatialFrame C L) i (fun y => f (j y)) x = C.d f (j x) i :=
  (along_leaf C L _ i x).trans (C.leaf_directional L hf i x)

include L in
/-- The pairing of the three frame derivatives is the leaf metric pairing of differentials. -/
theorem length_restrict (hf : SmoothScalar I f) (x : N) :
    covectorLength (inducedField 𝓘(ℝ,X) I j g) (mvfderiv 𝓘(ℝ,X) fun y => f (j y)) x =
      arrayNorm (grad C (single f) (j x)) := by
  rw [LeafHessian.length_along (spatialFrame C L) (C.spatial L)]
  refine congrArg Real.sqrt ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_unique,along_restrict C L hf]
  rfl

/-- The jet of order two is the gradient of the gradient. -/
theorem jet_two {κ : Type*} [Fintype κ] (U : M → κ → ℝ) (p : M) :
    arrayNorm (jet C 2 U p) = arrayNorm (grad C (grad C U) p) := by
  rw [← grad_jet C 1 p,← DivCurl.arrayNorm_reindex ((Equiv.refl (Fin 3)).prodCongr
    (((Equiv.funUnique (Fin 1) (Fin 3)).symm).prodCongr (Equiv.refl κ)))]
  refine congrArg arrayNorm (funext fun ⟨i,k,b⟩ => ?_)
  have h (q : M) : jet C 1 U q (fun _ => k,b) = grad C U q (k,b) := by
    change Connection.Words.composite I C.e ((List.ofFn fun _ : Fin 1 => k).map Fin.succ)
      (fun q => U q b) q = _
    rw [List.ofFn_succ,List.ofFn_zero]
    rfl
  exact congrArg (fun u => C.d u p i) (funext h)

/-- The ordered second derivatives on the leaf are those of the slab frame. -/
theorem second_restrict (hf : SmoothScalar I f) (x : N) :
    second (spatialFrame C L) (fun y => f (j y)) x = arrayNorm (jet C 2 (single f) (j x)) := by
  have hd (k : Fin 3) : along (spatialFrame C L) k (fun y => f (j y)) =
      fun y => C.d f (j y) k := funext fun y => along_restrict C L hf k y
  rw [jet_two,LeafHessian.second_eq]
  refine congrArg Real.sqrt ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_unique,hd,along_restrict C L (f := fun q => C.d f q k)
    (hf.directional (C.smooth k.succ))]
  rfl

/-- The Laplacian of the restriction to a leaf. -/
theorem laplacian_restrict (hf : SmoothScalar I f) (x : N) :
    laplacian (C.spatial L) (fun y => f (j y)) x = C.lap f (j x) :=
  (C.laplacian_harmonic L ((Coarea.scalar_contMDiff hf).comp L.smooth) x).symm.trans
    (C.lap_leaf L hf x).symm

end Restrict

end Curvature.Recovery
