import Curvature.Terminal.WindowBounds.Size

/-!
# Curvature paths and the window size of a development

For `st:fm198-1:coordinate-curvature`. On a compact time window of a development in a global chart
of the labels, the covariant components of the spacetime curvature in the basis `(T,∂₁,∂₂,∂₃)` are
smooth paths into every `H^m(dx)`, as are the components of all its covariant derivatives. The
geometric window size is bounded on the window. The norms of fixed order and the window size have
bounds which depend on `Λ` and finitely many coefficient norms only. The orders and the constants
are defined before the interval and the development.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal NNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.WindowBounds

open Bel (ChartPoint)
open Coulomb.Window (SobolevPath)
open Harmonic (X)
open LeafInverse (globalChart globalChart_atlas)
open LowReference
open Sobolev (axis)
open Temporal (Leaf inclusion)

local notation "S₃" => 𝓘(ℝ,X)

/-- The number of coefficient orders which control the jets of the curvature. -/
def curvatureOrder (q : ℕ) (w : Fin (4+q) → Slot) (r m : ℕ) : ℕ := ((jet_tame q w).bound r m).choose

/-- The bound for the norm of a component of the jets of the curvature in `C^r(I;H^m(dx))`. -/
def curvatureConstant (q : ℕ) (w : Fin (4+q) → Slot) (r m : ℕ) (K : ℝ≥0) : ℝ≥0 :=
  (((jet_tame q w).bound r m).choose_spec K).choose

/-- The number of coefficient orders which control the geometric window size. -/
def sizeOrder : ℕ := size_controlled.choose

/-- The bound for the geometric window size. -/
def sizeConstant (Λ : ℝ) (K : ℝ≥0) : ℝ := Λ^(4:ℝ) * (size_controlled.choose_spec K).choose

section Development

universe u

variable {D : MaximalData.{u}} {E K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]
    {I : ModelWithCorners ℝ E K} [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
    {J : Time.Forward} {h : BilinearField I M} {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S₃ ∞ (Leaf J.toDomain t s)]
    (d : Development D I J h t ι F) (x : D.M ≃ₘ^∞⟮𝓘(ℝ,X),𝓘(ℝ,X)⟯ X)

variable (I h t F) in
/-- The basis `(T,∂₁,∂₂,∂₃)` of the tangent space at the point with the coordinates `(s,y)`. -/
def coordinateFrame (z : ChartPoint) : Slot → TangentSpace I (F (z.1,x.symm z.2)) :=
  Fin.cons (normal I h t (F (z.1,x.symm z.2)))
    fun i => mfderiv S₃ I (fun y => F (z.1,x.symm y)) z.2 (axis i)

/-- The covariant components of the q-th covariant derivative of the spacetime curvature in this
basis. -/
def spacetimeJet (q : ℕ) (w : Fin (4+q) → Slot) (z : ChartPoint) : ℝ :=
  d.space.slab.metric.jet q (F (z.1,x.symm z.2)) (coordinateFrame I h t F x z ∘ w)

/-- The sum of all coefficient norms of the lemma with time and space orders at most N, for the
leaf metrics, the lapse and the second forms in the coordinates on `[a,b]`. -/
def chartSize (a b : ℝ) (N : ℕ) : ℝ≥0∞ :=
  coefficientSize a b (fun s => components (LowReference.chartMetric d x s))
    (LowReference.chartLapse I h t F x) (fun s => components (LowReference.chartSecond d x s)) N

variable {d x} {a b Λ ν : ℝ} (W : CoordinateWindow d x a b Λ ν)
include W

/-- The components of the spacetime curvature are the expressions in the coefficients. -/
theorem CoordinateWindow.jet_eq (q : ℕ) (w : Fin (4+q) → Slot) {z : ChartPoint}
    (hz : z ∈ window a b) : spacetimeJet d x q w z = jet q w W.arrays z := by
  obtain ⟨s,y⟩ := z
  have hs : s ∈ Icc a b := hz.1
  let r : J := ⟨s,W.subset hs⟩
  let c := leafChart d x r
  have hc := globalChart_atlas c
  have hp : c.symm y ∈ (globalChart c).source := mem_univ _
  have hy : globalChart c (c.symm y) = y := c.apply_symm_apply y
  have he := Conversion.frameEntry_apply (d.maximal_vacuum r) q w hc hp
  rw [hy] at he
  rw [← W.frame_entry hs q w y,he,(d.maximal_vacuum r).W_apply]
  refine congrArg (d.space.slab.metric.jet q (F (s,x.symm y))) (funext fun a => ?_)
  rw [Function.comp_apply,Function.comp_apply]
  induction w a using Fin.cases with
  | zero => rfl
  | succ i =>
    have h₁ : mfderiv S₃ I (inclusion J.toDomain t r ∘ c.symm) y =
        (mfderiv S₃ I (inclusion J.toDomain t r) (c.symm y)).comp (mfderiv S₃ S₃ c.symm y) :=
      mfderiv_comp y ((d.space.slab.smooth r).mdifferentiable (by simp) _)
        (c.symm.contMDiff.mdifferentiable (by simp) y)
    have h₂ (y' : X) (h : y' = y) : (mfderiv S₃ S₃ c.symm y' (Initial.basis i) : X) =
        mfderiv S₃ S₃ c.symm y (axis i) := by
      subst h
      exact congrArg (mfderiv S₃ S₃ c.symm y') (RicciCoordinates.basis_apply i)
    exact (DFunLike.congr_fun h₁ (axis i)).trans
      (congrArg (mfderiv S₃ I (inclusion J.toDomain t r) (c.symm y)) (h₂ _ hy).symm)

/-- The components of the spacetime curvature and of its covariant derivatives are smooth paths into
every `H^m(dx)`. -/
theorem CoordinateWindow.curvature_class (q : ℕ) (w : Fin (4+q) → Slot) :
    ClassH a b (spacetimeJet d x q w) :=
  ((jet_tame q w).mem W.arrays).congr fun _ hz => W.jet_eq q w hz

/-- The paths of the components in `C^∞(I;H^m(dx))`. -/
theorem CoordinateWindow.curvature_path (q : ℕ) (w : Fin (4+q) → Slot) (m : ℕ) :
    SobolevPath a b ⊤ m fun s y => spacetimeJet d x q w (s,y) := (W.curvature_class q w).path m

/-- The bound for the components in `C^r(I;H^m(dx))` by finitely many coefficient norms. -/
theorem CoordinateWindow.curvature_bound (q : ℕ) (w : Fin (4+q) → Slot) (r m : ℕ) {K : ℝ≥0}
    (hK : chartSize d x a b (curvatureOrder q w r m) ≤ K) :
    sobolevNorm a b r m (fun s y => spacetimeJet d x q w (s,y)) ≤ curvatureConstant q w r m K := by
  have he : sobolevNorm a b r m (fun s y => spacetimeJet d x q w (s,y)) =
      sobolevNorm a b r m fun s y => jet q w W.arrays (s,y) := by
    refine iInf_congr fun G => iInf_congr_Prop (and_congr_right fun _ => ?_) fun _ => rfl
    exact forall₂_congr fun s hs => iff_of_eq (congrArg (_ =ᵐ[volume] ·)
      (funext fun y => W.jet_eq q w (z := (s,y)) ⟨hs,mem_univ y⟩))
  rw [he]
  exact (((jet_tame q w).bound r m).choose_spec K).choose_spec W.arrays hK

/-- Every coefficient size of a window is finite. -/
theorem CoordinateWindow.size_lt_top (N : ℕ) : chartSize d x a b N < ⊤ :=
  (size_finite W.lt).mpr W.paths N

variable [MeasurableSpace M] [BorelSpace M]

/-- The bound for the geometric window size by `Λ` and finitely many coefficient norms. -/
theorem CoordinateWindow.size_bound {K : ℝ≥0} (hK : chartSize d x a b sizeOrder ≤ K) {s : ℝ}
    (hs : s ∈ Icc a b) :
    d.geometricSize ⟨s,W.subset hs⟩ ≤ ENNReal.ofReal (sizeConstant Λ K) := by
  refine (W.size_le hs).trans ?_
  rw [sizeConstant,ENNReal.ofReal_mul (Real.rpow_nonneg (zero_le_one.trans W.one_le) _),
    ENNReal.ofReal_coe_nnreal]
  exact mul_le_mul_right ((size_controlled.choose_spec K).choose_spec W.arrays hK) _

/-- The geometric window size is bounded on the window. -/
theorem CoordinateWindow.size_bounded : ∃ H : ℝ, 0 ≤ H ∧ ∀ s (hs : s ∈ Icc a b),
    d.geometricSize ⟨s,W.subset hs⟩ ≤ ENNReal.ofReal H :=
  ⟨sizeConstant Λ (chartSize d x a b sizeOrder).toNNReal,
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans W.one_le) _) (NNReal.coe_nonneg _),
    fun _ hs => W.size_bound (ENNReal.coe_toNNReal (W.size_lt_top _).ne).ge hs⟩

end Development

end Curvature.Terminal.WindowBounds
