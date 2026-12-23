import Curvature.Connection.Temporal.NormalProduct
import Curvature.Coulomb.Window.Norms
import Curvature.Coulomb.Window.PathProducts
import Curvature.Coulomb.Window.SmoothCap
import Curvature.LowReference.JetData

/-!
# Classes for the coordinate paths

Definition `st:fd180-8:paths`. For a smooth field on `[s,b] × ℝ³` with values in a finite
dimensional Euclidean array space, the four classes are

* `ClassC`: smooth paths into `C_b^m` for every m,
* `ClassH`: smooth paths into `H^m` for every m,
* `ClassB`: fields of `ClassC` whose spatial gradient belongs to `ClassH`,
* `ClassN`: fields of `ClassB` with values in `L⁶` at each time.

Smoothness in time means successive continuous norm derivatives within the interval. The sum norm
and the square sum norm on `H^m` give the same paths. Smooth fields have local smooth extensions at
both caps, and for an interval of positive length this is smoothness on the closed slab.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Matrix Topology
noncomputable section

namespace Curvature.LowReference

open Bel (ChartPoint ChartSmooth)
open Connection.Buffer (Cb H path_iff)
open Coulomb.Window (BoundedPath SobolevPath W curve_iff square value_square)
open Harmonic (X)
open Sobolev (Gradient axis classicalGradient)
open Strategy.NormalGraph (secondArray)

variable {V : Type*} [NormedAddCommGroup V] {s b : ℝ} {m : ℕ}

/-- The product `[s,b] × ℝ³`. -/
abbrev window (s b : ℝ) : Set ChartPoint := Icc s b ×ˢ univ

section Operators

variable [NormedSpace ℝ V]

/-- The spatial gradient `Df` at fixed time. -/
def spaceGradient (f : ChartPoint → V) (z : ChartPoint) : Gradient 3 V :=
  classicalGradient (fun x : X => f (z.1,x)) z.2

/-- The spatial partial derivative `D_p f`. -/
def spacePartial (p : Fin 3) (f : ChartPoint → V) (z : ChartPoint) : V :=
  fderiv ℝ (fun x : X => f (z.1,x)) z.2 (axis p)

/-- The time derivative at fixed coordinates, taken within `[s,b]`. -/
def timeDerivative (s b : ℝ) (f : ChartPoint → V) (z : ChartPoint) : V :=
  derivWithin (fun t => f (t,z.2)) (Icc s b) z.1

theorem spaceGradient_apply (f : ChartPoint → V) (z : ChartPoint) (p : Fin 3) :
    spaceGradient f z p = spacePartial p f z := rfl

/-- The class `𝒞_I` of smooth paths into the bounded spaces of all orders. -/
structure ClassC (s b : ℝ) (f : ChartPoint → V) : Prop where
  smooth : ChartSmooth (window s b) f
  path : ∀ m, BoundedPath s b ⊤ m fun t x => f (t,x)

end Operators

section Classes

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The class `ℋ_I` of smooth paths into the square integrable spaces of all orders. -/
structure ClassH (s b : ℝ) (f : ChartPoint → V) : Prop where
  smooth : ChartSmooth (window s b) f
  path : ∀ m, SobolevPath s b ⊤ m fun t x => f (t,x)

/-- The class `ℬ_I`: a field of `𝒞_I` whose spatial gradient belongs to `ℋ_I`. -/
structure ClassB (s b : ℝ) (f : ChartPoint → V) : Prop where
  bounded : ClassC s b f
  gradient : ClassH s b (spaceGradient f)

/-- The class `𝒩_I`: a field of `ℬ_I` with values in `L⁶` at each time. -/
structure ClassN (s b : ℝ) (f : ChartPoint → V) : Prop extends ClassB s b f where
  six : ∀ t ∈ Icc s b, MemLp (fun x : X => f (t,x)) 6 volume

end Classes

/-! ### Smooth fields and the meaning of the time derivatives -/

section Smooth

variable [NormedSpace ℝ V] {f : ChartPoint → V}

/-- Smoothness with local extensions at the caps is smoothness on the closed slab. -/
theorem smooth_iff [CompleteSpace V] (hsb : s < b) :
    ChartSmooth (window s b) f ↔ ContDiffOn ℝ ∞ f (window s b) := by
  refine ⟨fun h => h.smoothOn, fun h z hz => ?_⟩
  obtain ⟨U, g, ho, hm, hg, he⟩ := (Coulomb.Window.Cap.germ hsb isOpen_univ h hz).open_extension
  exact ⟨g, U, ho, hm, hg, he⟩

/-- A smooth path into `C_b^m` has successive continuous norm derivatives within the interval. -/
theorem bounded_jets (hsb : s < b) {g : ℝ → X → V} : BoundedPath s b ⊤ m g ↔
    ∃ (F : ℝ → Cb m V) (u : ℕ → ℝ → Cb m V), Time.IsJet (Icc s b) ⊤ F u ∧
      ∀ t ∈ Icc s b, Cb.field (F t) = g t := by
  simp only [BoundedPath, path_iff hsb, exists_and_right]

end Smooth

section Square

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem square_path (hsb : s < b) (F : ℝ → H m V) : Connection.Buffer.Path s b ⊤ F ↔
    ∃ u : ℕ → ℝ → W m V, Time.IsJet (Icc s b) ⊤ (fun t => square m V (F t)) u := by
  have h₁ : Connection.Buffer.Path s b ⊤ F ↔ ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω) F (Icc s b) := by
    rw [Connection.Buffer.Path, if_neg hsb.ne]
  exact h₁.trans ((curve_iff (k := ⊤) (y := F) hsb).symm.trans
    (Time.contDiffOn_iff_jet (uniqueDiffOn_Icc hsb)))

/-- A smooth path into `H^m` has successive continuous norm derivatives within the interval, for the
square sum norm over the weak multi-indices. -/
theorem square_jets (hsb : s < b) {g : ℝ → X → V} :
    SobolevPath s b ⊤ m g ↔ ∃ (F : ℝ → W m V) (u : ℕ → ℝ → W m V),
      Time.IsJet (Icc s b) ⊤ F u ∧ ∀ t ∈ Icc s b, W.value m (F t) =ᵐ[volume] g t := by
  constructor
  · rintro ⟨F, hF, he⟩
    obtain ⟨u, hu⟩ := (square_path hsb F).mp hF
    refine ⟨fun t => square m V (F t), u, hu, fun t ht => ?_⟩
    rw [value_square]
    exact he t ht
  · rintro ⟨F, u, hu, he⟩
    have hs : (fun t => square m V ((square m V).symm (F t))) = F :=
      funext fun t => (square m V).apply_symm_apply (F t)
    refine ⟨fun t => (square m V).symm (F t), (square_path hsb _).mpr ⟨u, ?_⟩, fun t ht => ?_⟩
    · rw [hs]
      exact hu
    · have h := value_square (r := m) ((square m V).symm (F t))
      rw [(square m V).apply_symm_apply] at h
      rw [← h]
      exact he t ht

end Square

/-! ### The coordinate matrices of the geometric data -/

section Geometry

variable {S : ℝ} (B : Optical.Lapse.Framed S)

/-- The columns of X are the coordinate vectors of the spatial frame. -/
theorem frameArray_column (t : ℝ) (x : X) (i : Fin 3) :
    WithLp.toLp 2 (fun p => frameArray B t x p i) = (B.e i.succ (t,x)).2 := rfl

/-- In coordinate products k is the matrix `(k(∂_p,∂_q))`. The frame components are the entries of
`Xᵀ k X`. -/
theorem frame_second (t : ℝ) (x : X) (i j : Fin 3) :
    B.k (t,x) (B.e i.succ (t,x)).2 (B.e j.succ (t,x)).2 =
      ((frameArray B t x)ᵀ * secondArray B t x * frameArray B t x) i j := by
  have hv (v : X) : ((0:ℝ),v) = ∑ p, v p • ((0:ℝ),axis p) := by
    refine Prod.ext (by simp [Prod.fst_sum]) ?_
    rw [Prod.snd_sum]
    ext q
    simp [axis, Pi.single_apply]
  have hk (u v : X) : B.k (t,x) u v = ∑ q, (∑ p, u p * B.k (t,x) (axis p) (axis q)) * v q := by
    rw [B.k_pair, hv u, hv v]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, ← Finset.sum_neg_distrib,
      Finset.sum_mul, B.k_pair, mul_neg, neg_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [hk, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.mul_apply]
  rfl

end Geometry

end Curvature.LowReference
