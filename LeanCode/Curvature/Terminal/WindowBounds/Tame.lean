import Curvature.LowReference.ConnectionClasses
import Curvature.Terminal.WindowBounds.Norms

/-!
# Fields controlled by finitely many coefficient norms

For `st:fm198-1:coordinate-curvature`. For a family of windows with an increasing sequence of sizes
a quantity is controlled if a bound for one of the sizes bounds it. The fields of the family with
controlled norms of all orders in `C^r(I;C_b^m)` and in `C^r(I;H^m)` form the classes `𝒞` and `ℋ`
with uniform constants. They have the same rules as the classes of one window. The number of the
size depends on the orders alone, not on its bound.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal ContDiff Topology
noncomputable section

namespace Curvature.Terminal

open Bel (ChartPoint)
open Harmonic (X)
open LowReference

/-- A family of compact time windows of positive length with sizes which increase with the
order. -/
structure Windows (ι : Type*) where
  left : ι → ℝ
  right : ι → ℝ
  lt : ∀ i, left i < right i
  size : ℕ → ι → ℝ≥0∞
  mono : ∀ i, Monotone fun N => size N i

namespace Windows

variable {ι : Type*} (w : Windows ι)

/-- A quantity which is bounded in terms of a bound for one of the sizes. -/
def Controlled (q : ι → ℝ≥0∞) : Prop :=
  ∃ N, ∀ K : ℝ≥0, ∃ C : ℝ≥0, ∀ i, w.size N i ≤ K → q i ≤ C

variable {w}

theorem Controlled.of_le {q q' : ι → ℝ≥0∞} (h : w.Controlled q) (hq : ∀ i, q' i ≤ q i) :
    w.Controlled q' := by
  obtain ⟨N,h⟩ := h
  refine ⟨N,fun K => ?_⟩
  obtain ⟨C,h⟩ := h K
  exact ⟨C,fun i hi => (hq i).trans (h i hi)⟩

theorem controlled_const (C : ℝ≥0) : w.Controlled fun _ => C := ⟨0,fun _ => ⟨C,fun _ _ => le_rfl⟩⟩

theorem Controlled.add {q q' : ι → ℝ≥0∞} (h : w.Controlled q) (h' : w.Controlled q') :
    w.Controlled fun i => q i + q' i := by
  obtain ⟨N,h⟩ := h
  obtain ⟨N',h'⟩ := h'
  refine ⟨max N N',fun K => ?_⟩
  obtain ⟨C,h⟩ := h K
  obtain ⟨C',h'⟩ := h' K
  refine ⟨C+C',fun i hi => ?_⟩
  rw [ENNReal.coe_add]
  exact add_le_add (h i ((w.mono i (le_max_left _ _)).trans hi))
    (h' i ((w.mono i (le_max_right _ _)).trans hi))

theorem Controlled.mul {q q' : ι → ℝ≥0∞} (h : w.Controlled q) (h' : w.Controlled q') :
    w.Controlled fun i => q i * q' i := by
  obtain ⟨N,h⟩ := h
  obtain ⟨N',h'⟩ := h'
  refine ⟨max N N',fun K => ?_⟩
  obtain ⟨C,h⟩ := h K
  obtain ⟨C',h'⟩ := h' K
  refine ⟨C*C',fun i hi => ?_⟩
  rw [ENNReal.coe_mul]
  exact mul_le_mul' (h i ((w.mono i (le_max_left _ _)).trans hi))
    (h' i ((w.mono i (le_max_right _ _)).trans hi))

theorem Controlled.sum {κ : Type*} (S : Finset κ) {q : κ → ι → ℝ≥0∞}
    (h : ∀ k ∈ S, w.Controlled (q k)) : w.Controlled fun i => ∑ k ∈ S, q k i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (controlled_const 0).of_le fun i => by simp
  | insert k S hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k S)).add (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

/-- The rule for a map which is bounded in the norms. -/
theorem Controlled.scale {q q' : ι → ℝ≥0∞} (h : w.Controlled q)
    (hq : ∃ C : ℝ≥0, ∀ i, q' i ≤ C * q i) : w.Controlled q' := by
  obtain ⟨C,hq⟩ := hq
  exact ((controlled_const C).mul h).of_le hq

variable (w)

section Classes

variable {V : Type*} [NormedAddCommGroup V]

/-- The fields with controlled norms in all spaces `C^r(I;C_b^m)`. -/
structure TameC [NormedSpace ℝ V] (f : ι → ChartPoint → V) : Prop where
  mem : ∀ i, ClassC (w.left i) (w.right i) (f i)
  bound : ∀ r m, w.Controlled fun i =>
    boundedNorm (w.left i) (w.right i) r m fun t x => f i (t,x)

/-- The fields with controlled norms in all spaces `C^r(I;H^m(dx))`. -/
structure TameH [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (f : ι → ChartPoint → V) :
    Prop where
  mem : ∀ i, ClassH (w.left i) (w.right i) (f i)
  bound : ∀ r m, w.Controlled fun i =>
    sobolevNorm (w.left i) (w.right i) r m fun t x => f i (t,x)

end Classes

variable {w} {U V W : Type*} [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedAddCommGroup W]

theorem bounded_order [NormedSpace ℝ V] {a b : ℝ} {f : ChartPoint → V} (h : ClassC a b f)
    (r m : ℕ) : Coulomb.Window.BoundedPath a b r m fun t x => f (t,x) := by
  obtain ⟨F,hF,he⟩ := h.path m
  exact ⟨F,path_order hF r,he⟩

theorem sobolev_order [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {a b : ℝ}
    {f : ChartPoint → V} (h : ClassH a b f) (r m : ℕ) :
    Coulomb.Window.SobolevPath a b r m fun t x => f (t,x) := by
  obtain ⟨F,hF,he⟩ := h.path m
  exact ⟨F,path_order hF r,he⟩

namespace TameC

variable [NormedSpace ℝ U] [NormedSpace ℝ V] [NormedSpace ℝ W] {f g : ι → ChartPoint → V}

theorem congr (hf : w.TameC f) (he : ∀ i, EqOn (g i) (f i) (window (w.left i) (w.right i))) :
    w.TameC g where
  mem i := (hf.mem i).congr (he i)
  bound r m := (hf.bound r m).of_le fun i => by
    obtain ⟨F,hF,h⟩ := bounded_order (hf.mem i) r m
    rw [boundedNorm_eq hF h,boundedNorm_eq (f := fun t x => g i (t,x)) hF fun t ht =>
      (h t ht).trans (funext fun x => (he i ⟨ht,mem_univ x⟩).symm)]

theorem const (c : V) : w.TameC fun _ _ => c where
  mem _ := .const c
  bound r m := by
    obtain ⟨C,hC⟩ := boundedNorm_const c r m
    exact (controlled_const C).of_le fun i => hC _ _

theorem apply₂ (T : U →L[ℝ] V →L[ℝ] W) {u : ι → ChartPoint → U} (hu : w.TameC u)
    (hf : w.TameC f) : w.TameC fun i z => T (u i z) (f i z) where
  mem i := (hu.mem i).apply₂ T (hf.mem i)
  bound r m := by
    obtain ⟨C,hC⟩ := boundedNorm_apply₂ T r m
    exact ((hu.bound r m).mul (hf.bound r m)).scale ⟨C,fun i =>
      hC (w.lt i) (bounded_order (hu.mem i) r m) (bounded_order (hf.mem i) r m)⟩

theorem linear (hf : w.TameC f) (T : V →L[ℝ] W) : w.TameC fun i z => T (f i z) :=
  (apply₂ (ContinuousLinearMap.smulRightL ℝ ℝ (V →L[ℝ] W) (ContinuousLinearMap.id ℝ ℝ) T)
    (const (1:ℝ)) hf).congr fun i z _ => (one_smul ℝ (T (f i z))).symm

theorem add (hf : w.TameC f) (hg : w.TameC g) : w.TameC fun i z => f i z + g i z where
  mem i := (hf.mem i).add (hg.mem i)
  bound r m := ((hf.bound r m).add (hg.bound r m)).of_le fun i =>
    boundedNorm_add (w.lt i) (bounded_order (hf.mem i) r m) (bounded_order (hg.mem i) r m)

theorem space (hf : w.TameC f) (p : Fin 3) : w.TameC fun i => spacePartial p (f i) where
  mem i := (hf.mem i).space (w.lt i) p
  bound r m := by
    obtain ⟨C,hC⟩ := boundedNorm_partial V r m p
    exact (hf.bound r (m+1)).scale ⟨C,fun i => hC (f := fun t x => f i (t,x)) (w.lt i)
      (bounded_order (hf.mem i) r (m+1))⟩

theorem time (hf : w.TameC f) : w.TameC fun i => timeDerivative (w.left i) (w.right i) (f i) where
  mem i := (hf.mem i).time (w.lt i)
  bound r m := (hf.bound (r+1) m).of_le fun i => boundedNorm_time (w.lt i) (hf.mem i)

/-- The product of scalar fields. -/
theorem mul {u v : ι → ChartPoint → ℝ} (hu : w.TameC u) (hv : w.TameC v) :
    w.TameC fun i z => u i z * v i z := hu.apply₂ (ContinuousLinearMap.mul ℝ ℝ) hv

end TameC

namespace TameH

variable [NormedSpace ℝ U] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {f g : ι → ChartPoint → V}

theorem congr (hf : w.TameH f) (he : ∀ i, EqOn (g i) (f i) (window (w.left i) (w.right i))) :
    w.TameH g where
  mem i := (hf.mem i).congr (he i)
  bound r m := (hf.bound r m).of_le fun i => by
    obtain ⟨F,hF,h⟩ := sobolev_order (hf.mem i) r m
    rw [sobolevNorm_eq hF h,sobolevNorm_eq (f := fun t x => g i (t,x)) hF fun t ht =>
      (h t ht).trans (.of_eq (funext fun x => (he i ⟨ht,mem_univ x⟩).symm))]

theorem zero : w.TameH fun _ _ => (0:V) where
  mem _ := .zero
  bound r m := (controlled_const 0).of_le fun i => by rw [sobolevNorm_zero,ENNReal.coe_zero]

theorem apply₂ (T : U →L[ℝ] V →L[ℝ] W) {u : ι → ChartPoint → U} (hu : w.TameC u)
    (hf : w.TameH f) : w.TameH fun i z => T (u i z) (f i z) where
  mem i := ClassH.apply₂ T (hu.mem i) (hf.mem i)
  bound r m := by
    obtain ⟨C,hC⟩ := sobolevNorm_apply₂ T r m
    exact ((hu.bound r m).mul (hf.bound r m)).scale ⟨C,fun i =>
      hC (w.lt i) (bounded_order (hu.mem i) r m) (sobolev_order (hf.mem i) r m)⟩

theorem linear (hf : w.TameH f) (T : V →L[ℝ] W) : w.TameH fun i z => T (f i z) :=
  (apply₂ (ContinuousLinearMap.smulRightL ℝ ℝ (V →L[ℝ] W) (ContinuousLinearMap.id ℝ ℝ) T)
    (TameC.const (1:ℝ)) hf).congr fun i z _ => (one_smul ℝ (T (f i z))).symm

theorem add (hf : w.TameH f) (hg : w.TameH g) : w.TameH fun i z => f i z + g i z where
  mem i := (hf.mem i).add (hg.mem i)
  bound r m := ((hf.bound r m).add (hg.bound r m)).of_le fun i =>
    sobolevNorm_add (w.lt i) (sobolev_order (hf.mem i) r m) (sobolev_order (hg.mem i) r m)

theorem sum {κ : Type*} (S : Finset κ) {u : κ → ι → ChartPoint → V}
    (h : ∀ k ∈ S, w.TameH (u k)) : w.TameH fun i z => ∑ k ∈ S, u k i z := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero
  | insert k S hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k S)).add (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem space (hf : w.TameH f) (p : Fin 3) : w.TameH fun i => spacePartial p (f i) where
  mem i := (hf.mem i).space (w.lt i) p
  bound r m := by
    obtain ⟨C,hC⟩ := sobolevNorm_partial V r m p
    exact (hf.bound r (m+1)).scale ⟨C,fun i => hC (f := fun t x => f i (t,x)) (w.lt i)
      (sobolev_order (hf.mem i) r (m+1)) fun t ht => slice_smooth (hf.mem i).smooth ht⟩

theorem time (hf : w.TameH f) : w.TameH fun i => timeDerivative (w.left i) (w.right i) (f i) where
  mem i := (hf.mem i).time (w.lt i)
  bound r m := (hf.bound (r+1) m).of_le fun i => sobolevNorm_time (w.lt i) (hf.mem i)

theorem toC (hf : w.TameH f) : w.TameC f where
  mem i := (hf.mem i).toC
  bound r m := by
    obtain ⟨C,hC⟩ := boundedNorm_embedding V r m
    exact (hf.bound r (m+2)).scale ⟨C,fun i => hC (w.lt i) (sobolev_order (hf.mem i) r (m+2))
      fun t ht => (slice_smooth (hf.mem i).smooth ht).continuous⟩

/-- The product of scalar fields. -/
theorem mul {u v : ι → ChartPoint → ℝ} (hu : w.TameC u) (hv : w.TameH v) :
    w.TameH fun i z => u i z * v i z := apply₂ (ContinuousLinearMap.mul ℝ ℝ) hu hv

theorem neg {u : ι → ChartPoint → ℝ} (hu : w.TameH u) : w.TameH fun i z => -u i z :=
  (mul (TameC.const (-1:ℝ)) hu).congr fun _ _ _ => (neg_one_mul _).symm

theorem sub {u v : ι → ChartPoint → ℝ} (hu : w.TameH u) (hv : w.TameH v) :
    w.TameH fun i z => u i z - v i z :=
  (hu.add hv.neg).congr fun _ _ _ => sub_eq_add_neg _ _

end TameH

end Windows
end Curvature.Terminal
