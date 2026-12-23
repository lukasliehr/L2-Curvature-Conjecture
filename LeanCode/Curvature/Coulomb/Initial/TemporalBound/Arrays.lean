import Curvature.Coulomb.Initial.TemporalBound.Leaf

/-!
# Sizes of the arrays on one leaf

For `st:fd038-2:initial-connection`. All arrays of the connection are continuous on a leaf. The
sizes of the first and second frame derivatives of an array are square sums over its entries. The
acceleration is the frame derivative of the logarithm of the lapse.
-/

open Filter MeasureTheory Module Set Manifold IsManifold Matrix
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Initial.TemporalBound

open Harmonic (X)
open Bel (ChartSmooth)
open Connection
open Connection.Temporal (VacuumChart SlabFrame leaf_smooth)
open Connection.Temporal.VacuumChart (setting)
open Elliptic.ReferenceChart (Pair classicalD)
open Optical
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval (incl)
open Optical.NormalizedPhase.Product (cutClock)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

section Smooth

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) {ι : Type*}

/-- Every entry of the array is a smooth function on the spacetime. -/
abbrev SmoothArray (I : ModelWithCorners ℝ E H) (F : M → EuclideanSpace ℝ ι) : Prop :=
  ∀ k, SmoothScalar I fun p => F p k

theorem smooth_spatial : SmoothArray I C.spatialEntries := fun k =>
  (SmoothScalar.constant _).mul (C.smooth_A k.1.succ k.2.val.1 k.2.val.2)

theorem smooth_temporal : SmoothArray I C.temporalEntries := fun k =>
  (SmoothScalar.constant _).mul (C.smooth_A 0 k.2.val.1 k.2.val.2)

theorem smooth_curv : SmoothArray I (curvEntries C) := fun k =>
  (SmoothScalar.constant _).mul (C.smooth_F k.1 k.2.1 k.2.2.1 k.2.2.2)

theorem smooth_accel : SmoothArray I (accelEntries C) := fun i => C.smooth_a i

variable {C} {F : M → EuclideanSpace ℝ ι}

theorem SmoothArray.deriv (hF : SmoothArray I F) : SmoothArray I (C.derivArray F) := fun k =>
  (hF k.2).directional (C.smooth k.1.succ)

theorem SmoothArray.time (hF : SmoothArray I F) : SmoothArray I (C.timeArray F) := fun k =>
  (hF k).directional (C.smooth 0)

end Smooth

variable {V : VacuumChart} {E : Fin 3 → Event → X} (h : SlabFrame V.space E) (r : V.J) (x : X)

/-- Smooth arrays are continuous on a leaf. -/
theorem SmoothArray.leaf {ι : Type*} {F : V.J × X → EuclideanSpace ℝ ι}
    (hF : SmoothArray A F) : Continuous fun x : X => F (r,x) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k =>
    (hF k).mdifferentiable.continuous.comp (Continuous.prodMk_right r))

section Sums

variable {ι : Type*} [Fintype ι] {F : V.J × X → EuclideanSpace ℝ ι} {f : ι → Event → ℝ}
  (hF : ∀ k, (fun q => F q k) = f k ∘ incl) (hf : ∀ k, ChartSmooth V.space.slab (f k))
include hF hf

/-- `|dF|² = ∑ₖ |dF_k|²`. -/
theorem first_sum : ‖(setting h).derivArray F (r,x)‖ ^ 2 =
    ∑ k, ‖classicalD (frameMatrix E r) (fun y => f k (r.val,y)) x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_
  change (setting h).d (fun q => F q k) (r,x) i = _
  rw [hF k]
  exact leaf_d h r x (hf k) i

/-- `|ddF|² = ∑ₖ |ddF_k|²`. -/
theorem second_sum : ‖(setting h).derivArray ((setting h).derivArray F) (r,x)‖ ^ 2 =
    ∑ k, ‖classicalD (frameMatrix E r)
      (classicalD (frameMatrix E r) fun y => f k (r.val,y)) x‖ ^ 2 := by
  have h₁ (i j : Fin 3) (k : ι) : (setting h).derivArray ((setting h).derivArray F) (r,x)
      (i,(j,k)) = classicalD (frameMatrix E r)
        (classicalD (frameMatrix E r) fun y => f k (r.val,y)) x i j := by
    change (setting h).d (fun q => (setting h).d (fun q => F q k) q j) (r,x) i = _
    rw [hF k]
    exact leaf_dd h r x (hf k) i j
  have h₂ (k : ι) : ‖classicalD (frameMatrix E r)
      (classicalD (frameMatrix E r) fun y => f k (r.val,y)) x‖ ^ 2 =
      ∑ i, ∑ j, (classicalD (frameMatrix E r)
        (classicalD (frameMatrix E r) fun y => f k (r.val,y)) x i j) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ => EuclideanSpace.real_norm_sq_eq _
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fintype.sum_prod_type,h₁,h₂]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm

end Sums

/-- The acceleration `a_i = e_i (log n)` on a leaf. -/
theorem accel_leaf : accelEntries (setting h) (r,x) =
    classicalD (frameMatrix E r) (fun y => Real.log (V.space.n (r.val,y))) x := by
  let P := h.chart V.maximal
  have hl : ChartSmooth V.space.slab fun z => Real.log (V.space.n z) :=
    P.smooth_n.mapOn isOpen_compl_singleton Real.contDiffOn_log fun z hz => (P.n_pos hz).ne'
  refine PiLp.ext fun i => ((setting h).acceleration_log i (r,x)).trans ?_
  have he : (fun q => Real.log (lapse A V.space.field (cutClock V.J) q)) =
      (fun z => Real.log (V.space.n z)) ∘ incl :=
    funext fun q => congrArg Real.log (P.lapse_eq q)
  rw [he]
  exact leaf_d h r x hl i

/-- The lowered entries of `A₀` in the coordinates of the slab. -/
def temporalEntry (k : Unit × Pair) : Event → ℝ :=
  (h.chart V.maximal).entry 0 k.2.val.1 k.2.val.2

theorem temporal_eq (k : Unit × Pair) :
    (fun q => (setting h).temporalEntries q k) = temporalEntry h k ∘ incl :=
  funext fun q => (h.chart V.maximal).entry_eq 0 k.2.val.1 k.2.val.2 q

theorem temporalEntry_smooth (k : Unit × Pair) :
    ChartSmooth V.space.slab (temporalEntry h k) :=
  (h.chart V.maximal).entry_smooth 0 k.2.val.1 k.2.val.2

/-- The entry on the leaf. -/
def leafEntry (k : Unit × Pair) (x : X) : ℝ := (setting h).temporalEntries (r,x) k

theorem leafEntry_eq (k : Unit × Pair) :
    leafEntry h r k = fun x => temporalEntry h k (r.val,x) :=
  funext fun x => congrFun (temporal_eq h k) (r,x)

theorem leafEntry_smooth (k : Unit × Pair) : ContDiff ℝ ∞ (leafEntry h r k) := by
  rw [leafEntry_eq]
  exact leaf_smooth (temporalEntry_smooth h k) (V.mem r.property)

/-- The weak equation for an entry of `A₀`. -/
theorem leafEntry_weak (hg : Elliptic.ScalarChart.Metric (V.gram r)) (k : Unit × Pair) :
    Elliptic.ScalarChart.Weak (V.gram r) (leafEntry h r k)
      fun x => (setting h).lap (fun q => (setting h).temporalEntries q k) (r,x) := by
  rw [leafEntry_eq,temporal_eq]
  exact leaf_weak h r (temporalEntry_smooth h k) hg

end Curvature.Coulomb.Initial.TemporalBound
