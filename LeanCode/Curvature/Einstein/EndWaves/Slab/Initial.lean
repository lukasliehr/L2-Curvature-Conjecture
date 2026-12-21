import Curvature.Einstein.EndWaves.Slab.Rows
import Curvature.Einstein.EndWaves.Slab.Coefficient
import Curvature.Einstein.EndWaves.Slab.Envelope

/-!
# Common initial state size

Step 3 of `st:fe001-1:waves`. The time row is a smooth coefficient
of the canonical metric applied to the uncorrected state. The same
spatial derivative rows occur before and after the correction.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.EndWaves.Slab

open CanonicalSlab (initial initialMetric initialVelocity canonicalPatch)
open ConstraintFields (Field Patch)
open Reduction (E State decode)
open Iteration (initialState_space initialState_time)
open Sobolev (axis)

variable {s : ℝ} {p : ℕ} {h k : Field} (hp : Patch univ h k)

include hp

theorem inverse_initial (x : SpatialVector) (i j : Fin 3) :
    inv (initialMetric h x) i j = (h x)⁻¹ i j := by
  have he : decode (initialMetric h x) = CanonicalData.g₀ h x :=
    congrFun (CanonicalSlab.pull_initial h k).1 x
  rw [inv,he,(canonicalPatch hp).g₀_inv (mem_univ x)]
  rfl

theorem second_initial (x : SpatialVector) : secondRow (raw h k x) = k x := by
  rw [secondRow,raw,initialState_time,Function.comp_apply,pad_val (hp.symmetric _ trivial)]
  rfl

theorem slot_zero (x : SpatialVector) (i j : Fin 3) : slot 0 i j (raw h k x) = k x i j :=
  congrArg (fun A : Mat 3 => A i j) (second_initial hp x)

theorem slot_succ (x : SpatialVector) (a i j : Fin 3) :
    slot a.succ i j (raw h k x) = CanonicalData.dh h x a i j := by
  have he : read i j ∘ initialMetric h = fun y => h y i j := by
    funext y
    change (decode (initialMetric h y)).val i.succ j.succ = _
    have hg : decode (initialMetric h y) = CanonicalData.g₀ h y :=
      congrFun (CanonicalSlab.pull_initial h k).1 y
    rw [hg,(canonicalPatch hp).g₀_val (mem_univ y)]
    rfl
  change read i j (Reduction.row a.succ (raw h k x)) = _
  rw [raw,initialState_space,CanonicalData.dh,← he,
    fderiv_comp _ (read i j).differentiableAt ((initial_smooth hp).differentiable (by simp) x),
    (read i j).hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply]

theorem velocity_initial :
    initialVelocity h k = fun x => gauge (initialMetric h x) (raw h k x) := by
  funext x
  have ht : tr (initialMetric h x) (raw h k x) = CanonicalData.trace h k x := by
    simp only [tr_apply,inverse_initial hp,slot_zero hp,CanonicalData.trace]
  have hs : (fun i => shift (initialMetric h x) i (raw h k x)) = CanonicalData.shift h x := by
    funext i
    simp only [shift_apply,inverse_initial hp,slot_succ hp,CanonicalData.shift]
  change entryEquiv 4 (CanonicalData.g₁ h k x) =
    entryEquiv 4 (velocity (initialMetric h x) (raw h k x))
  apply congrArg (entryEquiv 4)
  apply Subtype.ext
  rw [(canonicalPatch hp).g₁_val (mem_univ x),velocity_val,ht,hs,second_initial hp]

theorem velocity_smooth : ContDiff ℝ ∞ (initialVelocity h k) :=
  (entryEquiv 4).contDiff.comp (CanonicalSlab.data_smooth hp).2

theorem state_smooth : ContDiff ℝ ∞ (initial h k) :=
  Iteration.initialState_smooth (initial_smooth hp) (velocity_smooth hp)

def four : Region := Filled.outer (by norm_num : (1:ℝ) ≤ 4)

def slice (hp : Patch univ h k) (hb : ∀ x, Weighted.TensorChange.Comparable (h x) 4⁻¹ 4) :
    Iteration.Commutator.Slice four where
  G := initialMetric h
  V := raw h k
  Y := raw h k
  smoothG := initial_smooth hp
  smoothV := raw_smooth hp
  smoothY := raw_smooth hp
  values := Iteration.initial_outer (by norm_num : (1:ℝ) ≤ 4) (by
    intro x
    have he : decode (initialMetric h x) = CanonicalData.g₀ h x :=
      congrFun (CanonicalSlab.pull_initial h k).1 x
    rw [he]
    exact CanonicalSlab.data_values hp (Λ := 4) hb x)
  gradient := fun x j => (initialState_space _ _ x j).symm

omit hp
variable {g l : Field} {a b : ℝ → Field}

theorem initial_controlled (h : Truncated s p g l a b) (h₂ : 2 ≤ p) :
    Controlled s p (fun R => initial (a R) (b R)) := by
  have hv := raw_controlled h
  obtain ⟨H,_,hH⟩ := hv.sobolev
  apply controlled_rows (fun R hr => state_smooth (h.patch R hr))
  intro i
  cases i using Fin.cases with
  | zero =>
    have he (R) : Reduction.row 0 ∘ initial (a R) (b R) = initialVelocity (a R) (b R) :=
      funext fun _ => initialState_time _ _ _
    simp_rw [he]
    refine ⟨fun R hr => velocity_smooth (h.patch R hr),fun α hα => ?_⟩
    obtain ⟨B,hB,hb⟩ := gauge_bound gauge_smooth four h₂ H hα
    refine ⟨B,hB,fun R hr => ?_⟩
    dsimp only
    rw [velocity_initial (h.patch R hr)]
    exact hb (slice (h.patch R hr) (h.range R hr)) (hH R hr).1 (hH R hr).2
  | succ i =>
    have he (R) : Reduction.row i.succ ∘ initial (a R) (b R) =
        Reduction.row i.succ ∘ raw (a R) (b R) := by
      funext x
      rw [Function.comp_apply,Function.comp_apply,raw,initial,initialState_space,initialState_space]
    simp_rw [he]
    exact hv.linear (Reduction.row _)

end Curvature.Einstein.EndWaves.Slab
