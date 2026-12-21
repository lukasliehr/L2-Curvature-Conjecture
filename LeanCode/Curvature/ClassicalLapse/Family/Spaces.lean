import Curvature.ClassicalLapse.Family.Norms
import Curvature.Weighted.WeakCalculus.Partial
import Curvature.Sobolev.LocalTools

/-!
# The Sobolev and Lebesgue classes in a chart system

The weak graph on one region and the product over chart indices
both use the sum norm. The graph is closed, including on an unbounded
region, by passing to limits in compactly supported tests.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.ClassicalLapse
open Harmonic (X metricMatrix volumeMeasure)
open Green (Comparison closedTail endCore endTail covectorLength)
open Weighted (exterior Region)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
open Extension.Classical (Wnorm MemW classicalPartial MatArray)
open Weighted (JetIndex vol Index)
open Sobolev (classicalGradient)

open Sobolev (HasWeakPartial HasWeakDeriv TendstoLocalL2)
open Weighted (zeroIndex derivative)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q N : ℕ} {U : Region}

abbrev Derivatives (U : Region) (q : ℕ) (E : Type*) [NormedAddCommGroup E] :=
  PiLp 1 fun _ : JetIndex q => Lp E 2 (vol U)

def chartH (U : Region) (q : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ (Derivatives U q E) where
  carrier := {u | ∀ β : JetIndex q, HasWeakPartial U β.val (u (zeroIndex q)) (u β)}
  zero_mem' := by
    intro β
    have hz : HasWeakPartial U β.val (0 : X → E) 0 :=
      ⟨locallyIntegrableOn_zero,locallyIntegrableOn_zero,fun _ => by simp⟩
    exact HasWeakDeriv.congr hz (Lp.coeFn_zero _ _ _).symm (Lp.coeFn_zero _ _ _).symm
  add_mem' := by
    intro u v hu hv β
    exact (HasWeakDeriv.add (hu β) (hv β)).congr
      (Lp.coeFn_add (u (zeroIndex q)) (v (zeroIndex q))).symm
      (Lp.coeFn_add (u β) (v β)).symm
  smul_mem' := by
    intro c u hu β
    exact (HasWeakDeriv.smul (hu β) c).congr
      (Lp.coeFn_smul c (u (zeroIndex q))).symm (Lp.coeFn_smul c (u β)).symm

namespace chartH

theorem closed (U : Region) (q : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsClosed (chartH U q E : Set (Derivatives U q E)) := by
  apply IsSeqClosed.isClosed
  intro f u hf hu
  have ht (β : JetIndex q) : TendstoLocalL2 U (fun j => ⇑(f j β)) atTop (u β) := by
    refine TendstoLocalL2.of_restrict (Lp.memLp (u β)) ?_
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun j => f j β) (u β)).mp
    let P : Derivatives U q E →L[ℝ] Lp E 2 (vol U) :=
      PiLp.proj 1 (fun _ : JetIndex q => Lp E 2 (vol U)) β
    exact (P.continuous.tendsto u).comp hu
  intro β
  exact HasWeakDeriv.closed (fun j => hf j β) (ht (zeroIndex q)) (ht β)

instance [CompleteSpace E] : CompleteSpace (chartH U q E) :=
  (closed U q E).isComplete.completeSpace_coe

theorem norm_eq (v : chartH U q E) : ‖v‖ = ∑ β, ‖v.val β‖ := PiLp.norm_eq_of_L1 _

theorem ext [CompleteSpace E] {u v : chartH U q E}
    (h : u.val (zeroIndex q) = v.val (zeroIndex q)) : u = v :=
  Subtype.ext (PiLp.ext fun β => Lp.ext (HasWeakDeriv.eq_of_source
    (u.property β) (v.property β) (by rw [h])))

theorem slot {u : X → E} (h : MemW U q 2 u) (β : JetIndex q) :
    MemLp (derivative U β.val u) 2 (vol U) :=
  ⟨(HasWeakDeriv.target (h.2.1 β)).aestronglyMeasurable,
    ENNReal.sum_lt_top.mp h.2.2 β (Finset.mem_univ _)⟩

def ofMem {u : X → E} (h : MemW U q 2 u) : chartH U q E := by
  refine ⟨WithLp.toLp 1 fun β => (slot h β).toLp _,fun β => ?_⟩
  have he : derivative U (zeroIndex q).val u = u := Weighted.derivative_zero _ _
  exact HasWeakDeriv.congr (h.2.1 β)
    ((slot h (zeroIndex q)).coeFn_toLp.trans (EventuallyEq.of_eq he)).symm
    (slot h β).coeFn_toLp.symm

theorem norm_ofMem {u : X → E} (h : MemW U q 2 u) :
    ‖ofMem h‖ = (Wnorm U q 2 u).toReal := by
  rw [norm_eq,Wnorm,ENNReal.toReal_sum (fun β hβ => (ENNReal.sum_lt_top.mp h.2.2 β hβ).ne)]
  refine Finset.sum_congr rfl fun β _ => ?_
  exact Lp.norm_toLp (derivative U β.val u) (slot h β)

end chartH

abbrev AtlasH (N q : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  PiLp 1 fun i : Fin (N+1) => ↥(chartH (Ω i) q E)

abbrev AtlasLp (N : ℕ) (p : ℝ≥0∞) (E : Type*) [NormedAddCommGroup E] :=
  PiLp 1 fun i : Fin (N+1) => Lp E p (vol (Ω i))

def InH.toAtlas {u : Fin (N+1) → X → E} (h : InH q u) : AtlasH N q E :=
  WithLp.toLp 1 fun i => chartH.ofMem (h i)

theorem InH.norm_eq {u : Fin (N+1) → X → E} (h : InH q u) :
    ‖h.toAtlas‖ = (hSize q u).toReal := by
  rw [PiLp.norm_eq_of_L1,hSize,ENNReal.toReal_sum (fun i _ => (h i).2.2.ne)]
  exact Finset.sum_congr rfl fun i _ => chartH.norm_ofMem (h i)

end Curvature.ClassicalLapse
