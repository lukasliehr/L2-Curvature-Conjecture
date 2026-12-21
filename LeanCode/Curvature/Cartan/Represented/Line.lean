import Curvature.Cartan.Represented.Phase
import Curvature.Atoms.Slicing

/-!
# Phase substitution on a normal line

Definition 122.11 (`st:cartan-wave:represented`), step 4. Work on
the actual open time cut. The nonnegative change of variables applies
there directly, including when it is empty.
-/

open Filter MeasureTheory Set Module TopologicalSpace IsManifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Cartan.PhaseFamily
open Angular (Sphere)
open Harmonic (X)
open Temporal (Leaf)
open Connection (Setting)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} {C : Setting I g t} {J : Time.Domain} {a : J} {b : ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {Φ : ℝ × Leaf J t a → M} {Γ : Type*} [MeasurableSpace Γ] [MeasurableSpace M]
    {h : ReferenceSlab C J a b Φ} {C₀ : ℝ} {ν : Measure Γ} (P : PhaseFamily h C₀ ν)
    (γ : Γ) (w : Sphere)

theorem derivative_le (p : M) (hp : t p ∈ interior (P.cut γ)) (i : Fin 4) :
    |Connection.D I (C.e i) (P.u γ w) p| ≤ (P.B γ w p)⁻¹ := by
  let L := P.L γ w p
  have ht : g p L (C.e 0 p) = -1 := by rw [C.e_zero]; exact P.normalized _ _ _ hp
  have hs : ∑ j : Fin 3, g p L (C.e j.succ p) ^ 2 = 1 := by
    have H := congrArg (g p L) (C.decompose p L)
    change g p L L = _ at H
    rw [show g p L L = 0 from P.null γ w p hp, map_sum, Fin.sum_univ_succ] at H
    simp only [map_smul, smul_eq_mul, Connection.sign_zero, Connection.sign_succ, one_mul, ht,
      ← sq] at H
    linarith
  have hb : |g p L (C.e i p)| ≤ 1 := by
    cases i using Fin.cases with
    | zero => simp [ht]
    | succ i =>
      have hi := Finset.single_le_sum (s := Finset.univ)
        (f := fun j : Fin 3 => g p L (C.e j.succ p) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact abs_le_one_iff_mul_self_le_one.mpr (by rw [← sq]; exact hi.trans_eq hs)
  rw [Connection.D, P.differential _ _ _ hp, abs_mul,
    abs_of_pos (inv_pos.mpr (P.positive γ w p hp))]
  exact mul_le_of_le_one_right (inv_pos.mpr (P.positive γ w p hp)).le hb

def path (x : Leaf J t a) (s : ℝ) := P.u γ w (Φ (s,x))

def speed (x : Leaf J t a) (s : ℝ) :=
  -(lapse I g t (Φ (s,x)) * (P.B γ w (Φ (s,x)))⁻¹)

theorem path_deriv (x : Leaf J t a) {s : ℝ} (hs : s ∈ interior (P.cut γ)) :
    HasDerivAt (P.path γ w x) (P.speed γ w x s) s := by
  let p := Φ (s,x)
  have ht : t p = s := h.product.level _ (P.cut_sub _ (interior_subset hs)) x
  have hj : s ∈ interior J.carrier := interior_mono (P.cut_sub _) hs
  have he : I.IsInteriorPoint p := (h.slab.interior p).mpr (ht.symm ▸ hj)
  have hx : (extChartAt I p).target ∈ 𝓝 (extChartAt I p p) :=
    mem_interior_iff_mem_nhds.mp (I.isInteriorPoint_iff.mp he)
  have hp : t p ∈ interior (P.cut γ) := ht.symm ▸ hs
  have hu := (P.smooth γ w).contMDiffAt
    ((isOpen_interior.preimage h.product.clock_smooth.continuous).mem_nhds hp)
  have hd := ((Current.scalar_entry_smooth hu).contDiffAt hx).differentiableAt (by simp)
  have hc : ContinuousOn (fun r => Φ (r,x)) J.carrier :=
    continuousOn_iff_continuous_restrict.mpr
      (h.product.embedding.continuous.comp (continuous_id.prodMk continuous_const))
  have hv := (h.product.velocity s (interior_subset hj) x p (mem_extChartAt_source _)).hasDerivAt
    (mem_interior_iff_mem_nhds.mp hj)
  have H := hd.hasFDerivAt.comp_hasDerivAt s hv
  have hD := Current.scalar_entry_deriv_at (hu.mdifferentiableAt (by simp))
    (mem_extChartAt_source (I := I) p) (normalVelocity I g t p)
  rw [fderivWithin_of_mem_nhds hx] at hD
  conv_rhs at hD =>
    rw [normalVelocity, map_smul,smul_eq_mul, P.differential γ w p hp,
      P.normalized _ _ _ hp,mul_neg_one,mul_neg]
  erw [hD] at H
  apply H.congr_of_eventuallyEq
  filter_upwards [(hc.continuousAt (mem_interior_iff_mem_nhds.mp hj)).preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := I) p)] with r hr
  exact congrArg (P.u γ w) ((extChartAt I p).left_inv hr).symm

theorem path_injective (x : Leaf J t a) : InjOn (P.path γ w x) (interior (P.cut γ)) := by
  apply StrictAntiOn.injOn
  have hv : Convex ℝ (interior (P.cut γ)) := (P.cut_ord γ).convex.interior
  refine strictAntiOn_of_hasDerivWithinAt_neg hv
    (fun s hs => (P.path_deriv γ w x hs).continuousAt.continuousWithinAt)
    (f' := P.speed γ w x) (fun s hs => (P.path_deriv γ w x (interior_subset hs)).hasDerivWithinAt) ?_
  intro s hs
  have ht := h.product.level s (P.cut_sub γ (interior_subset (interior_subset hs))) x
  exact neg_neg_of_pos (mul_pos (h.slab.lapse_pos _) (inv_pos.mpr
    (P.positive γ w _ (by rw [ht]; exact interior_subset hs))))

theorem line_bound (x : Leaf J t a) (q : ℝ → ℂ) :
    (∫⁻ s in interior (P.cut γ), ENNReal.ofReal |P.speed γ w x s| *
      ‖q (P.path γ w x s)‖ₑ ^ 2) ≤ ∫⁻ v, ‖q v‖ₑ ^ 2 := by
  rw [← lintegral_image_eq_lintegral_abs_deriv_mul isOpen_interior.measurableSet
    (fun _ hs => (P.path_deriv γ w x hs).hasDerivWithinAt) (P.path_injective γ w x)
      (fun v => ‖q v‖ₑ ^ 2)]
  exact setLIntegral_le_lintegral _ _

end Curvature.Cartan.PhaseFamily
