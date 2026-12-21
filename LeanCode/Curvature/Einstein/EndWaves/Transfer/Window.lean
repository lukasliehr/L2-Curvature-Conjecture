import Curvature.Einstein.EndWaves.Transfer.Slices
import Curvature.Einstein.EndWaves.Transfer.WeightedValue
import Curvature.Einstein.State.Energy
import Curvature.Einstein.WeightedSobolev

/-!
# The hypotheses of the multiplier estimate

Lemma 27.40 (`st:fm029-4:multiplier-energy`). The state is specified
only in C¹ of H². Classical smoothness is an independent local property
of the reduced metric. No higher Sobolev hypotheses are made.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator BoundedContinuousFunction
noncomputable section

namespace Curvature.Einstein.EndWaves.Transfer

open Sobolev (axis Hs classicalGradient)
open Iteration (Domain Order size)
open Reduction (State E)
open StateEquation (state)

def metricRow (g : X → Sym 4) : Iteration.Field E := slice (entryEquiv 4 ∘ g)

def stateRow (g : X → Sym 4) : Iteration.Field State := slice (state g)

def velocity (g : X → Sym 4) : Iteration.Field State :=
  slice (fun z => fderiv ℝ (state g) z (axis 0))

def gradient (g : X → Sym 4) (t : ℝ) := classicalGradient (stateRow g t)

def W (p : Domain → ℝ) (g : X → Sym 4) (i : Fin 3) : Iteration.Field State :=
  fun t x => p x • gradient g t x i

def Z (p : Domain → ℝ) (g : X → Sym 4) (t : ℝ) :=
  (eLpNorm (p • gradient g t) 2 volume).toReal

def pair (g : X → Sym 4) (t : ℝ) (x : Domain) :
    WithLp 2 (State × StateEquation.Gradient) :=
  WithLp.toLp 2 (stateRow g t x,gradient g t x)

def speed (p : Domain → ℝ) (x : Domain) := ‖fderiv ℝ p x‖

def error (p : Domain → ℝ) (g : X → Sym 4) (t : ℝ) :=
  (eLpNorm (speed p • pair g t) 2 volume).toReal

structure Cutoff (p : Domain → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ p
  bounded : ∃ C : ℝ, ∀ x, ‖p x‖ ≤ C
  boundD : ∃ C : ℝ, ∀ x, ‖fderiv ℝ p x‖ ≤ C

structure Window (Λ L T : ℝ) (g : X → Sym 4) where
  elliptic : 1 ≤ Λ
  cap : 1 ≤ L
  time : 0 < T
  short : T ≤ 1
  Ω : Set X
  domain : IsOpen Ω
  slab : ∀ t ∈ Icc (-T) T, ∀ x, point t x ∈ Ω
  smooth : ContDiffOn ℝ ∞ g Ω
  values : MapsTo g Ω (Filled.K Λ)
  reduced : ∀ z ∈ Ω, reducedAt g z
  lift : ℝ → Order State 2
  regular : ContDiffOn ℝ 1 lift (Icc (-T) T)
  represents : ∀ t ∈ Icc (-T) T, (Wave.physical 2 (lift t) : Domain → State) =ᵐ[volume] stateRow g t
  bound : ∀ t ∈ Icc (-T) T, size 2 (stateRow g t) ≤ L

namespace Window
variable {Λ L T t : ℝ} {g : X → Sym 4} (h : Window Λ L T g)
local notation "I" => Icc (-T) T

include h

theorem unique : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (show -T < T by linarith [h.time])

theorem metric_smooth (ht : t ∈ I) : ContDiff ℝ ∞ (metricRow g t) :=
  slice_smooth h.domain ((entryEquiv 4).contDiff.comp_contDiffOn h.smooth) (h.slab _ ht)

theorem state_smooth (ht : t ∈ I) : ContDiff ℝ ∞ (stateRow g t) :=
  slice_smooth h.domain (StateEquation.state_smooth h.domain h.smooth) (h.slab _ ht)

theorem velocity_smooth (ht : t ∈ I) : ContDiff ℝ ∞ (velocity g t) :=
  slice_smooth h.domain (((StateEquation.state_smooth h.domain h.smooth).fderiv_of_isOpen
    h.domain (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).clm_apply contDiffOn_const) (h.slab _ ht)

theorem values_at (ht : t ∈ I) (x) : Reduction.decode (metricRow g t x) ∈ Filled.K Λ := by
  change (entryEquiv 4).symm (entryEquiv 4 _) ∈ _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact h.values (h.slab t ht x)

theorem metric_diff (ht : t ∈ I) (x) (i : Fin 4) :
    fderiv ℝ (entryEquiv 4 ∘ g) (point t x) (axis i) = Reduction.row i (stateRow g t x) := by
  have hd := (h.smooth.contDiffAt (h.domain.mem_nhds (h.slab t ht x))).differentiableAt (by simp)
  have he := congrFun (StateEquation.state_jet g (point t x)) i
  rw [((entryEquiv 4).hasFDerivAt.comp _ hd.hasFDerivAt).fderiv]
  apply Reduction.decode.injective
  exact ((entryEquiv 4).symm_apply_apply _).trans he.symm

theorem metric_time (ht : t ∈ I) (x) : HasDerivAt (fun s => metricRow g s x)
    (Reduction.row 0 (stateRow g t x)) t := by
  rw [← h.metric_diff ht]
  exact slice_time ((((entryEquiv 4).contDiff.comp_contDiffOn h.smooth).contDiffAt
    (h.domain.mem_nhds (h.slab t ht x))).differentiableAt (by simp))

theorem metric_space (ht : t ∈ I) (x) (i : Fin 3) :
    fderiv ℝ (metricRow g t) x (axis i) = Reduction.row i.succ (stateRow g t x) := by
  rw [← h.metric_diff ht]
  exact (slice_space ((((entryEquiv 4).contDiff.comp_contDiffOn h.smooth).contDiffAt
    (h.domain.mem_nhds (h.slab t ht x))).differentiableAt (by simp)) i).symm

theorem velocity_ae (ht : t ∈ I) :
    (Wave.physical 2 (derivWithin h.lift I t) : Domain → State) =ᵐ[volume] velocity g t := by
  let R := Hs.representativeMap (d := 3) (E := State) (s := (↑(2:ℕ) : ℝ)) (by norm_num)
  let V := derivWithin h.lift I t
  have he (s) (hs : s ∈ I) : ⇑(R (h.lift s)) = stateRow g s :=
    (Continuous.ae_eq_iff_eq volume (R _).continuous (h.state_smooth hs).continuous).mp
      ((Hs.realRepresentative_ae (by norm_num) _ _).trans (h.represents s hs))
  have hd := (h.regular.differentiableOn one_ne_zero _ ht).hasDerivWithinAt
  have hh (x : Domain) : HasDerivWithinAt (fun s => stateRow g s x) (R V x) I t := by
    let A := (BoundedContinuousFunction.evalCLM ℝ x : (Domain →ᵇ State) →L[ℝ] State).comp R
    exact (A.hasFDerivAt.comp_hasDerivWithinAt t hd).congr_of_mem
      (fun r hr => (congrFun (he r hr) x).symm) ht
  refine (Hs.realRepresentative_ae (by norm_num) V (Nat.cast_nonneg 2)).symm.trans
    (Eventually.of_forall fun x => ?_)
  have hf : DifferentiableAt ℝ (state g) (point t x) :=
    ((StateEquation.state_smooth h.domain h.smooth).contDiffAt
      (h.domain.mem_nhds (h.slab t ht x))).differentiableAt (by simp)
  exact ((hh x).derivWithin (h.unique _ ht)).symm.trans
    ((slice_time hf).hasDerivWithinAt.derivWithin (h.unique _ ht))

end Window
end Curvature.Einstein.EndWaves.Transfer
