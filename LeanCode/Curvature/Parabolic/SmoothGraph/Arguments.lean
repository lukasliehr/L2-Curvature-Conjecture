import Curvature.Parabolic.SmoothGraph.Direction
import Curvature.Parabolic.SmoothGraph.Substitute

/-!
# The seven path arguments of the translated equation

The first and second displacement derivatives are ordered arrays
with two and four entries respectively. Parameter and time are
independent arguments of the autonomous substitution.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.SmoothGraph
open CurveIntegral (extend integralCLM)
open Sobolev (Domain axis)
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {hT : 0 < T} {P : Set E} {n : ℕ}

def arrayL : (Fin 2 → Curve T F) →L[ℝ] Curve T (Fin 2 → F) :=
  let f : (Fin 2 → Curve T F) →ₗ[ℝ] Curve T (Fin 2 → F) :=
    { toFun := fun v => ContinuousMap.pi v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  f.mkContinuous 1 fun v =>
    (ContinuousMap.norm_le _ (by positivity)).mpr fun t => by
      rw [one_mul]
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun i =>
        ((v i).norm_coe_le_norm t).trans (norm_le_pi_norm v i)

theorem Steps.array {U : Fin 2 → E → Curve T F} (h : ∀ i, Steps hT P n (U i)) :
    Steps hT P n (fun p => arrayL (fun i => U i p)) := by
  induction n generalizing U with
  | zero =>
    exact (arrayL (T := T) (F := F)).contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => (h i).smooth)
  | succ n ih =>
    rw [Steps]
    let V := fun i => nextPath hT (U i)
    refine ⟨(arrayL (T := T) (F := F)).contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => (h i).smooth),
      _,?_,ih (U := V) (fun i => (h i).next.2)⟩
    exact fun p hp t => hasDerivWithinAt_pi.mpr fun i => (h i).next.1 p hp t

abbrev Seven := H 4 × (Fin 2 → H 4) × (Fin 2 → Fin 2 → H 4)
abbrev Args (E : Type*) := (E × Domain 2) × ℝ × Seven
abbrev Input (E : Type*) (T : ℝ) :=
  E × Domain 2 → Curve T (H 4)

def shift (E : Type*) [Zero E] (i : Fin 2) : E × Domain 2 := (0,axis i)

def arguments (U : Input E T) (p : E × Domain 2) : Curve T (Args E) :=
  join (ContinuousMap.const _ p) (join (clock T) (join (U p)
    (join (arrayL (fun i => direction (shift E i) U p))
      (arrayL (fun i => arrayL (fun j => direction (shift E i)
        (direction (shift E j) U) p))))))

variable {Λ : Set E} {U : Input E T}

theorem Steps.arguments (h : Steps hT (Λ ×ˢ ball 0 1) n U) (ho : IsOpen Λ) :
    Steps hT (Λ ×ˢ ball 0 1) n (arguments U) := by
  have hd (i) := h.direction (ho.prod isOpen_ball) (shift E i)
  have he (i j) := (hd j).direction (ho.prod isOpen_ball) (shift E i)
  exact (Steps.stationary (f := fun p : E × Domain 2 => p) contDiffOn_id).join
    (Steps.clock.join (h.join ((Steps.array hd).join
      (Steps.array (fun i => Steps.array (he i))))))

def region (Λ : Set E) : Set (Args E) := (Λ ×ˢ ball 0 1) ×ˢ univ

omit [NormedSpace ℝ E] in
theorem region_open (ho : IsOpen Λ) : IsOpen (region Λ) :=
  (ho.prod isOpen_ball).prod isOpen_univ

def rhs (f : Args E → H 4) (U : Input E T) (p : E × Domain 2) : Curve T (H 4) :=
  lift f (arguments U p)

theorem Steps.rhs (h : Steps hT (Λ ×ˢ ball 0 1) n U) (ho : IsOpen Λ)
    {f : Args E → H 4} (hf : ContDiffOn ℝ ∞ f (region Λ)) :
    Steps hT (Λ ×ˢ ball 0 1) n (rhs f U) :=
  (h.arguments ho).substitute (region_open ho) hf fun _ hp _ => ⟨hp,mem_univ _⟩

theorem rhs_apply {f : Args E → H 4} (hf : ContDiffOn ℝ ∞ f (region Λ))
    {p : E × Domain 2} (hp : p ∈ Λ ×ˢ ball 0 1) (t : Icc (0:ℝ) T) :
    rhs f U p t = f (p,t.val,U p t,(fun i => fderiv ℝ U p (shift E i) t),
      fun i j => fderiv ℝ (direction (shift E j) U) p (shift E i) t) :=
  lift_apply hf.continuousOn (u := arguments U p) (fun _ => ⟨hp,mem_univ _⟩) t

end Curvature.Parabolic.SmoothGraph
