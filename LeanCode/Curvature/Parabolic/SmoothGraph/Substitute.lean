import Curvature.Parabolic.SmoothGraph.Steps

/-!
# Smooth substitution in finite time jets

Only the original path is constrained to be in the open set.
The variables for its derivatives take arbitrary values.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.SmoothGraph
open CurveIntegral (extend integralCLM)
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {T : ℝ} {hT : 0 < T} {P : Set E} {n : ℕ}

def clock (T : ℝ) : Curve T ℝ := ⟨Subtype.val,continuous_subtype_val⟩

theorem Steps.clock : Steps hT P n (fun _ => SmoothGraph.clock T) := by
  cases n with
  | zero => exact contDiffOn_const
  | succ n =>
    rw [Steps]
    refine ⟨contDiffOn_const,fun _ => ContinuousMap.const _ 1,?_,
      Steps.stationary (f := fun _ => (1:ℝ)) contDiffOn_const⟩
    intro p _ t
    exact (hasDerivAt_id' (t:ℝ)).hasDerivWithinAt.congr_of_mem
      (fun r hr => CurveIntegral.extend_coe hT.le (SmoothGraph.clock T) ⟨r,hr⟩) t.property

def lift (f : F → G) (u : Curve T F) : Curve T G :=
  ContinuousMap.mkD (fun t => f (u t)) 0

variable {U V : E → Curve T F} {f : F → G} {D : Set F}

omit [NormedSpace ℝ F] [NormedSpace ℝ G] in
theorem lift_apply (hf : ContinuousOn f D) {u : Curve T F} (hu : ∀ t, u t ∈ D)
    (t : Icc 0 T) : lift f u t = f (u t) := by
  have hc : Continuous (fun t => f (u t)) := hf.comp_continuous u.continuous hu
  rw [lift,ContinuousMap.mkD_of_continuous hc]
  rfl

theorem smooth_lift (hU : ContDiffOn ℝ ∞ U P)
    (ho : IsOpen D) (hf : ContDiffOn ℝ ∞ f D)
    (h : ∀ p ∈ P, ∀ t, U p t ∈ D) :
    ContDiffOn ℝ ∞ (fun p => lift f (U p)) P :=
  (smooth_autonomous_substitute 0 T ho hf).comp hU h

def differential (f : F → G) (z : F × F) := fderiv ℝ f z.1 z.2

theorem smooth_differential (ho : IsOpen D) (hf : ContDiffOn ℝ ∞ f D) :
    ContDiffOn ℝ ∞ (differential f) (D ×ˢ univ) :=
  ((hf.fderiv_of_isOpen ho (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).comp
    contDiffOn_fst (fun _ hz => hz.1)).clm_apply contDiffOn_snd

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Rate.substitute (hu : Rate hT P U V) (ho : IsOpen D) (hf : ContDiffOn ℝ ∞ f D)
    (h : ∀ p ∈ P, ∀ t, U p t ∈ D) :
    Rate hT P (fun p => lift f (U p))
      (fun p => lift (differential f) (join (U p) (V p))) := by
  intro p hp t
  have hh : ∀ r, join (U p) (V p) r ∈ D ×ˢ (univ : Set F) :=
    fun r => ⟨h p hp r,mem_univ _⟩
  rw [lift_apply (smooth_differential ho hf).continuousOn hh]
  have hdf := (hf.contDiffAt (ho.mem_nhds (h p hp t))).differentiableAt
    (by simp) |>.hasFDerivAt
  have he : extend hT.le (lift f (U p)) = f ∘ extend hT.le (U p) :=
    funext fun _ => lift_apply hf.continuousOn (h p hp) _
  rw [he]
  exact hdf.comp_hasDerivWithinAt_of_eq _ (hu p hp t)
    (CurveIntegral.extend_coe hT.le (U p) t).symm

theorem Steps.substitute (hu : Steps hT P n U) (ho : IsOpen D) (hf : ContDiffOn ℝ ∞ f D)
    (h : ∀ p ∈ P, ∀ t, U p t ∈ D) :
    Steps hT P n (fun p => lift f (U p)) := by
  induction n generalizing F with
  | zero => exact smooth_lift hu.smooth ho hf h
  | succ n ih =>
    rw [Steps]
    obtain ⟨hv,hw⟩ := hu.next
    exact ⟨smooth_lift hu.smooth ho hf h,_,hv.substitute ho hf h,
      ih (hu.lower.join hw) (ho.prod isOpen_univ) (smooth_differential ho hf)
        (fun p hp t => ⟨h p hp t,mem_univ _⟩)⟩

end Curvature.Parabolic.SmoothGraph
