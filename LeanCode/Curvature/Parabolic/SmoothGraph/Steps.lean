import Curvature.Parabolic.PathSubstitution
import Curvature.Parabolic.ContinuousPrimitive

/-!
# Time derivatives of parameterized continuous paths

For Theorem 20.14 retain smooth dependence in the full path
norm at every derivative. The derivative condition uses the
interval itself, including both endpoint values.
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

abbrev Curve (T : ℝ) (F : Type*) [TopologicalSpace F] := C(Icc (0:ℝ) T,F)

def Rate (hT : 0 < T) (P : Set E) (U V : E → Curve T F) :=
  ∀ p ∈ P, ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (extend hT.le (U p)) (V p t) (Icc 0 T) t

def Steps (hT : 0 < T) (P : Set E) : ℕ → (E → Curve T F) → Prop
  | 0, U => ContDiffOn ℝ ∞ U P
  | n+1, U => ContDiffOn ℝ ∞ U P ∧ ∃ V, Rate hT P U V ∧ Steps hT P n V

variable {U V : E → Curve T F}

theorem Steps.smooth (hu : Steps hT P n U) : ContDiffOn ℝ ∞ U P := by
  cases n with
  | zero => exact hu
  | succ n => rw [Steps] at hu; exact hu.1

theorem Steps.lower (hu : Steps hT P (n+1) U) : Steps hT P n U := by
  induction n generalizing U with
  | zero => exact hu.smooth
  | succ n ih =>
    rw [Steps] at hu ⊢
    obtain ⟨hh,W,hw,hv⟩ := hu
    exact ⟨hh,W,hw,ih hv⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Rate.unique (hu : Rate hT P U V) {W : E → Curve T F} (hw : Rate hT P U W) :
    EqOn V W P := by
  intro p hp
  exact ContinuousMap.ext fun t =>
    ((hu p hp t).derivWithin (uniqueDiffOn_Icc hT _ t.property)).symm.trans
      ((hw p hp t).derivWithin (uniqueDiffOn_Icc hT _ t.property))

theorem Steps.congr (hu : Steps hT P n U) (he : EqOn V U P) : Steps hT P n V := by
  cases n with
  | zero => exact hu.smooth.congr he
  | succ n =>
    rw [Steps] at hu ⊢
    obtain ⟨hh,W,hw,hv⟩ := hu
    exact ⟨hh.congr he,W,fun p hp => by rw [he hp]; exact hw p hp,hv⟩

def nextPath (hT : 0 < T) (U : E → Curve T F) (p : E) : Curve T F :=
  ContinuousMap.mkD (fun t => derivWithin (extend hT.le (U p)) (Icc 0 T) t.val) 0

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Rate.next_eq (hh : Rate hT P U V) : EqOn (nextPath hT U) V P := by
  intro p hp
  have he : (fun t : Icc (0:ℝ) T => derivWithin (extend hT.le (U p)) (Icc 0 T) t.val) =
      ⇑(V p) :=
    funext fun t => (hh p hp t).derivWithin (uniqueDiffOn_Icc hT _ t.property)
  rw [nextPath,he,ContinuousMap.mkD_of_continuous (V p).continuous]
  rfl

theorem Steps.next (hu : Steps hT P (n+1) U) :
    Rate hT P U (nextPath hT U) ∧ Steps hT P n (nextPath hT U) := by
  rw [Steps] at hu
  obtain ⟨_,V,hv,hh⟩ := hu
  exact ⟨fun p hp => by rw [hv.next_eq hp]; exact hv p hp,hh.congr hv.next_eq⟩

def join (u : Curve T F) (v : Curve T G) : Curve T (F × G) := u.prodMk v

def joinL : (Curve T F × Curve T G) →L[ℝ] Curve T (F × G) :=
  let f : (Curve T F × Curve T G) →ₗ[ℝ] Curve T (F × G) :=
    { toFun := fun p => join p.1 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  f.mkContinuous 1 fun p =>
    (ContinuousMap.norm_le _ (by positivity)).mpr fun t => by
      change ‖(p.1 t,p.2 t)‖ ≤ 1 * ‖p‖
      rw [one_mul,Prod.norm_def,Prod.norm_def]
      exact max_le_max (p.1.norm_coe_le_norm t) (p.2.norm_coe_le_norm t)

theorem Steps.join (hu : Steps hT P n U) {W : E → Curve T G} (hw : Steps hT P n W) :
    Steps hT P n (fun p => SmoothGraph.join (U p) (W p)) := by
  have hc : ContDiffOn ℝ ∞ (fun p => SmoothGraph.join (U p) (W p)) P :=
    (joinL (F := F) (G := G) (T := T)).contDiff.comp_contDiffOn (hu.smooth.prodMk hw.smooth)
  induction n generalizing U W with
  | zero => exact hc
  | succ n ih =>
    rw [Steps] at hu hw ⊢
    obtain ⟨_,V,hv,hv'⟩ := hu
    obtain ⟨_,A,ha,ha'⟩ := hw
    refine ⟨hc,fun p => SmoothGraph.join (V p) (A p),?_,?_⟩
    · exact fun p hp t => (hv p hp t).prodMk (ha p hp t)
    · exact ih hv' ha' ((joinL (F := F) (G := G) (T := T)).contDiff.comp_contDiffOn (hv'.smooth.prodMk ha'.smooth))

theorem Steps.stationary {f : E → F} (hf : ContDiffOn ℝ ∞ f P) :
    Steps hT P n (fun p => ContinuousMap.const (Icc 0 T) (f p)) := by
  have hc : ContDiffOn ℝ ∞ (fun p => ContinuousMap.const (Icc 0 T) (f p)) P :=
    (ContinuousLinearMap.const ℝ (Icc 0 T) : F →L[ℝ] Curve T F).contDiff.comp_contDiffOn hf
  induction n generalizing f with
  | zero => exact hc
  | succ n ih =>
    rw [Steps]
    exact ⟨hc,fun _ => ContinuousMap.const _ 0,
      fun p _ t => hasDerivWithinAt_const _ _ (f p),ih contDiffOn_const contDiffOn_const⟩

end Curvature.Parabolic.SmoothGraph
