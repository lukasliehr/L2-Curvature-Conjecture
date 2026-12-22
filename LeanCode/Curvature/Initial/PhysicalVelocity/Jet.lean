import Curvature.Initial.Coercivity.Setting

/-!
# Uniform composition on the chordal disk

For `st:physical-metric:word-transfer:estimate`, the four rectangular
slots of a smooth coefficient are bounded on a compact set of
arguments. Only the two coordinate directions and their ordered
mixed derivative are needed. The compact set need not be convex.
-/

open Filter MeasureTheory Set Metric
open scoped Real ContDiff Topology
noncomputable section

namespace Curvature.Initial.PhysicalVelocity
open Angular (Sphere Space)
open CapArea (Plane disk)
open Coercivity (velocity smallDisk disk_subset)
open Sobolev (axis)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def slot (i : Fin 2) (f : Plane → E) := velocity f (axis i)

structure Jet (B : ℝ) (f : Plane → E) : Prop where
  smooth : ContDiffOn ℝ ∞ f disk
  value : ∀ y ∈ smallDisk, ‖f y‖ ≤ B
  first : ∀ i, ∀ y ∈ smallDisk, ‖slot i f y‖ ≤ B
  second : ∀ i j, ∀ y ∈ smallDisk, ‖slot i (slot j f) y‖ ≤ B

variable {B C : ℝ} {f : Plane → E} {g : Plane → F}

theorem slot_smooth (h : ContDiffOn ℝ ∞ f disk) (i : Fin 2) :
    ContDiffOn ℝ ∞ (slot i f) disk :=
  (h.fderiv_of_isOpen isOpen_ball (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffOn_const

theorem smooth_diff (h : ContDiffOn ℝ ∞ f disk) {y : Plane} (hy : y ∈ disk) :
    DifferentiableAt ℝ f y :=
  (h.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)

theorem Jet.mono (h : Jet B f) (hle : B ≤ C) : Jet C f :=
  ⟨h.smooth,fun y hy => (h.value y hy).trans hle,fun i y hy => (h.first i y hy).trans hle,
    fun i j y hy => (h.second i j y hy).trans hle⟩

theorem jet_const {v : E} (hv : ‖v‖ ≤ B) : Jet B (fun _ => v) := by
  have hp := (norm_nonneg v).trans hv
  have he (i : Fin 2) : slot i (fun _ => v) = fun _ => 0 := by funext y; simp [slot,velocity]
  refine ⟨contDiffOn_const,fun _ _ => hv,fun i y _ => by simp [he,hp],?_⟩
  intro i j y _
  rw [he]
  simp [slot,velocity,hp]

theorem slot_prod (hf : ContDiffOn ℝ ∞ f disk) (hg : ContDiffOn ℝ ∞ g disk) (i : Fin 2) :
    EqOn (slot i (fun y => (f y,g y))) (fun y => (slot i f y,slot i g y)) disk := by
  intro y hy
  exact DFunLike.congr_fun
    ((smooth_diff hf hy).hasFDerivAt.prodMk (smooth_diff hg hy).hasFDerivAt).fderiv (axis i)

theorem Jet.prod (hf : Jet B f) (hg : Jet B g) : Jet B (fun y => (f y,g y)) := by
  refine ⟨hf.smooth.prodMk hg.smooth,fun y hy => max_le (hf.value y hy) (hg.value y hy),?_,?_⟩
  · intro i y hy
    rw [slot_prod hf.smooth hg.smooth i (disk_subset hy)]
    exact max_le (hf.first i y hy) (hg.first i y hy)
  intro i j y hy
  have hd := disk_subset hy
  have eq := (slot_prod hf.smooth hg.smooth j).eventuallyEq_of_mem (isOpen_ball.mem_nhds hd)
  have he := (slot_prod (slot_smooth hf.smooth j) (slot_smooth hg.smooth j) i hd)
  refine (congrArg norm ((DFunLike.congr_fun (eq.fderiv_eq (𝕜 := ℝ)) (axis i)).trans he)).trans_le ?_
  exact max_le (hf.second i j y hy) (hg.second i j y hy)

theorem slot_scale (c : ℝ) (hf : ContDiffOn ℝ ∞ f disk) (i : Fin 2) :
    EqOn (slot i (fun y => c • f y)) (fun y => c • slot i f y) disk := by
  intro y hy
  exact DFunLike.congr_fun ((smooth_diff hf hy).hasFDerivAt.const_smul c).fderiv (axis i)

theorem Jet.scale (h : Jet B f) (c : ℝ) : Jet (‖c‖*B) (fun y => c • f y) := by
  refine ⟨contDiffOn_const.smul h.smooth,?_,?_,?_⟩
  · intro y hy
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (h.value y hy) (norm_nonneg _)
  · intro i y hy
    rw [slot_scale c h.smooth i (disk_subset hy),norm_smul]
    exact mul_le_mul_of_nonneg_left (h.first i y hy) (norm_nonneg _)
  intro i j y hy
  have hd := disk_subset hy
  have eq := (slot_scale c h.smooth j).eventuallyEq_of_mem (isOpen_ball.mem_nhds hd)
  have he := slot_scale c (slot_smooth h.smooth j) i hd
  refine (congrArg norm ((DFunLike.congr_fun (eq.fderiv_eq (𝕜 := ℝ)) (axis i)).trans he)).trans_le ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (h.second i j y hy) (norm_nonneg _)

theorem slot_comp {Φ : E → F} (hf : ContDiffOn ℝ ∞ f disk)
    (hΦ : ∀ y ∈ disk, ContDiffAt ℝ ∞ Φ (f y)) (i : Fin 2) :
    EqOn (slot i (Φ ∘ f)) (fun y => fderiv ℝ Φ (f y) (slot i f y)) disk := by
  intro y hy
  exact DFunLike.congr_fun (fderiv_comp y
    ((hΦ y hy).differentiableAt (by simp)) (smooth_diff hf hy)) (axis i)

theorem slot_comp₂ {Φ : E → F} (hf : ContDiffOn ℝ ∞ f disk)
    (hΦ : ∀ y ∈ disk, ContDiffAt ℝ ∞ Φ (f y)) (i j : Fin 2) {y : Plane} (hy : y ∈ disk) :
    slot i (slot j (Φ ∘ f)) y =
      fderiv ℝ Φ (f y) (slot i (slot j f) y) +
      fderiv ℝ (fderiv ℝ Φ) (f y) (slot i f y) (slot j f y) := by
  have he := (slot_comp hf hΦ j).eventuallyEq_of_mem (isOpen_ball.mem_nhds hy)
  have h₁ := ((hΦ y hy).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h₂ := (h₁.hasFDerivAt.comp y (smooth_diff hf hy).hasFDerivAt).clm_apply
    (smooth_diff (slot_smooth hf j) hy).hasFDerivAt
  exact DFunLike.congr_fun ((he.fderiv_eq (𝕜 := ℝ)).trans h₂.fderiv) (axis i)

theorem uniform_comp {K : Set E} (hk : IsCompact K) {Φ : E → F}
    (hs : ∀ x ∈ K, ContDiffAt ℝ ∞ Φ x) (hb : 0 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ f : Plane → E, Jet B f → MapsTo f smallDisk K →
      (∀ y ∈ disk, ContDiffAt ℝ ∞ Φ (f y)) → Jet C (Φ ∘ f) := by
  have hd (x) (hx : x ∈ K) := (hs x hx).fderiv_right (m := ∞) (by simp)
  have he (x) (hx : x ∈ K) := (hd x hx).fderiv_right (m := ∞) (by simp)
  obtain ⟨L,hl⟩ := hk.exists_bound_of_continuousOn
    (show ContinuousOn Φ K from fun x hx => (hs x hx).continuousAt.continuousWithinAt)
  obtain ⟨M,hm⟩ := hk.exists_bound_of_continuousOn
    (show ContinuousOn (fderiv ℝ Φ) K from fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  obtain ⟨N,hn⟩ := hk.exists_bound_of_continuousOn
    (f := fderiv ℝ (fderiv ℝ Φ))
    (show ContinuousOn (fderiv ℝ (fderiv ℝ Φ)) K from
      fun x hx => (he x hx).continuousAt.continuousWithinAt)
  let C := max 1 (max L (M*B + |N| * B*B))
  refine ⟨C,le_max_left ..,fun f hf hK hΦ => ?_⟩
  have h₁ (y : Plane) (hy : y ∈ smallDisk) (v : E) (hv : ‖v‖ ≤ B) :
      ‖fderiv ℝ Φ (f y) v‖ ≤ M*B :=
    ((fderiv ℝ Φ (f y)).le_opNorm v).trans
      (mul_le_mul (hm _ (hK hy)) hv (norm_nonneg _) ((norm_nonneg _).trans (hm _ (hK hy))))
  have h₂ : M*B + |N| * B*B ≤ C := le_max_of_le_right (le_max_right ..)
  refine ⟨fun y hy => ((hΦ y hy).comp y (hf.smooth.contDiffAt
    (isOpen_ball.mem_nhds hy))).contDiffWithinAt,
    fun _ hy => le_max_of_le_right (le_max_of_le_left (hl _ (hK hy))),?_,?_⟩
  · intro i y hy
    rw [slot_comp hf.smooth hΦ i (disk_subset hy)]
    exact (h₁ _ hy _ (hf.first i _ hy)).trans ((le_add_of_nonneg_right (by positivity)).trans h₂)
  intro i j y hy
  rw [slot_comp₂ hf.smooth hΦ i j (disk_subset hy)]
  refine (norm_add_le ..).trans ((add_le_add (h₁ _ hy _ (hf.second i j _ hy)) ?_).trans h₂)
  let A := fderiv ℝ (fderiv ℝ Φ) (f y)
  have hn' : ‖A‖ ≤ |N| := (hn _ (hK hy)).trans (le_abs_self _)
  exact ((A (slot i f y)).le_opNorm _).trans (mul_le_mul
    ((A.le_opNorm _).trans (mul_le_mul hn' (hf.first i _ hy) (norm_nonneg _) (abs_nonneg _)))
    (hf.first j _ hy) (norm_nonneg _) (by positivity))

end Curvature.Initial.PhysicalVelocity
