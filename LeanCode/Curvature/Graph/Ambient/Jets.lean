import Curvature.Einstein.State.Wave.Coordinates
import Curvature.Sobolev.RealEmbedding
import Curvature.Sobolev.Interpolation
import Curvature.Weighted.Products.Rescale
import Curvature.Analysis.MixedProduct

/-!
# Ordered jets along paths in a closed strip

For `st:fd030-3:ambient` the real target is arbitrary. Keep the
complete Euclidean tuple of ordered words. A continuous path has
a continuous time maximum even when its spatial domain is empty.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap
noncomputable section

namespace Curvature.Graph.Ambient
open Weighted (X)
open Sobolev (Domain axis directional MultiIndex coordinateDirections Hs)
open Einstein (point spacetime)
open Einstein.Iteration (openSlab isOpen_openSlab point_mem_openSlab)
open Weighted (weight weight_pos weight_ge_one)

local notation "F" => Einstein.X

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Q : F → V} {Y : ℝ × X → X} {D : Set X} {a T β S : ℝ} {j n : ℕ} {N : ℕ → ℝ}

abbrev Word (j : ℕ) := Fin j → Fin 4

def jet (j : ℕ) (Q : F → V) (z : F) : PiLp 2 (fun _ : Word j => V) :=
  WithLp.toLp 2 fun w => directional ((List.ofFn w).map axis) Q z

theorem word_bound (Q : F → V) (w : List (Fin 4)) {i : ℕ} (hi : w.length = i) (z : F) :
    ‖directional (w.map axis) Q z‖ ≤ ‖jet i Q z‖ := by
  subst i
  simpa only [jet,PiLp.toLp_apply,List.ofFn_get] using PiLp.norm_apply_le (jet w.length Q z) w.get

theorem append (u v : List F) (Q : F → V) :
    directional (u ++ v) Q = directional u (directional v Q) := by
  induction u with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append,directional,ih]

theorem word_smooth (hQ : ContDiffOn ℝ ∞ Q (openSlab a)) (w : List F) :
    ContDiffOn ℝ ∞ (directional w Q) (openSlab a) := by
  induction w with
  | nil => exact hQ
  | cons i l ih =>
    rw [directional]
    exact (ih.fderiv_of_isOpen (isOpen_openSlab _) (by simp)).clm_apply contDiffOn_const

theorem jet_continuous (hQ : ContDiffOn ℝ ∞ Q (openSlab a)) (i : ℕ) :
    ContinuousOn (jet i Q) (openSlab a) :=
  (PiLp.continuous_toLp 2 _).comp_continuousOn
    (continuousOn_pi.mpr fun _ => (word_smooth hQ _).continuousOn)

def maximum (j : ℕ) (Q : F → V) (Y : ℝ × X → X) (T : ℝ) (x : X) :=
  sSup ((fun t => ‖jet j Q (point t (Y (t,x)))‖) '' Icc (-T) T)

theorem path_continuous (j : ℕ) (hQ : ContDiffOn ℝ ∞ Q (openSlab a))
    (hT : T ∈ Ioc 0 (a/4)) (hY : ContinuousOn Y (Icc (-T) T ×ˢ D)) :
    ContinuousOn (fun z : ℝ × X => ‖jet j Q (point z.1 (Y z))‖) (Icc (-T) T ×ˢ D) :=
  ((jet_continuous hQ j).comp
    (spacetime.continuous.comp_continuousOn (continuousOn_fst.prodMk hY))
    (fun z hz => point_mem_openSlab (by
      constructor <;> linarith [hz.1.1,hz.1.2,hT.1,hT.2]) _)).norm

def timeMax (T : ℝ) (g : ℝ × X → ℝ) (x : X) :=
  sSup ((fun t => g (t,x)) '' Icc (-T) T)

theorem time_attained {g : ℝ × X → ℝ} (hT : 0 < T)
    (hg : ContinuousOn g (Icc (-T) T ×ˢ D)) {x : X} (hx : x ∈ D) :
    ∃ t ∈ Icc (-T) T, timeMax T g x = g (t,x) ∧ ∀ s ∈ Icc (-T) T, g (s,x) ≤ g (t,x) :=
  isCompact_Icc.exists_sSup_image_eq_and_ge ⟨0,neg_nonpos.mpr hT.le,hT.le⟩
    (hg.comp (continuous_id.prodMk (continuous_const (y := x))).continuousOn
      (fun _ ht => ⟨ht,hx⟩))

theorem time_max_continuous {g : ℝ × X → ℝ}
    (hg : ContinuousOn g (Icc (-T) T ×ˢ D)) : ContinuousOn (timeMax T g) D := by
  let f (x : D) (t : Icc (-T) T) := g (t.val,x.val)
  letI : CompactSpace (Icc (-T) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hh : Continuous (fun p : D × Icc (-T) T => (p.2.val,p.1.val)) :=
    (continuous_subtype_val.comp continuous_snd).prodMk (continuous_subtype_val.comp continuous_fst)
  have hc : Continuous (Function.uncurry f) :=
    hg.comp_continuous hh (fun p => ⟨p.2.property,p.1.property⟩)
  rw [continuousOn_iff_continuous_restrict]
  convert isCompact_univ.continuous_sSup (f := f) hc using 1
  funext x
  refine congrArg sSup ?_
  ext y
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨⟨t,ht⟩,mem_univ _,rfl⟩
  · rintro ⟨t,_,rfl⟩
    exact ⟨t.val,t.property,rfl⟩

theorem attained (j : ℕ) (hQ : ContDiffOn ℝ ∞ Q (openSlab a))
    (hT : T ∈ Ioc 0 (a/4)) (hY : ContinuousOn Y (Icc (-T) T ×ˢ D))
    {x : X} (hx : x ∈ D) :
    ∃ t ∈ Icc (-T) T, maximum j Q Y T x = ‖jet j Q (point t (Y (t,x)))‖ ∧
      ∀ s ∈ Icc (-T) T, ‖jet j Q (point s (Y (s,x)))‖ ≤ ‖jet j Q (point t (Y (t,x)))‖ :=
  time_attained hT.1 (path_continuous j hQ hT hY) hx

theorem maximum_continuous (j : ℕ) (hQ : ContDiffOn ℝ ∞ Q (openSlab a))
    (hT : T ∈ Ioc 0 (a/4)) (hY : ContinuousOn Y (Icc (-T) T ×ˢ D)) :
    ContinuousOn (maximum j Q Y T) D :=
  time_max_continuous (path_continuous j hQ hT hY)

end Curvature.Graph.Ambient
