import Curvature.Wave.Background
import Curvature.Wave.System.Basic

/-!
# Partial derivatives within a closed time interval

For `st:fd160-1:normal-system`. On a relatively open part of `[a,b] × ℝᵈ` the time derivative
within `[a,b]` and the spatial partials are the values of the derivative within the part on the
coordinate directions. Hence they are smooth up to the caps, and mixed partials commute.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Wave.Normal

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}
  {f : Point d → E} {f' : Point d →L[ℝ] E} {W : Set (Point d)} {p : Point d}

/-- The time derivative within `[a,b]`. -/
def timeD (a b : ℝ) (f : Point d → E) (p : Point d) : E :=
  derivWithin (fun s => f (s,p.2)) (Icc a b) p.1

/-- On `[0,T]` this is the derivative used for symmetric systems. -/
theorem timeD_zero (T : ℝ) (f : Point d → E) : timeD 0 T f = dt T f := rfl

/-- A relatively open part of the slab `[a,b] × ℝᵈ`. -/
def part (a b : ℝ) (W : Set (Point d)) : Set (Point d) := Icc a b ×ˢ univ ∩ W

theorem part_unique (hab : a < b) (hW : IsOpen W) : UniqueDiffOn ℝ (part a b W) :=
  Mixed.slab_uniqueDiff hab isOpen_univ hW

theorem time_has (hW : IsOpen W) (hp : p ∈ part a b W) (h : HasFDerivWithinAt f f' (part a b W) p) :
    HasDerivWithinAt (fun s => f (s,p.2)) (f' (1,0)) (Icc a b) p.1 := by
  have hc : HasDerivWithinAt (fun s : ℝ => (s,p.2)) (1,0) (Icc a b) p.1 :=
    (hasDerivWithinAt_id p.1 _).prodMk (hasDerivWithinAt_const p.1 _ p.2)
  have hV : (fun s : ℝ => (s,p.2)) ⁻¹' W ∈ 𝓝 p.1 :=
    (hW.preimage (by fun_prop)).mem_nhds hp.2
  refine (hasDerivWithinAt_inter hV).mp ?_
  exact h.comp_hasDerivWithinAt_of_eq p.1 (hc.mono inter_subset_left)
    (fun s hs => ⟨⟨hs.1,mem_univ _⟩,hs.2⟩) rfl

theorem space_has (hW : IsOpen W) (hp : p ∈ part a b W) (h : HasFDerivWithinAt f f' (part a b W) p)
    (v : Eucl d) : HasDerivAt (fun s : ℝ => f (p.1,p.2 + s • v)) (f' (0,v)) 0 := by
  have hc : HasDerivAt (fun s : ℝ => (p.1,p.2 + s • v)) (0,v) 0 := by
    have h₁ : HasDerivAt (fun s : ℝ => p.2 + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p.2
    exact (hasDerivAt_const (0:ℝ) p.1).prodMk h₁
  have hV : (fun s : ℝ => (p.1,p.2 + s • v)) ⁻¹' W ∈ 𝓝 (0:ℝ) :=
    (hW.preimage (by fun_prop)).mem_nhds (by simpa using hp.2)
  refine HasDerivWithinAt.hasDerivAt ?_ hV
  exact h.comp_hasDerivWithinAt_of_eq 0 hc.hasDerivWithinAt
    (fun s hs => ⟨⟨hp.1.1,mem_univ _⟩,hs⟩) (by simp)

section Values

variable (hab : a < b) (hW : IsOpen W) (hf : DifferentiableOn ℝ f (part a b W))
  (hp : p ∈ part a b W)
include hW hf hp

theorem timeD_has : HasDerivWithinAt (fun s => f (s,p.2)) (timeD a b f p) (Icc a b) p.1 :=
  (time_has hW hp (hf p hp).hasFDerivWithinAt).differentiableWithinAt.hasDerivWithinAt

theorem dx_has (i : Fin d) :
    HasDerivAt (fun s : ℝ => f (p.1,p.2 + s • EuclideanSpace.single i 1)) (dx f i p) 0 :=
  (space_has hW hp (hf p hp).hasFDerivWithinAt _).differentiableAt.hasDerivAt

theorem dx_eq (i : Fin d) :
    dx f i p = fderivWithin ℝ f (part a b W) p (0,EuclideanSpace.single i 1) :=
  (space_has hW hp (hf p hp).hasFDerivWithinAt _).deriv

include hab

theorem timeD_eq : timeD a b f p = fderivWithin ℝ f (part a b W) p (1,0) :=
  (time_has hW hp (hf p hp).hasFDerivWithinAt).derivWithin (uniqueDiffOn_Icc hab _ hp.1.1)

end Values

section Smooth

variable (hab : a < b) (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f (part a b W))
include hab hW hf

theorem smooth_timeD : ContDiffOn ℝ ∞ (timeD a b f) (part a b W) :=
  ((hf.fderivWithin (part_unique hab hW) (by simp)).clm_apply contDiffOn_const).congr
    fun _ hp => timeD_eq hab hW (hf.differentiableOn (by simp)) hp

theorem smooth_dx (i : Fin d) : ContDiffOn ℝ ∞ (dx f i) (part a b W) :=
  ((hf.fderivWithin (part_unique hab hW) (by simp)).clm_apply contDiffOn_const).congr
    fun _ hp => dx_eq hW (hf.differentiableOn (by simp)) hp i

/-- Mixed time and space derivatives commute up to the caps. -/
theorem timeD_dx (hp : p ∈ part a b W) (i : Fin d) :
    timeD a b (dx f i) p = dx (timeD a b f) i p := by
  let D := part a b W
  let v : Point d := (1,0)
  let w : Point d := (0,EuclideanSpace.single i 1)
  have hd := hf.differentiableOn (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have h₂ := hf.fderivWithin (m := ∞) (part_unique hab hW) (by simp)
  have hs (x y : Point d) : ContinuousOn (mixedWithin D f x y) D :=
    (((h₂.clm_apply (contDiffOn_const (c := y))).fderivWithin (m := ∞) (part_unique hab hW)
      (by simp)).clm_apply contDiffOn_const).continuousOn
  have hm := mixed_commute_slab hab isOpen_univ hW v w
    ((hf.mono interior_subset).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
    (hs v w) (hs w v) hp
  have e₁ : timeD a b (dx f i) p = mixedWithin D f v w p := by
    rw [timeD_eq hab hW ((smooth_dx hab hW hf i).differentiableOn (by simp)) hp]
    exact congrArg (fun L : Point d →L[ℝ] E => L v)
      (fderivWithin_congr (fun q hq => dx_eq hW hd hq i) (dx_eq hW hd hp i))
  have e₂ : dx (timeD a b f) i p = mixedWithin D f w v p := by
    rw [dx_eq hW ((smooth_timeD hab hW hf).differentiableOn (by simp)) hp]
    exact congrArg (fun L : Point d →L[ℝ] E => L w)
      (fderivWithin_congr (fun q hq => timeD_eq hab hW hd hq) (timeD_eq hab hW hd hp))
  rw [e₁,e₂]
  exact hm

end Smooth
end Curvature.Wave.Normal
