import Curvature.Initial.Cap.Outer.Geometry
import Curvature.Parabolic.Interior.Mixed.Array

/-!
# Comparing the actual and constant coefficient states

For `st:fd096-3:outer-integrals` project the mixed derivatives
back to the individual arrays. The phase contributions use at
most four spatial and two angular slots. In the far region every
one of them vanishes identically.
-/

open Filter MeasureTheory Set
open scoped Matrix.Norms.Frobenius ContDiff Topology Real
noncomputable section

namespace Curvature.Initial.Cap.Outer
open Parabolic.Graph (Field)
open Sobolev (directional axis)
open Angular (Sphere)
open RicciCoordinates (Mat grad)
open CapArea (Frame)
open Inversion (Seed)

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Sphere}
    {x : X} {r : ℝ} {b : Frame w} {l : List Dir}

theorem test_prod {f : Pair → E × F} (hf : ContDiffOn ℝ ∞ f Ω)
    (h₁ : ‖test b l (fun z => (f z).1) (x,w.val)‖ ≤ r)
    (h₂ : ‖test b l (fun z => (f z).2) (x,w.val)‖ ≤ r) :
    ‖test b l f (x,w.val)‖ ≤ r := by
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · exact (congrArg norm (post (ContinuousLinearMap.fst ℝ E F) hf _ (mem x w)).symm).trans_le h₁
  · exact (congrArg norm (post (ContinuousLinearMap.snd ℝ E F) hf _ (mem x w)).symm).trans_le h₂

theorem test_pi {ι : Type} [Fintype ι] {f : Pair → ι → E} (hf : ContDiffOn ℝ ∞ f Ω)
    (hr : 0 ≤ r) (h : ∀ i, ‖test b l (fun z => f z i) (x,w.val)‖ ≤ r) :
    ‖test b l f (x,w.val)‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg hr).mpr fun i => ?_
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => E) i
  exact (congrArg norm (post L hf (l.map (direction b)) (mem x w)).symm).trans_le (h i)

theorem test_three {f : Pair → X} (hf : ContDiffOn ℝ ∞ f Ω)
    (h : ∀ i : I, |test b l (fun z => f z i) (x,w.val)| ≤ r) :
    ‖test b l f (x,w.val)‖ ≤ 3*r := by
  have he (i : I) : ‖test b l f (x,w.val) i‖ ≤ r := by
    let L := EuclideanSpace.proj (𝕜 := ℝ) i
    exact (congrArg norm (post L hf (l.map (direction b)) (mem x w)).symm).trans_le (h i)
  simpa only [I,Fintype.card_fin,Nat.cast_ofNat] using Parabolic.Interior.Mixed.norm_le _ he

theorem test_space {f : X → E} (hf : ContDiff ℝ ∞ f) (hr : 0 ≤ r)
    (hb : ∀ a : List I, a.length ≤ 2 → ‖directional (a.map axis) f x‖ ≤ r)
    (b : Frame w) (hl : l.length ≤ 2) :
    ‖test b l (fun z => f z.1) (x,w.val)‖ ≤ r := by
  have hc : ContDiffOn ℝ ∞ (fun z : Pair => f z.1) Ω := (hf.comp contDiff_fst).contDiffOn
  obtain ⟨s,t,he,ht⟩ := separate l
  rw [test_perm hc b he x,spatial_test hc]
  simp_rw [angle_test hc]
  by_cases hn : t = []
  · subst t
    exact hb s (by omega)
  simp_rw [show ∀ y, directional (t.map (angleSlot b)) (fun _ : X => f y) w.val = 0 from
    fun y => directional_zero _ (f y) _ (by simp [hn])]
  cases s with
  | nil => simpa [directional]
  | cons i s => rw [directional_zero _ _ _ (by simp),norm_zero]; exact hr

theorem Phase.error_bound {u : Seed} {D η : ℝ} (h : Phase D η u) (hx : x ∈ region)
    (hr : 0 ≤ r) (hb : x ∈ band → D*η ≤ r) (b : Frame w) (hl : l.length ≤ 2)
    (s : List I) (hs : s.length ∈ Icc 1 2) :
    |test b l (directional (s.map horizontal) (error u)) (x,w.val)| ≤ r := by
  rcases le_or_gt ‖x‖ (3/2) with hn|hn
  · exact (h.mixed ⟨hx,hn⟩ b l hl s hs).trans (hb ⟨hx,hn⟩)
  rw [test,← append,h.outside hn,abs_zero]
  exact hr

variable {u : Seed} {D η : ℝ} {G k : Field} {M : Mat 3}

theorem state_close (hu : Phase D η u) (hg : ContDiff ℝ ∞ G) (hk : ContDiff ℝ ∞ k)
    (hx : x ∈ region) (hr : 0 ≤ r) (h : JetBound G k M x r)
    (hb : x ∈ band → D*η ≤ r) (b : Frame w) (l : List Dir) (hl : l.length ≤ 2) :
    ‖test b l (state G k u) (x,w.val) - test b l (model M) (x,w.val)‖ ≤ 3*r := by
  have hs := state_smooth hu hg hk
  have hm := model_smooth M
  have he : ContDiffOn ℝ ∞ (change G k u M) Ω := by
    rw [← state_change]
    exact hs.sub hm
  have hr' : r ≤ 3*r := by linarith
  have hh := hu.error_bound hx hr hb b hl
  have he' : test b l (change G k u M) (x,w.val) =
      test b l (state G k u) (x,w.val) - test b l (model M) (x,w.val) := by
    rw [← state_change]
    exact sub hs hm _ (mem x w)
  rw [← he']
  refine test_prod he (test_prod he.fst ?_ ?_) (test_prod he.snd ?_ (test_prod he.snd.snd ?_ ?_))
  · exact (test_space (hg.sub contDiff_const) hr h.dev b hl).trans hr'
  · exact test_three he.fst.snd (fun i => hh [i] (by simp))
  · refine (test_pi he.snd.fst hr ?_).trans hr'
    intro i
    exact test_space ((contDiff_pi.mp (grad_smooth hg)) i) hr (h.grad i) b hl
  · refine (test_pi he.snd.snd.fst hr ?_).trans hr'
    intro i
    exact test_pi ((contDiffOn_pi.mp he.snd.snd.fst) i) hr
      (fun j => hh [i,j] (by norm_num))
  · exact (test_space hk hr h.2.2 b hl).trans hr'

end Curvature.Initial.Cap.Outer
