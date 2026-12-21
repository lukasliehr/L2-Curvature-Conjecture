import Curvature.Parabolic.Graph.Identities.Basic

/-!
# Smooth graph prefixes with a supplied time interval

Definition 45.1(A3), `st:initial-cont:setting`. The time interval
supporting the jets has positive length even for a single leaf.
Only the prefix itself needs a strictly positive speed.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.Continuity
open Parabolic.Graph
open Sobolev (axis)

abbrev times (b : ℝ) := Icc (-2:ℝ) b
abbrev box (b : ℝ) := strip (times b)

structure Prefix (b : ℝ) (f dt : Label → ℝ) : Prop where
  lower : -2 ≤ b
  upper : b ≤ 2
  start : ∀ y, f (-2,y) = -2
  positive : ∀ w ∈ box b, 0 < dt w
  parent : ∃ c : ℝ, -2 < c ∧ b ≤ c ∧ ContDiffOn ℝ ∞ f (box c) ∧
    ∀ t ∈ times c, ∀ y, HasDerivWithinAt (fun s => f (s,y)) (dt (t,y)) (times c) t

variable {b c : ℝ} {f dt : Label → ℝ}

theorem box_mono (h : b ≤ c) : box b ⊆ box c :=
  prod_mono (Icc_subset_Icc_right h) Subset.rfl

theorem box_unique (hc : -2 < c) : UniqueDiffOn ℝ (box c) :=
  (uniqueDiffOn_Icc hc).prod uniqueDiffOn_univ

theorem smooth_spatial (hc : -2 < c) (hf : ContDiffOn ℝ ∞ f (box c)) (i : Fin 2) :
    ContDiffOn ℝ ∞ (spatial i f) (box c) ∧
    ∀ w ∈ box c, HasLineDerivAt ℝ (fun y => f (w.1,y)) (spatial i f w) w.2 (axis i) := by
  have hd (w : Label) (hw : w ∈ box c) :
      HasLineDerivAt ℝ (fun y => f (w.1,y)) (fderivWithin ℝ f (box c) w (0,axis i)) w.2
        (axis i) := by
    have hh := (hf.differentiableOn (by simp) w hw).hasFDerivWithinAt
    have hm : MapsTo (fun y => (w.1,y)) univ (box c) := fun _ hy => ⟨hw.1,hy⟩
    have he := hh.comp w.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) w.1 w.2).hasFDerivWithinAt hm
    exact (he.hasFDerivAt univ_mem).hasLineDerivAt (axis i)
  have he (w : Label) (hw : w ∈ box c) : spatial i f w = fderivWithin ℝ f (box c) w (0,axis i) :=
    (hd w hw).lineDeriv
  refine ⟨((hf.fderivWithin (box_unique hc) (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply
    (contDiffOn_const (c := ((0:ℝ),axis i)))).congr (fun w hw => he w hw),?_⟩
  intro w hw
  rw [he w hw]
  exact hd w hw

namespace Prefix
variable (h : Prefix b f dt)

def cap := h.parent.choose

theorem cap_pos : -2 < h.cap := h.parent.choose_spec.1
theorem le_cap : b ≤ h.cap := h.parent.choose_spec.2.1
theorem smooth : ContDiffOn ℝ ∞ f (box h.cap) := h.parent.choose_spec.2.2.1
theorem deriv (t : ℝ) (ht : t ∈ times h.cap) (y : Plane) :
    HasDerivWithinAt (fun s => f (s,y)) (dt (t,y)) (times h.cap) t :=
  h.parent.choose_spec.2.2.2 t ht y

theorem dt_eq {w : Label} (hw : w ∈ box h.cap) :
    dt w = fderivWithin ℝ f (box h.cap) w (1,0) := by
  have ht := ((hasDerivAt_id' w.1).prodMk (hasDerivAt_const w.1 w.2)).hasDerivWithinAt
    (s := times h.cap)
  have hm : MapsTo (fun s => (s,w.2)) (times h.cap) (box h.cap) := fun _ hs => ⟨hs,trivial⟩
  have hd := (h.smooth.differentiableOn (by simp) w hw).hasFDerivWithinAt
  have hu := uniqueDiffOn_Icc h.cap_pos _ hw.1
  exact ((h.deriv w.1 hw.1 w.2).derivWithin hu).symm.trans
    ((hd.comp_hasDerivWithinAt w.1 ht hm).derivWithin hu)

theorem smooth_dt : ContDiffOn ℝ ∞ dt (box h.cap) :=
  ((h.smooth.fderivWithin (box_unique h.cap_pos) (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply
    (contDiffOn_const (c := ((1:ℝ),(0:Plane))))).congr fun _ hw => h.dt_eq hw

include h

theorem time : TimeRegular (times b) f dt where
  interval := ordConnected_Icc
  continuous := h.smooth_dt.continuousOn.mono (box_mono h.le_cap)
  derivative t ht y := (h.deriv _ (Icc_subset_Icc_right h.le_cap ht) y).mono
    (Icc_subset_Icc_right h.le_cap)
  singleton s _ := by
    refine ⟨⟨univ,isOpen_univ,trivial,fun w => f (s,w.2) + (w.1-s)*dt (s,w.2),
      fun y => by simp,fun y => by dsimp; fun_prop,fun y => ?_⟩⟩
    simpa using (((hasDerivAt_id' s).sub_const s).mul_const (dt (s,y))).const_add (f (s,y))

theorem spatial_regular : SpatialRegular (times b) f := by
  have hi := box_mono h.le_cap
  have h₁ := smooth_spatial h.cap_pos h.smooth
  have h₂ (i j) := smooth_spatial h.cap_pos (h₁ j).1 i
  exact ⟨h.smooth.continuousOn.mono hi,fun i w hw => (h₁ i).2 w (hi hw),
    fun i => (h₁ i).1.continuousOn.mono hi,fun i j w hw => (h₂ i j).2 w (hi hw),
    fun i j => (h₂ i j).1.continuousOn.mono hi⟩

theorem rising : Rising (Ioo (-2) b) f where
  open_set := isOpen_Ioo
  interval := ordConnected_Ioo
  smooth := h.smooth.mono (prod_mono (Ioo_subset_Icc_self.trans
    (Icc_subset_Icc_right h.le_cap)) Subset.rfl)
  positive w hw := by
    have ht := Ioo_subset_Icc_self hw.1
    have he := ((h.time.derivative _ ht w.2).hasDerivAt (Icc_mem_nhds hw.1.1 hw.1.2)).deriv
    rw [speed,he]
    exact h.positive w ⟨ht,trivial⟩

theorem injective : InjOn (Φ f) (box b) := h.time.injective h.positive

theorem inverse {w : Label} (hw : w ∈ box b) : labels (times b) f (Φ f w) = w :=
  h.time.labels_left h.positive hw

theorem restrict {r : ℝ} (hr : r ∈ times b) : Prefix r f dt :=
  ⟨hr.1,hr.2.trans h.upper,h.start,fun _ hw => h.positive _ (box_mono hr.2 hw),
    h.cap,h.cap_pos,hr.2.trans h.le_cap,h.smooth,h.deriv⟩

end Prefix
end Curvature.Initial.Continuity
