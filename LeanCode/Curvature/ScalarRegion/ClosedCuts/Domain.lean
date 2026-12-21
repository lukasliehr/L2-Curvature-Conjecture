import Curvature.ScalarRegion.CutData
import Curvature.Bel.Phase.Densities
import Curvature.Bel.Restrictions
import Curvature.Bel.Cuts.Data

/-!
# An optional optical inequality on a closed prefix

Lemma 124.6 (`st:fm187-1:closed-scalar-cuts`). The smooth phase is
needed near the prefix alone. Its level is normalized on the given
side. The auxiliary extension is used only to define regular levels
and the open realization of the cut.
-/

open Filter MeasureTheory Module Set Metric
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion
open Bel

structure Optical (R : CutData) (b : ℝ) where
  W : Set ChartPoint
  openW : IsOpen W
  sub : W ⊆ R.tube
  contains : R.untilTime b ⊆ W
  phase : Phase (R.optics W openW sub)
  v : ℝ

namespace Optical

variable {R : CutData} {b : ℝ} (o : Optical R b) {p : ChartPoint}

theorem mem (hp : p ∈ R.untilTime b) : p ∈ (R.optics o.W o.openW o.sub).O :=
  ⟨o.contains hp,hp.1.1.2⟩

abbrev level := o.phase.level o.v
abbrev measure := o.phase.measure o.v
abbrev area (s : ℝ) := o.phase.area s o.v

theorem measure_formula {f : ChartPoint → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂o.measure) =
      ∫⁻ s, ∫⁻ p, f p * ENNReal.ofReal (R.n p) ∂o.area s :=
  (o.phase.disintegrate o.v hf).2

end Optical

structure Cut (R : CutData) where
  b : ℝ
  mem : b ∈ R.J
  opt : Option (Optical R b)

namespace Cut

variable {R : CutData} (c : Cut R) {p : ChartPoint}

abbrev Opt := Restrictions.Given c.opt
abbrev Index := Fin 3 ⊕ c.Opt

def graph : c.Index := Sum.inl 0
def top : c.Index := Sum.inl 1
def side : c.Index := Sum.inl 2
def light (o : c.Opt) : c.Index := Sum.inr o

def selected : Set c.Index := {i | i = c.top ∨ ∃ o, i = c.light o}

def D : Set ChartPoint := {p ∈ R.untilTime c.b | ∀ o : c.Opt, o.val.v ≤ o.val.phase.u p}

theorem subset : c.D ⊆ R.Ω := fun _ h => h.1.1
theorem subset_O : c.D ⊆ R.O := fun _ h => h.1.1.1

theorem cases {P : c.Index → Prop} (hg : P c.graph) (ht : P c.top) (hs : P c.side)
    (ho : ∀ o, P (c.light o)) (i : c.Index) : P i := by
  rcases i with i|o
  · fin_cases i
    · exact hg
    · exact ht
    · exact hs
  · exact ho o

theorem compact : IsCompact c.D := by
  by_cases hn : Nonempty c.Opt
  · obtain ⟨o⟩ := hn
    have he : c.D = {p ∈ R.untilTime c.b | o.val.v ≤ o.val.phase.u p} := by
      ext p
      exact ⟨fun h => ⟨h.1,h.2 o⟩,
        fun h => ⟨h.1,fun v => by rw [Subsingleton.elim v o]; exact h.2⟩⟩
    rw [he]
    have hk := R.compact_prefix c.b
    exact hk.of_isClosed_subset (hk.isClosed.isClosed_le continuousOn_const
      (o.val.phase.smoothu.smoothOn.continuousOn.mono (fun _ hp => o.val.mem hp)))
      (fun _ h => h.1)
  · have he : c.D = R.untilTime c.b := by
      ext p
      exact ⟨fun h => h.1,fun h => ⟨h,fun o => (hn ⟨o⟩).elim⟩⟩
    rw [he]
    exact R.compact_prefix c.b

def U : Set ChartPoint :=
  R.tube ∩ {p | 0 < R.r p.1} ∩ ⋂ o : c.Opt, o.val.phase.domain

theorem openU : IsOpen c.U :=
  (R.open_tube.inter (isOpen_lt continuous_const (by unfold Cylinder.r; fun_prop))).inter
    (isOpen_iInter_of_finite fun o => o.val.phase.domain_open)

theorem contains : R.untilTime c.b ⊆ c.U :=
  fun p hp => ⟨⟨hp.1.1.1,R.remains p.1 hp.1.1.2⟩,
    mem_iInter.mpr fun o => o.val.phase.subset (o.val.mem hp)⟩

/-- Squaring the radius and spatial norm avoids a singularity at the
origin. The open domain keeps the radius strictly positive. -/
def f : c.Index → ChartPoint → ℝ
  | .inl i => ![fun p => p.1 - R.h p.2, fun p => c.b - p.1,
      fun p => (R.r p.1)^2 - ‖p.2‖^2] i
  | .inr o => o.val.phase.defining o.val.v

theorem smooth (i : c.Index) : ContDiffOn ℝ ∞ (c.f i) c.U := by
  refine c.cases (P := fun i => ContDiffOn ℝ ∞ (c.f i) c.U) ?_ ?_ ?_ (fun o => ?_) i
  · exact contDiffOn_fst.sub (R.smoothh.comp contDiffOn_snd fun _ h => h.1.1)
  · exact contDiffOn_const.sub contDiffOn_fst
  · change ContDiffOn ℝ ∞ (fun p : ChartPoint => (R.r p.1)^2 - ‖p.2‖^2) c.U
    exact ((show ContDiff ℝ ∞ (fun p : ChartPoint => (R.r p.1)^2) by
      unfold Cylinder.r; fun_prop).contDiffOn).sub (contDiffOn_snd.norm_sq ℝ)
  · exact (o.val.phase.defining_smooth _).mono fun _ h => mem_iInter.mp h.2 o

theorem side_zero (hp : p ∈ c.U) (h : c.f c.side p = 0) : ‖p.2‖ = R.r p.1 := by
  have he : (R.r p.1)^2 = ‖p.2‖^2 := sub_eq_zero.mp h
  have hr : 0 < R.r p.1 := hp.1.2
  exact le_antisymm (le_of_sq_le_sq he.ge hr.le) (le_of_sq_le_sq he.le (norm_nonneg _))

theorem cut_eq : {p ∈ c.U | ∀ i, 0 ≤ c.f i p} = c.D := by
  ext p
  constructor
  · rintro ⟨hp,hf⟩
    have hl : R.h p.2 ≤ p.1 := sub_nonneg.mp (hf c.graph)
    have hu : p.1 ≤ c.b := sub_nonneg.mp (hf c.top)
    have hr : ‖p.2‖^2 ≤ (R.r p.1)^2 := sub_nonneg.mp (hf c.side)
    have hO : p ∈ R.O := ⟨hp.1.1,(R.rangeh hp.1.1).1.trans hl,hu.trans c.mem.2⟩
    have hd : p ∈ R.untilTime c.b :=
      ⟨⟨hO,hl,le_of_sq_le_sq hr (R.remains _ hO.2).le⟩,hu⟩
    exact ⟨hd,fun o => (sub_nonneg.mp (hf (c.light o))).trans_eq
      (o.val.phase.extension_eq (o.val.mem hd))⟩
  · intro hp
    refine ⟨c.contains hp.1,c.cases (P := fun i => 0 ≤ c.f i p)
      (sub_nonneg.mpr hp.1.1.2.1) (sub_nonneg.mpr hp.1.2)
      (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg p.2) hp.1.1.2.2 2)) ?_⟩
    exact fun o => sub_nonneg.mpr ((hp.2 o).trans_eq
      (o.val.phase.extension_eq (o.val.mem hp.1)).symm)

end Cut
end Curvature.ScalarRegion
