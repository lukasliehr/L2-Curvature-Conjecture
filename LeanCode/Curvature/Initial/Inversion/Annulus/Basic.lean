import Curvature.Angular.Sphere
import Curvature.FIO.Coupled.Fourier
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Annular frequency classes

In `st:initial-inversion:setting`, the inner and outer radii can
depend on the class. The zero class is admissible on every annulus.
All representatives use Borel volume on Cartesian frequency space.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Initial.Inversion
open Angular (Space)
open Sobolev (L2Class)

structure Band where
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  ordered : lo ≤ hi

namespace Band
variable (B : Band)

def shell := {ξ : Space | ‖ξ‖ ∈ Icc B.lo B.hi}

theorem upper_pos : 0 < B.hi := B.pos.trans_le B.ordered

theorem closed : IsClosed B.shell := isClosed_Icc.preimage continuous_norm

theorem compact : IsCompact B.shell :=
  (isCompact_closedBall (0 : Space) B.hi).of_isClosed_subset B.closed
    fun _ hx => mem_closedBall_zero_iff.mpr hx.2

theorem ne_zero {ξ : Space} (hξ : ξ ∈ B.shell) : ξ ≠ 0 :=
  norm_pos_iff.mp (B.pos.trans_le hξ.1)

theorem origin : (0 : Space) ∉ B.shell := fun h => B.ne_zero h rfl

def join (D : Band) : Band :=
  ⟨min B.lo D.lo,max B.hi D.hi,lt_min B.pos D.pos,
    (min_le_left _ _).trans (B.ordered.trans (le_max_left _ _))⟩

theorem left (D : Band) : B.shell ⊆ (B.join D).shell :=
  fun _ hx => ⟨(min_le_left _ _).trans hx.1,hx.2.trans (le_max_left _ _)⟩

theorem right (D : Band) : D.shell ⊆ (B.join D).shell :=
  fun _ hx => ⟨(min_le_right _ _).trans hx.1,hx.2.trans (le_max_right _ _)⟩

def On (u : L2Class 3 ℂ) : Prop := ∀ᵐ ξ ∂volume, ξ ∉ B.shell → u ξ = 0

theorem zero : B.On 0 :=
  (Lp.coeFn_zero ℂ 2 volume).mono fun _ he _ => he

theorem add {D : Band} {u v : L2Class 3 ℂ} (hu : B.On u) (hv : D.On v) :
    (B.join D).On (u+v) := by
  filter_upwards [hu,hv,Lp.coeFn_add u v] with ξ h₁ h₂ he hx
  rw [he,Pi.add_apply,h₁ (fun h => hx (B.left D h)),h₂ (fun h => hx (B.right D h)),zero_add]

theorem smul {u : L2Class 3 ℂ} (hu : B.On u) (c : ℂ) : B.On (c • u) := by
  filter_upwards [hu,Lp.coeFn_smul c u] with ξ h₁ he hx
  rw [he,Pi.smul_apply,h₁ hx,smul_zero]

end Band

def Dstar : Submodule ℂ (L2Class 3 ℂ) where
  carrier := {u | ∃ B : Band, B.On u}
  zero_mem' := ⟨⟨1,1,one_pos,le_rfl⟩,Band.zero _⟩
  add_mem' := by
    rintro u v ⟨B,hB⟩ ⟨D,hD⟩
    exact ⟨B.join D,B.add hB hD⟩
  smul_mem' := by
    rintro c u ⟨B,hB⟩
    exact ⟨B,B.smul hB c⟩

def band (h : Dstar) : Band := h.property.choose

theorem supported (h : Dstar) : (band h).On h.val := h.property.choose_spec

theorem bounded (h : Dstar) : ∀ᵐ ξ ∂volume, (band h).hi < ‖ξ‖ → h.val ξ = 0 :=
  (supported h).mono fun _ he ht => he (fun hx => ht.not_ge hx.2)

def rep (h : Dstar) := (band h).shell.indicator (⇑h.val)

theorem rep_measurable (h : Dstar) : Measurable (rep h) :=
  (Lp.stronglyMeasurable h.val).measurable.indicator (band h).closed.measurableSet

theorem rep_off (h : Dstar) {ξ : Space} (hξ : ξ ∉ (band h).shell) : rep h ξ = 0 :=
  indicator_of_notMem hξ _

theorem rep_zero (h : Dstar) : rep h 0 = 0 := rep_off h (band h).origin

theorem rep_ae (h : Dstar) : rep h =ᵐ[volume] h.val := by
  filter_upwards [supported h] with ξ he
  by_cases hx : ξ ∈ (band h).shell
  · exact indicator_of_mem hx _
  · exact (rep_off h hx).trans (he hx).symm

theorem integrable (h : Dstar) : Integrable h.val volume := by
  letI : IsFiniteMeasure (volume.restrict (band h).shell) :=
    isFiniteMeasure_restrict.mpr (band h).compact.measure_lt_top.ne
  have hh : IntegrableOn h.val (band h).shell volume :=
    ((Lp.memLp h.val).restrict (band h).shell).integrable (by norm_num)
  exact (hh.integrable_indicator (band h).closed.measurableSet).congr (rep_ae h)

end Curvature.Initial.Inversion
