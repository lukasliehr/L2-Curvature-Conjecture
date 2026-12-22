import Curvature.Initial.Annulus.Defects
import Curvature.Initial.Local.Ambient
import Curvature.Initial.EntireGraph
import Curvature.Measure.Mollifier

/-!
# Prepared physical cap data

Definition 72.15, `st:fm096-2:cap-data`. Use the cutoff input itself.
Its parameters contain one annulus witness, including the full tame
sequence. The physical fields are h and l, the auxiliary fields g
and k. All four are expressed in the same normalized x coordinates.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Cap
open Extension.Classical (Choices Setup X Sym eSym B Matrix3 classicalPartial project)
open Annulus (CutoffInput Parameters)
open Weighted (JetIndex StringIndex directions vol unweightedNorm)
open Parabolic.Graph (Field)
open Sobolev (directional classicalGradient)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every ordered list occurs once, including the empty list. -/
def ordered (l : ℕ) (f : X → E) (x : X) : PiLp 2 (fun _ : StringIndex l => E) :=
  WithLp.toLp 2 fun a => directional (directions a) f x

theorem ordered_sq (l : ℕ) (f : X → E) (x : X) :
    ‖ordered l f x‖^2 = ∑ a : StringIndex l, ‖directional (directions a) f x‖^2 :=
  PiLp.norm_sq_eq_of_L2 _ _

theorem ordered_zero (f : X → E) (x : X) : ‖ordered 0 f x‖ = ‖f x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [ordered_sq,Fintype.sum_subsingleton _ Fin.elim0]
  simp [directions,directional]

theorem entry_le {l : ℕ} (f : X → E) (x : X) (a : StringIndex l) :
    ‖directional (directions a) f x‖ ≤ ‖ordered l f x‖ :=
  PiLp.norm_apply_le (ordered l f x) a

/-- The completed-volume integer norm in the multi-index convention. -/
def integer (μ : Measure X) (s : ℕ) (f : X → E) :=
  (∑ α : JetIndex s, eLpNorm (α := NullMeasurableSpace X μ)
    (classicalPartial α.val f) 2 μ.completion ^ 2) ^ (1/2:ℝ)

theorem integer_eq [CompleteSpace E] {Ω : Weighted.Region} {f : X → E}
    (hf : ContDiffOn ℝ ∞ f Ω) (s : ℕ) :
    integer (vol Ω) s f = unweightedNorm Ω s f := by
  unfold integer unweightedNorm Weighted.unweightedSq
  refine congrArg (· ^ (1/2:ℝ)) (Finset.sum_congr rfl fun α _ => congrArg (· ^ 2) ?_)
  have hc := hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl s)
  have he := Weighted.derivative_classical hc (Weighted.mem_indices.mp α.property)
  rw [Mixed.derivs_axis] at he
  have hm := Sobolev.HasWeakDeriv.target (Sobolev.classical_weak hc _ (Weighted.mem_indices.mp α.property)).1
  exact (eLpNorm_completion_eq hm.aestronglyMeasurable 2).trans (eLpNorm_congr_ae he.symm)

theorem integer_global [CompleteSpace E] {f : X → E} (hf : ContDiff ℝ ∞ f) (s : ℕ) :
    integer volume s f = unweightedNorm ⊤ s f := by
  simpa only [Weighted.vol_top] using integer_eq (Ω := ⊤) hf.contDiffOn s

theorem gradient_smooth {f : X → E} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (classicalGradient f) :=
  (contDiff_piLp 2).mpr fun _ => (hf.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).clm_apply
    contDiff_const

variable {c : Choices} {S : Setup c} {p : Parameters S} (D : CutoffInput p)

theorem input_size :
    D.d.η = integer (vol (B 1)) 2 (fun x => D.d.g x - eSym) +
      integer (vol (B 1)) 1 D.d.k := by
  rw [integer_eq (Ω := B 1) ((D.d.metric.mono D.d.ball).sub contDiffOn_const),
    integer_eq (Ω := B 1) (D.d.second.mono D.d.ball),D.d.eta_eq]
  rfl

theorem fields (x : X) :
    D.h x = D.g₀ ((4:ℝ) • x) ∧ D.l x = (4:ℝ) • D.k₀ ((4:ℝ) • x) ∧
    D.g x = 1 + p.cut.χ ((4:ℝ) • x) • (D.h x - 1) ∧
    D.k x = project (D.g x) (p.cut.χ ((4:ℝ) • x) • D.l x) := ⟨rfl,rfl,rfl,rfl⟩

theorem joined : Local.SmoothData D.g₀ D.k₀ :=
  ⟨Extension.Classical.Interior.matrix_smooth D.bounds.smooth.1,
    Extension.Classical.Interior.matrix_smooth D.bounds.smooth.2,
    fun x => D.bounds.elliptic.positive x (mem_univ _),
    fun x => (Extension.Classical.mem_Sym _).mp (D.w.k x).property⟩

theorem physical : Local.SmoothData D.h D.l :=
  ⟨D.physical_smooth.1,D.physical_smooth.2,fun x => (joined D).positive ((4:ℝ) • x),
    fun x => ((joined D).symm ((4:ℝ) • x)).smul _⟩

theorem auxiliary : Local.SmoothData D.g D.k :=
  ⟨D.smooth_metric,D.smooth_second,D.positive,D.symmetric⟩

theorem elliptic (x : X) :
    EntireGraph.Comparable (D.h x) ∧ EntireGraph.Comparable (D.g x) := by
  constructor
  · intro v
    rw [D.h_eq,Parabolic.Graph.form_dot]
    exact ⟨(D.physical.elliptic x v).1,(D.physical.elliptic x v).2.trans
      (mul_le_mul_of_nonneg_right (by norm_num : (3:ℝ)/2 ≤ 2) (sq_nonneg _))⟩
  exact (Annulus.Auxiliary.elliptic D).bounds x

end Curvature.Initial.Cap
