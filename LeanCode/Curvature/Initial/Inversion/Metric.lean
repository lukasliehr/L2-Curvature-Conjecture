import Curvature.Initial.Inversion.Metric.Basic
import Curvature.Initial.ScalarImplicit.Background
import Curvature.Sobolev.ThreeSmooth

/-!
# The physical and background metric sizes

Definition `st:initial-inversion:setting` (1). The physical term
measures the inverse, and the background term measures the metric
itself. Pointwise bounds follow from continuity and positivity on
open sets. No finiteness of the sizes is assumed.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Inversion
open Parabolic.Graph (Field)
open Sobolev (classicalGradient)

def n₀ (F : Field) : ℝ≥0∞ :=
  ∑ i, ∑ j, eLpNorm (fun x => F x i j) ⊤ volume

def n₁ (F : Field) : ℝ≥0∞ :=
  ∑ i, ∑ j, eLpNorm (classicalGradient (fun x => F x i j)) 3 volume

def N (F : Field) := n₀ F + n₁ F

def defect (F : Field) : Field := fun x => F x - 1

def δ (g gbar : Field) := N (defect (G g)) + N (defect gbar)

def η (g : Field) := n₀ (defect (G g))

theorem defect_gradient (F : Field) (i j : Fin 3) :
    classicalGradient (fun x => defect F x i j) = classicalGradient (fun x => F x i j) := by
  funext x
  apply PiLp.ext
  intro l
  simp only [classicalGradient,defect,Matrix.sub_apply,fderiv_sub_const]

theorem n₁_defect (F : Field) : n₁ (defect F) = n₁ F := by
  simp only [n₁,defect_gradient]

theorem eta_bound (g gbar : Field) : η g + n₁ (G g) ≤ δ g gbar := by
  rw [δ,N,n₁_defect]
  exact le_self_add

theorem entry_continuous {F : Field} (h : ContDiff ℝ ∞ F) (i j : Fin 3) :
    Continuous (fun x => F x i j) ∧
      Continuous (classicalGradient (fun x => F x i j)) := by
  have hh : ContDiff ℝ ∞ (fun x => F x i j) := (RicciCoordinates.coord i j).contDiff.comp h
  exact ⟨hh.continuous,Sobolev.classicalGradient_continuous (hh.of_le (by simp))⟩

theorem defect_smooth {F : Field} (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (defect F) :=
  h.sub contDiff_const

theorem Metric.measurable {g : Field} (h : Metric g) (i j : Fin 3) :
    Measurable (fun x => defect g x i j) ∧
      Measurable (classicalGradient (fun x => defect g x i j)) := by
  obtain ⟨h₀,h₁⟩ := entry_continuous (defect_smooth h.smooth) i j
  exact ⟨h₀.measurable,h₁.measurable⟩

theorem continuous_sup {f : X → ℝ} (hf : Continuous f) (x : X) :
    ‖f x‖ₑ ≤ eLpNorm f ⊤ volume := by
  rw [eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]
  rw [← iSup_eq_essSup (μ := volume) (f := fun z => ‖f z‖ₑ)
    (fun z c hc => (isOpen_lt continuous_const hf.enorm).measure_ne_zero _ ⟨z,hc⟩)]
  exact le_iSup (fun z => ‖f z‖ₑ) x

theorem entry_le {F : Field} (h : ContDiff ℝ ∞ F) (x : X) (i j : Fin 3) :
    ‖F x i j‖ₑ ≤ n₀ F := by
  refine (continuous_sup (entry_continuous h i j).1 x).trans ?_
  unfold n₀
  exact (Finset.single_le_sum (f := fun k => eLpNorm (fun x => F x i k) ⊤ volume)
    (fun _ _ => zero_le) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, eLpNorm (fun x => F x a b) ⊤ volume)
      (fun _ _ => zero_le) (Finset.mem_univ i))

theorem Metric.inverse_entry_le {g : Field} (h : Metric g) (x : X) (i j : Fin 3) :
    ‖(G g x - 1) i j‖ₑ ≤ η g :=
  entry_le (defect_smooth h.inverse.smooth) x i j

end Curvature.Initial.Inversion
