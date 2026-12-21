import Curvature.Sharp.Frame.Time
import Curvature.Sharp.Frame.Density
import Curvature.Sharp.Frame.Example
import Curvature.Sharp.Frame.Measurable
import Curvature.Sharp.Frame.Gradient
import Curvature.Sharp.Frame.Classical
import Curvature.Sharp.FrameComparison

/-!
# Horizontal tensors and frame comparison

Definition `st:sharp-b:setting` and Proposition `sc:sharp:frame-comparison`.
The frame gives the component list at each time. The mixed norms
use coordinate time and Lebesgue measure. The leaf graph instead
uses the metric volume, together with the inverse metric in the
derivative slot.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Sharp.Frame
open Sobolev (L2Class axis)
open Heat.Plane (Comparable)

namespace Slab
variable {K T t : ℝ} (A : Slab K T) {p q : ℕ}

def entries (F : SlabField p q) (z : ℝ × X) :=
  components (A.e z.1 z.2) p q (F z)

def magnitude (F : SlabField p q) (z : ℝ × X) : ℝ := ‖A.entries F z‖

theorem magnitude_eq (F : SlabField p q) (ht : t ∈ Icc 0 T) (x : X) :
    A.magnitude F (t,x) = Tensor.metricNorm ((A.leaf t ht).flat x) (F (t,x)) :=
  ((A.leaf t ht).length_eq x _).symm

def two (F : SlabField p q) := eLpNorm (A.magnitude F) 2 (slab T)

def mixed (a b : ℝ≥0∞) (F : SlabField p q) := xt T a b (A.magnitude F)

def maximal (F : SlabField p q) := Q T (A.magnitude F)

theorem maximal_eq (F : SlabField p q) : A.maximal F = Q T (A.entries F) := by
  unfold maximal magnitude Q xt
  simp only [eLpNorm_norm]

theorem measurable_maximalLength : Measurable A.maximalLength :=
  measurable_timeSup (f := fun z => frameLength (A.P z.1) (A.e z.1) z.2) A.time.1 A.length_continuous


theorem measurable_entries (F : SlabField p q)
    (hf : ∀ I J, Measurable fun z : ↥(Icc (0:ℝ) T ×ˢ (univ : Set X)) => Tensor.components basis p q (F z.val) (I,J)) :
    Measurable fun z : ↥(Icc (0:ℝ) T ×ˢ (univ : Set X)) => A.entries F z.val := by
  let e := fun z : ↥(Icc (0:ℝ) T ×ˢ (univ : Set X)) => A.e z.val.1 z.val.2
  have he (i) : Continuous (fun z : ↥(Icc (0:ℝ) T ×ˢ (univ : Set X)) => e z i) :=
    (A.smooth i).continuousOn.restrict
  have hg : Continuous (fun z : ↥(Icc (0:ℝ) T ×ˢ (univ : Set X)) => (A.P z.val.1).g z.val.2) :=
    A.metric.continuousOn.restrict
  have h₁ (i j) : Measurable (fun z : ↥(Icc (0:ℝ) T ×ˢ (univ : Set X)) => Tensor.transition basis (e z) i j) := by
    have hh : (fun z : ↥(Icc (0:ℝ) T ×ˢ (univ : Set X)) => Tensor.transition basis (e z) i j) =
        (fun z => (A.P z.val.1).g z.val.2 (basis j) (e z i)) := by
      funext z
      rw [Tensor.transition_apply]
      exact (A.leaf z.val.1 z.property.1).dual z.val.2 i (basis j)
    rw [hh]
    exact ((hg.clm_apply continuous_const).clm_apply (he i)).measurable
  have h₂ (i j) : Measurable (fun z : ↥(Icc (0:ℝ) T ×ˢ (univ : Set X)) => Tensor.transition (e z) basis i j) :=
    ((basis.dualBasis i).toContinuousLinearMap.continuous.comp (he j)).measurable
  have hm (I : Word p) (J : Word q) :
      Measurable (fun z : ↥(Icc (0:ℝ) T ×ˢ (univ : Set X)) => Tensor.components (e z) p q (F z.val) (I,J)) := by
    simp_rw [fun z : ↥(Icc (0:ℝ) T ×ˢ (univ : Set X)) => Tensor.components_transition basis (e z) (F z.val) I J]
    exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
      ((Finset.measurable_fun_prod _ fun a _ => h₁ (I a) (i a)).mul
        (Finset.measurable_fun_prod _ fun a _ => h₂ (j a) (J a))).mul (hf i j)
  have hc : Measurable (fun z : ↥(Icc (0:ℝ) T ×ˢ (univ : Set X)) => (A.entries F z.val).ofLp) :=
    measurable_pi_lambda _ fun w => hm ((words p q).symm w).1 ((words p q).symm w).2
  exact (WithLp.measurable_toLp 2 _).comp hc

theorem measurable_magnitude (F : SlabField p q)
    (hf : ∀ I J, Measurable fun z : ↥(Icc (0:ℝ) T ×ˢ (univ : Set X)) => Tensor.components basis p q (F z.val) (I,J)) :
    Measurable fun z : ↥(Icc (0:ℝ) T ×ˢ (univ : Set X)) => A.magnitude F z.val :=
  (A.measurable_entries F hf).norm

end Slab
end Curvature.Sharp.Frame
