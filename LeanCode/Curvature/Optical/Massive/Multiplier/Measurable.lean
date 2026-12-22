import Curvature.Optical.Massive.Multiplier.Slices
import Curvature.Fourier.ProductL2

/-!
# Completed-time measurability for prescribed L² slices

For `st:ff110-1:multiplier` the slice of a Borel representative
is the zero class on inadmissible inputs. It agrees almost everywhere
in time with the original classes. Completion then gives strong
measurability of the prescribed map itself, with no modification of
the values in a literal supremum.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X Cutoff)
open Sobolev (L2Class)
open Heat.Parameter (Time completed)
open Hodge (intervalMeasure)
open Fourier.ProductL2 (slice slice_of_ae coe_slice)

variable {s : ℝ} {q : Mode} {E : Type*} [NormedAddCommGroup E]
    {f g : Time s × X → E} {u v : Time s → L2Class 2 E}

namespace Admissible

theorem of_two (hf : AEStronglyMeasurable f ((intervalMeasure s).prod volume))
    (h : ∀ᵐ t ∂intervalMeasure s, MemLp (fun x => f (t,x)) 2 volume) :
    Admissible .two f (slice volume f) :=
  ⟨hf,fun _ => h.mono fun _ ht => coe_slice ht,by simp⟩

theorem of_sup (hf : AEStronglyMeasurable f ((intervalMeasure s).prod volume))
    (h : ∀ t, MemLp (fun x => f (t,x)) 2 volume) :
    Admissible .sup f (slice volume f) :=
  ⟨hf,by simp,fun _ t => coe_slice (h t)⟩

theorem eq_ae (h : Admissible q f u) :
    ∀ᵐ t ∂intervalMeasure s, ⇑(u t) =ᵐ[volume] fun x => f (t,x) := by
  cases q with
  | two => exact h.two rfl
  | sup => exact .of_forall (h.sup rfl)

theorem slice_eq (h : Admissible .sup f u) (t : Time s) : slice volume f t = u t :=
  slice_of_ae (h.sup rfl t).symm

theorem version (h : Admissible q f u)
    (he : f =ᵐ[(intervalMeasure s).prod volume] g) :
    u =ᵐ[intervalMeasure s] slice volume g := by
  filter_upwards [h.eq_ae,Measure.ae_ae_eq_curry_of_prod he] with t ht he'
  exact (slice_of_ae (ht.trans he').symm).symm

theorem congr_ae (h : Admissible q f u) (h' : Admissible q g v)
    (he : f =ᵐ[(intervalMeasure s).prod volume] g) : u =ᵐ[intervalMeasure s] v :=
  (h.version he).trans (h'.version EventuallyEq.rfl).symm

theorem congr_sup (h : Admissible .sup f u) (h' : Admissible .sup g v)
    (he : ∀ t, (fun x => f (t,x)) =ᵐ[volume] fun x => g (t,x)) : u = v :=
  funext fun t => Lp.ext (((h.sup rfl t).trans (he t)).trans (h'.sup rfl t).symm)

theorem borel (h : Admissible q f u) :
    ∃ G : Time s × X → E, StronglyMeasurable G ∧
      f =ᵐ[(intervalMeasure s).prod volume] G ∧ u =ᵐ[intervalMeasure s] slice volume G :=
  ⟨h.joint.mk f,h.joint.stronglyMeasurable_mk,h.joint.ae_eq_mk,h.version h.joint.ae_eq_mk⟩

theorem stronglyMeasurable [SeparableSpace E] (h : Admissible q f u) :
    StronglyMeasurable[completed s] u := by
  letI : SeparableSpace (Lp ℝ 2 (volume : Measure X)) :=
    (Fourier.separable_euclidean_L2 2 ℝ).1
  letI : SeparableSpace (L2Class 2 E) := Fourier.ProductL2.separable volume E
  letI : MeasurableSpace (L2Class 2 E) := _root_.borel (L2Class 2 E)
  letI : BorelSpace (L2Class 2 E) := ⟨rfl⟩
  obtain ⟨G,hG,_,he⟩ := h.borel
  have ha : AEStronglyMeasurable u (intervalMeasure s) :=
    (Fourier.ProductL2.stronglyMeasurable_slice volume hG).aestronglyMeasurable.congr he.symm
  have hm : Measurable[completed s,_] u := ha.aemeasurable.nullMeasurable
  exact hm.stronglyMeasurable

theorem real_project [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (h : Admissible q f u) (C : Cutoff) (j : ℕ) :
    StronglyMeasurable[completed s] (fun t => Sharp.realProject C j (u t)) :=
  (Sharp.realProject C j).continuous.comp_stronglyMeasurable h.stronglyMeasurable

theorem complex_project [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]
    (h : Admissible q f u) (C : Cutoff) (j : ℕ) :
    StronglyMeasurable[completed s] (fun t => Sharp.project C j (u t)) :=
  (Sharp.project C j).continuous.comp_stronglyMeasurable h.stronglyMeasurable

end Admissible

end Curvature.Optical.Massive
