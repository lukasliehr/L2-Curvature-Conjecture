import Curvature.Heat.Parameter
import Curvature.Measure.Completion
import Curvature.Sharp.Frame.Field
import Curvature.Fourier.ProductL2

/-!
# Joint representatives and frame components on the interval

The input convention `st:sharp-b:interface` uses Borel versions of
each tensor coordinate for the product of interval and plane volumes.
Only the values of the metric and frame need to be jointly continuous.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Sharp.Interface
open Frame (Leaf ListSpace Word basis)
open Heat.Parameter (Time completed)

def dt (T : ℝ) : Measure (Time T) := (volume : Measure ℝ).comap Subtype.val
def measure (T : ℝ) : Measure (Time T × X) := (dt T).prod volume

theorem dt_mass (T : ℝ) : dt T univ = ENNReal.ofReal T := by
  letI : MeasureSpace (Time T) := Measure.Subtype.measureSpace
  change (volume : Measure (Time T)) univ = _
  rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc,sub_zero]

instance (T : ℝ) : IsFiniteMeasure (dt T) := ⟨(dt_mass T).trans_lt ENNReal.ofReal_lt_top⟩

theorem completed_le (T : ℝ) : (inferInstance : MeasurableSpace (Time T)) ≤ completed T :=
  fun _ hs => hs.nullMeasurableSet (μ := dt T)

abbrev Field (T : ℝ) (p q : ℕ) := Time T × X → Tensor X p q

variable {T K : ℝ} {p q : ℕ} {F G : Field T p q} {L : Time T → Leaf K}

def Lebesgue (F : Field T p q) : Prop :=
  ∀ i : Tensor.Index (Fin 2) p q,
    NullMeasurable (fun z => Tensor.components basis p q (F z) i) (measure T)

def Borel (F : Field T p q) : Prop :=
  ∀ i : Tensor.Index (Fin 2) p q,
    Measurable (fun z => Tensor.components basis p q (F z) i)

theorem borel_version (h : Lebesgue F) :
    ∃ G : Field T p q, Borel G ∧ F =ᵐ[measure T] G := by
  choose v hv he using fun i => exists_measurable_representative (h i)
  let A := Tensor.components basis p q
  let G := fun z => A.symm (fun i => v i z)
  have heq (z : Time T × X) : A (G z) = fun i => v i z := A.apply_symm_apply _
  refine ⟨G,fun i => ?_,?_⟩
  · change Measurable (fun z => A (G z) i)
    simp_rw [heq]
    exact hv i
  · filter_upwards [ae_all_iff.mpr he] with z hz
    exact A.injective ((funext hz).trans (heq z).symm)

def version (F : Field T p q) (h : Lebesgue F) : Field T p q := (borel_version h).choose

theorem version_borel (h : Lebesgue F) : Borel (version F h) := (borel_version h).choose_spec.1

theorem version_ae (h : Lebesgue F) : F =ᵐ[measure T] version F h := (borel_version h).choose_spec.2

structure Joint (L : Time T → Leaf K) : Prop where
  metric : Continuous (fun z : Time T × X => (L z.1).P.g z.2)
  frame : ∀ i, Continuous (fun z : Time T × X => (L z.1).e z.2 i)

def entries (L : Time T → Leaf K) (F : Field T p q) (z : Time T × X) :
    ListSpace (p+q) := Frame.components ((L z.1).e z.2) p q (F z)

theorem entries_norm (L : Time T → Leaf K) (F : Field T p q) (z : Time T × X) :
    ‖entries L F z‖ = Tensor.metricNorm ((L z.1).flat z.2) (F z) :=
  ((L z.1).length_eq z.2 _).symm

theorem Joint.measurable_entries (hL : Joint L) (hF : Borel F) :
    Measurable (entries L F) := by
  let e (z : Time T × X) := (L z.1).e z.2
  have he (i) : Continuous (fun z => e z i) := hL.frame i
  have h₁ (i j) : Measurable (fun z => Tensor.transition basis (e z) i j) := by
    have hh : (fun z => Tensor.transition basis (e z) i j) =
        (fun z => (L z.1).P.g z.2 (basis j) (e z i)) := by
      funext z
      rw [Tensor.transition_apply]
      exact (L z.1).dual z.2 i (basis j)
    rw [hh]
    exact ((hL.metric.clm_apply continuous_const).clm_apply (he i)).measurable
  have h₂ (i j) : Measurable (fun z => Tensor.transition (e z) basis i j) :=
    ((basis.dualBasis i).toContinuousLinearMap.continuous.comp (he j)).measurable
  have hm (I : Word p) (J : Word q) :
      Measurable (fun z => Tensor.components (e z) p q (F z) (I,J)) := by
    simp_rw [fun z => Tensor.components_transition basis (e z) (F z) I J]
    exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
      ((Finset.measurable_fun_prod _ fun a _ => h₁ (I a) (i a)).mul
        (Finset.measurable_fun_prod _ fun a _ => h₂ (j a) (J a))).mul (hF (i,j))
  have hc : Measurable (fun z => (entries L F z).ofLp) :=
    measurable_pi_lambda _ fun w => hm ((Frame.words p q).symm w).1 ((Frame.words p q).symm w).2
  exact (WithLp.measurable_toLp 2 _).comp hc

theorem Joint.density (hL : Joint L) :
    Continuous (fun z : Time T × X => (L z.1).P.ρ z.2) := by
  have he (i j : Fin 2) : Continuous (fun z : Time T × X => (L z.1).P.matrix z.2 i j) :=
    (hL.metric.clm_apply continuous_const).clm_apply continuous_const
  simp only [Heat.Plane.Comparable.ρ,Matrix.det_fin_two]
  exact (((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))).sqrt

end Curvature.Sharp.Interface
