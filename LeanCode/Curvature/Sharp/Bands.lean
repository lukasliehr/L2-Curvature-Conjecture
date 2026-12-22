import Curvature.Sharp.Bands.Basic
import Curvature.Heat.Parameter.Slab

/-!
# Measurable component lists and block norms

Lemma `st:sharp-b:bands-supply`. Apply each fixed Fourier block to
the supplied list, and use the parameter calculus for every fixed
geometric symbol. Only for joint fields do we start with a Borel
version and use zero on an inadmissible slice.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Sharp.Bands
open Frame (Leaf)
open Heat.Parameter (Time completed Lists)
open Heat (Profiles)
open Interface (Field)

variable {T K : ℝ} {r p q : ℕ} {L : Time T → Leaf K}

abbrev Joint (L : Time T → Leaf K) :=
  Heat.Parameter.Joint (K := fun _ => K) (M := fun _ => ENNReal.ofReal K) L

theorem continuous_fields (h : Joint L) : Interface.Joint L := ⟨h.metric,h.frame⟩

/-- Supply of all fixed symbols on prescribed lists. The input values
at exceptional times are passed through the same bounded maps. -/
theorem prescribed (hT : T ∈ Ioc 0 1) (h : Joint L) (C : Cutoff)
    (j : ℕ) (g : Heat.Symbol) {u : Time T → Lists r}
    (hu : StronglyMeasurable[completed T] u) :
    StronglyMeasurable[completed T] (fun t => realProject C j (u t)) ∧
    StronglyMeasurable[completed T] (fun t =>
      (L t).read r (op (L t) r g (((L t).read r).symm (u t)))) ∧
    Measurable[completed T,_] (fun t => ‖op (L t) r g (((L t).read r).symm (u t))‖) := by
  refine ⟨(realProject C j).continuous.comp_stronglyMeasurable hu,?_⟩
  simp only [read_op_symm,norm_op_symm]
  exact Heat.Parameter.measurable_calculus hT h g hu

theorem supply (hT : T ∈ Ioc 0 1) (h : Joint L) (C : Cutoff)
    (j : ℕ) (g : Heat.Symbol) {u : ∀ t, (L t).Pivot r}
    (hu : StronglyMeasurable[completed T] (fun t => (L t).read r (u t))) :
    StronglyMeasurable[completed T] (fun t => fourier (L t) C j (u t)) ∧
    StronglyMeasurable[completed T] (fun t => (L t).read r (op (L t) r g (u t))) ∧
    Measurable[completed T,_] (fun t => ‖op (L t) r g (u t)‖) := by
  simpa only [ContinuousLinearEquiv.symm_apply_apply,fourier] using
    prescribed hT h C j g hu

theorem measurable_masses (hT : T ∈ Ioc 0 1) (h : Joint L) (C : Cutoff)
    (P : Profiles) {u : ∀ t, (L t).Pivot r}
    (hu : StronglyMeasurable[completed T] (fun t => (L t).read r (u t))) (j : ℕ) :
    Measurable[completed T,_] (fun t => a (L t) P (u t) j) ∧
    Measurable[completed T,_] (fun t => b (L t) C (u t) j) ∧
    Measurable[completed T,_] (fun t => d (L t) C (u t) j) := by
  obtain ⟨hd,_,ha⟩ := supply hT h C j (P.h j) hu
  have hb := (supply hT h C j (C.band j) hu).2.2
  simp only [a,b,d,heat_eq,spectral_eq,← ofReal_norm]
  exact ⟨ha.ennreal_ofReal,hb.ennreal_ofReal,hd.norm.measurable.ennreal_ofReal⟩

theorem field (hT : T ∈ Ioc 0 1) (h : Joint L) (C : Cutoff)
    (j : ℕ) (g : Heat.Symbol) {F : Field T p q} (hF : Interface.Lebesgue F) :
    let V := Interface.version F hF
    let u := Interface.input L V
    StronglyMeasurable[completed T] (fun t => fourier (L t) C j (u t)) ∧
    StronglyMeasurable[completed T] (fun t => (L t).read (p+q) (op (L t) (p+q) g (u t))) ∧
    Measurable[completed T,_] (fun t => ‖op (L t) (p+q) g (u t)‖) := by
  refine supply hT h C j g (u := Interface.input L (Interface.version F hF)) ?_
  simp only [Interface.read_input]
  exact (continuous_fields h).completed_lists (Interface.version_borel hF)

theorem field_masses (hT : T ∈ Ioc 0 1) (h : Joint L) (C : Cutoff)
    (P : Profiles) {F : Field T p q} (hF : Interface.Lebesgue F) (j : ℕ) :
    let u := Interface.input L (Interface.version F hF)
    Measurable[completed T,_] (fun t => a (L t) P (u t) j) ∧
    Measurable[completed T,_] (fun t => b (L t) C (u t) j) ∧
    Measurable[completed T,_] (fun t => d (L t) C (u t) j) := by
  refine measurable_masses hT h C P (u := Interface.input L (Interface.version F hF)) ?_ j
  simp only [Interface.read_input]
  exact (continuous_fields h).completed_lists (Interface.version_borel hF)

end Curvature.Sharp.Bands
