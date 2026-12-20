import Curvature.Harmonic.Chart
import Curvature.Harmonic.FixedChart.Products

/-!
# Convergence of transition coefficients

For Step 2 of `st:fd019-2:atlas`, use the Frobenius norm at each ordered
pair of derivative directions, and retain the actual smooth functions
for taking further derivatives of their entries.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Transition

open RicciCoordinates (part part_coord)
open FixedChart (MetricField Strong)

structure InverseConvergence (U : Set X) (A : ℕ → MetricField) (B : MetricField) : Prop where
  isOpen : IsOpen U
  smooth : ∀ n, ContDiffOn ℝ ∞ (A n) U
  limit_smooth : ContDiffOn ℝ ∞ B U
  uniform : TendstoUniformlyOn A B atTop U
  value : Strong (volume.restrict U) ⊤ A B
  first : ∀ i, Strong (volume.restrict U) 6 (fun n => part i (A n)) (part i B)
  second : ∀ k i, Strong (volume.restrict U) 2
    (fun n => part k (part i (A n))) (part k (part i B))

variable {U : Set X} {A : ℕ → MetricField} {B : MetricField}

theorem strong_of_eqOn {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {f f' : ℕ → X → E} {g g' : X → E} (h : Strong (volume.restrict U) p f g)
    (ho : IsOpen U) (hf : ∀ n, EqOn (f n) (f' n) U) (hg : EqOn g g' U) :
    Strong (volume.restrict U) p f' g' := by
  have he (n) : f n =ᵐ[volume.restrict U] f' n :=
    (ae_restrict_mem ho.measurableSet).mono fun _ hx => hf n hx
  have he' : g =ᵐ[volume.restrict U] g' :=
    (ae_restrict_mem ho.measurableSet).mono fun _ hx => hg hx
  exact ⟨fun n => (h.mem n).ae_eq (he n), h.limit.ae_eq he',
    h.tendsto.congr fun n => eLpNorm_congr_ae ((he n).sub he')⟩

namespace InverseConvergence

theorem entry (h : InverseConvergence U A B) (a b : Fin 3) :
    Strong (volume.restrict U) ⊤ (fun n x => A n x a b) (fun x => B x a b) :=
  h.value.entry a b

private theorem entry_eq (ho : IsOpen U) (h : ContDiffOn ℝ ∞ B U) (i a b : Fin 3) :
    EqOn (fun x => part i B x a b) (part i (fun x => B x a b)) U :=
  fun _ hx => (part_coord ((h.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)) i a b).symm

theorem first_entry (h : InverseConvergence U A B) (i a b : Fin 3) :
    Strong (volume.restrict U) 6 (fun n => part i (fun x => A n x a b))
      (part i (fun x => B x a b)) := by
  haveI : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩
  exact strong_of_eqOn ((h.first i).entry a b) h.isOpen
    (fun n => entry_eq h.isOpen (h.smooth n) i a b) (entry_eq h.isOpen h.limit_smooth i a b)

private theorem second_eq (ho : IsOpen U) (h : ContDiffOn ℝ ∞ B U) (k i a b : Fin 3) :
    EqOn (fun x => part k (part i B) x a b) (part k (part i (fun x => B x a b))) U := by
  have hi : ContDiffOn ℝ ∞ (part i B) U :=
    (h.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const
  intro x hx
  have he : (fun y => part i B y a b) =ᶠ[𝓝 x] part i (fun y => B y a b) :=
    mem_of_superset (ho.mem_nhds hx) fun _ hy => entry_eq ho h i a b hy
  exact (entry_eq ho hi k a b hx).trans (DFunLike.congr_fun he.fderiv_eq _)

theorem second_entry (h : InverseConvergence U A B) (k i a b : Fin 3) :
    Strong (volume.restrict U) 2 (fun n => part k (part i (fun x => A n x a b)))
      (part k (part i (fun x => B x a b))) :=
  strong_of_eqOn ((h.second k i).entry a b) h.isOpen
    (fun n => second_eq h.isOpen (h.smooth n) k i a b)
    (second_eq h.isOpen h.limit_smooth k i a b)

end InverseConvergence
end Curvature.Harmonic.Transition
