import Curvature.Bel.VacuumDivergence.Array
import Curvature.Bel.Vacuum
import Curvature.Introduction.Size.Ricci
import Curvature.Geometry.DifferentialBianchi

/-!
# Curvature derivative and signed Bianchi equations

For `sc:bel:vacuum-divergence`, identify the derivative of the geometric
covariant tensor with the first ambient curvature jet. Then use the
differential Bianchi identity on all five inputs.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Bel.VacuumDivergence

open Tensor Atlas Chart

local notation "I" => 𝓘(ℝ,Model)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Model M]
    [IsManifold I ∞ M] {g : BilinearField I M} {p : M}
    (hg : IsLorentzian I g)

set_option maxRecDepth 4096 in
theorem curvature_derivative :
    covariantDerivative Bel.basis hg.toSmoothMetric hg.curvatureTensor = hg.jetTensor 1 := by
  funext p
  letI := tangent_finite I p
  let χ := chartAt Model p
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have hp := mem_chart_source Model p
  have hx := χ.map_source hp
  have hr : MetricRepresentative I g p p (coefficients χ g) χ.target :=
    ⟨by rwa [extChartAt_source],hx,hg.chart_metric hχ,
      fun _ h => (chartMetric_eq_coefficients g p h.2).symm⟩
  have ha := ((hg.chart_metric hχ).smooth_curvature.contDiffAt
    (χ.open_target.mem_nhds hx)).differentiableAt (by simp)
  apply (components (preferred Bel.basis p) 0 5).injective
  funext ⟨i,k⟩
  rw [covariantDerivative,LinearEquiv.apply_symm_apply,components_eq_evaluate,← covariant_apply,
    SmoothMetric.jetTensor,LinearEquiv.apply_symm_apply,hg.jet_eq
      (chartExtensions_of_smooth contMDiff_id) hr]
  have hv : (fun l => chartD I p p (preferred Bel.basis p (k l))) = Bel.basis ∘ k :=
    funext fun _ => (differential hχ hp).apply_symm_apply _
  change _ = curvatureJet (coefficients χ g) 1 (χ p)
    (fun l => chartD I p p (preferred Bel.basis p (k l)))
  rw [hv,curvatureJet,covJet_succ,covJet_zero]
  have hc := covDeriv_components (g := g) (F := hg.curvatureTensor) (x := χ p)
    (A := curvature (coefficients χ g)) Bel.basis χ ha i k
    (fun l => eventuallyEq_of_mem (χ.open_target.mem_nhds hx)
      fun _ hy => hg.curvatureTensor_inChart Bel.basis hχ i l hy)
  exact hc.symm

def derivEntries (e : Basis Slot ℝ (TangentSpace I p)) (a : Slot) : Components :=
  entries e (Tensor.insert 0 (e a) (covariantDerivative Bel.basis hg.toSmoothMetric
    hg.curvatureTensor p))

theorem derivEntries_eq (e : Basis Slot ℝ (TangentSpace I p)) (a b c d t : Slot) :
    derivEntries hg e a b c d t = hg.jet 1 p ![e a,e b,e c,e d,e t] := by
  letI := tangent_finite I p
  rw [derivEntries,entries,curvature_derivative hg,insert_basis,components_eq_evaluate,
    ← covariant_apply,SmoothMetric.jetTensor,LinearEquiv.apply_symm_apply]
  have he : e ∘ (Fin.cons a ![b,c,d,t]) = ![e a,e b,e c,e d,e t] := by
    funext i; fin_cases i <;> rfl
  rw [he]
  rfl

theorem bianchi {U : Set M} (ho : IsOpen U) (hv : hg.VacuumOn U) (hp : p ∈ U)
    {e : Basis Slot ℝ (TangentSpace I p)} (he : Observer.LorentzFrame (hg.flat p).toLinearMap e 0) :
    Bianchi (derivEntries hg e) := by
  constructor
  · intro i c j
    have hh := hg.vacuum_divergence_smooth ho hv hp e (e i) (e c) (e j)
    change (∑ a, ∑ b, (Matrix.of fun r s => hg.flat p (e r) (e s))⁻¹ a b *
      hg.jet 1 p ![e a,e b,e i,e c,e j]) = 0 at hh
    simpa [inverse_gram_eq he,WeylArray.lorentz,Matrix.diagonal_apply,ite_mul,derivEntries_eq]
      using hh
  · intro a b i d j
    simp only [derivEntries_eq]
    exact hg.second_bianchi _ _ _ _ _
  · intro a b i d j
    obtain ⟨_,hr⟩ := hg.representative_spec p
    rw [derivEntries_eq,derivEntries_eq,hg.jet_one,hg.jet_one,hr.metric.curvatureD_swap_first hr.mem]

end Curvature.Bel.VacuumDivergence
