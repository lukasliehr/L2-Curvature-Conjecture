import Curvature.Optical.ClosedData.Metric
import Curvature.Optical.ScreenAlgebra

/-!
# Curvature through the caps of a closed normal product

All four directions are ambient. Differentiating the closed Christoffel
symbols in the full cylinder gives the same values as differentiating
any smooth metric representative at either included time boundary.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ClosedData

open Chart (Form Lin)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} (d : ClosedData a c E M)
    {χ : OpenPartialHomeomorph M E} {W : Set (ℝ × E)}
    {z : ℝ × E} {g : ℝ × E → Form (ℝ × E)}

local notation "D" => ℝ × E

def curvatureOpIn (χ : OpenPartialHomeomorph M E) (z : ℝ × E) :
    Lin D (Lin D (Lin D D)) :=
  let B := fderivWithin ℝ (d.Γ χ) (cylinder a c E) z + Chart.composeGamma (d.Γ χ z)
  B - B.flip

def curvatureIn (χ : OpenPartialHomeomorph M E) (z : ℝ × E) : D [×4]→L[ℝ] ℝ :=
  Chart.prependSlot (E := D) (F := Lin D (Lin D D)) 3
    (Chart.prependSlot (E := D) (F := Lin D D) 2 (Chart.lowerEnd (d.metricIn χ z)))
    (d.curvatureOpIn χ z)

def tensorIn (χ : OpenPartialHomeomorph M E) (z : ℝ × E) : Tensor D 0 4 :=
  (Tensor.covariantEquiv D 4).symm (d.curvatureIn χ z).toMultilinearMap

theorem tensorIn_apply (χ : OpenPartialHomeomorph M E) (z u v x y : ℝ × E) :
    Bel.value (d.tensorIn χ z) u v x y = d.metricIn χ z (d.curvatureOpIn χ z u v y) x := by
  rw [Bel.value,tensorIn,LinearEquiv.apply_symm_apply]
  rfl

theorem curvatureOpIn_eq (hz : z ∈ cylinder a c E ∩ W)
    (hg : Chart.IsMetricOn g W) (he : EqOn g (d.metricIn χ) (cylinder a c E ∩ W)) :
    d.curvatureOpIn χ z = Chart.curvatureOp (Chart.christoffel g) z := by
  letI := FiniteDimensional.complete ℝ E
  have hc : d.Γ χ =ᶠ[𝓝[cylinder a c E] z] Chart.christoffel g := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hg.isOpen.mem_nhds hz.2)]
      with y h₁ h₂ using d.Γ_eq hg.isOpen ⟨h₁,h₂⟩ hg.smooth he
  have h := d.Γ_eq hg.isOpen hz hg.smooth he
  rw [curvatureOpIn,hc.fderivWithin_eq h,fderivWithin_eq_fderiv (unique d.lt z hz.1)
    ((hg.smooth_christoffel.contDiffAt (hg.isOpen.mem_nhds hz.2)).differentiableAt (by simp)),h]
  rfl

theorem curvatureIn_eq (hz : z ∈ cylinder a c E ∩ W)
    (hg : Chart.IsMetricOn g W) (he : EqOn g (d.metricIn χ) (cylinder a c E ∩ W)) :
    d.curvatureIn χ z = Chart.curvature g z := by
  rw [curvatureIn,d.curvatureOpIn_eq hz hg he,← he hz]
  rfl

theorem weyl_of_ricci (hz : z ∈ cylinder a c E ∩ W)
    (hg : Chart.IsMetricOn g W) (he : EqOn g (d.metricIn χ) (cylinder a c E ∩ W))
    {L : D ≃ₗ[ℝ] Dual ℝ D} (hL : L.toLinearMap = (d.metricIn χ z).toBilinForm)
    {b : Basis Slot ℝ D} (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (hv : Chart.ricci g z = 0) : Bel.IsWeyl L (d.tensorIn χ z) := by
  letI := FiniteDimensional.complete ℝ E
  have h (i j k l) : Bel.entries b (d.tensorIn χ z) i j k l =
      Chart.curvatureValue g z (b i) (b j) (b k) (b l) := by
    rw [Bel.entries_apply,Bel.value,tensorIn,d.curvatureIn_eq hz hg he,LinearEquiv.apply_symm_apply]
    rfl
  have ha : PairSymm (Bel.entries b (d.tensorIn χ z)) :=
    ⟨⟨fun _ _ _ _ => by rw [h,h,Chart.curvatureValue_swap_first],
      fun _ _ _ _ => by rw [h,h,hg.curvatureValue_swap_last hz.2]⟩,
      fun _ _ _ _ => by rw [h,h,hg.pair_symmetry hz.2]⟩
  apply Bel.isWeyl_of_entries hb
  refine ⟨ha,fun i j k l => ?_,fun j l => ?_⟩
  · rw [← Bel.cyclic_reorder ha,h,h,h,hg.cyclic hz.2]
  · have hb' : Observer.LorentzFrame (g z).toBilinForm b 0 := by
      rw [he hz,← hL]
      exact hb
    have hr := hg.ricci_signed hz.2 (b := b) (ε := WeylArray.sign)
      (fun i => (sq _).symm.trans (WeylArray.sign_sq i)) hb' (b j) (b l)
    rw [hv,zero_apply,zero_apply] at hr
    simp only [WeylArray.ricci,h]
    exact hr.symm

end Curvature.Optical.ClosedData
