import Curvature.Initial.CauchyRows.Intersection
import Curvature.FIO.Weights.Domain
import Curvature.Initial.Inversion

/-!
# Annular and smooth data in the coefficient domains

The smooth test sequence in the second domain approximates both
weighted coordinates at once, as required in `st:fd091-1:energy`.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.CauchyRows
open FIO (Scalar H X₁)
open FIO.Spectral (Core)
open FIO.Weights (base graph)
open Inversion (Inputs S₀)

def joint : X₂ ≃L[ℂ] H := first.trans FIO.Weights.weight

theorem joint_formula (x : X₂) (i : Fin 2) :
    ⇑(joint x i) =ᵐ[volume] fun ξ => ((1+‖ξ‖) * ‖ξ‖) • rep (value x) i ξ :=
  joint_ae x i

/-- An annular f has stored first coordinate λf. -/
def annular : Inputs →ₗ[ℂ] X :=
  scale.symm.toLinearEquiv.toLinearMap.comp (base.comp FIO.Weights.scale.toLinearMap)

def annular₂ : Inputs →ₗ[ℂ] X₂ :=
  first.symm.toLinearEquiv.toLinearMap.comp (graph.comp FIO.Weights.scale.toLinearMap)

theorem scale_annular (f : Inputs) : scale (annular f) = base (FIO.Weights.scale f) :=
  scale.apply_symm_apply _

theorem first_annular (f : Inputs) : first (annular₂ f) = graph (FIO.Weights.scale f) :=
  first.apply_symm_apply _

theorem value_annular (f : Inputs) : value (annular₂ f) = annular f := by
  apply scale.injective
  rw [← first_value,first_annular,FIO.Weights.graph_value,scale_annular]

theorem power_annular (f : Inputs) :
    square (power (annular₂ f)) = base (FIO.Weights.scale (FIO.Weights.scale f)) := by
  rw [← first_radius,first_annular,FIO.Weights.graph_radius]

theorem annular_rep (f : Inputs) (i : Fin 2) :
    rep (annular f) i =ᵐ[volume] ⇑(base f i) := by
  apply ((represents (annular f) (fun j => ⇑(base f j))).mpr ?_) i
  rw [scale_annular]
  exact FIO.Weights.scale_radius f

def smoothCore : Core →ₗ[ℂ] Inputs where
  toFun := FIO.Weights.test
  map_add' u v := Prod.ext (map_add S₀.inclusion (u 0) (v 0)) (map_add S₀.inclusion (u 1) (v 1))
  map_smul' c u := Prod.ext (map_smul S₀.inclusion c (u 0)) (map_smul S₀.inclusion c (u 1))

theorem test_scale (u : Core) :
    FIO.Weights.scale (smoothCore u) = smoothCore (fun i => S₀.multiply (u i)) :=
  Prod.ext (S₀.multiply_ae _).symm (S₀.multiply_ae _).symm

theorem test_divide (u : Core) :
    FIO.Weights.scale (smoothCore fun i => S₀.divide (u i)) = smoothCore u := by
  rw [test_scale]
  simp only [S₀.multiply_divide]

def tests := annular.comp smoothCore
def tests₂ := annular₂.comp smoothCore

theorem value_tests (u : Core) : value (tests₂ u) = tests u := value_annular _

theorem tests_rep (u : Core) (i : Fin 2) : rep (tests u) i =ᵐ[volume] (u i).val := by
  refine (annular_rep (smoothCore u) i).trans ?_
  change ⇑(base (FIO.Weights.test u) i) =ᵐ[volume] _
  rw [FIO.Weights.test_base]
  exact FIO.Spectral.entry_ae _

theorem tests_dense : DenseRange tests := by
  have hd := scale.symm.surjective.denseRange.comp FIO.Spectral.ordinary_dense
    scale.symm.continuous
  intro x
  refine closure_mono ?_ (hd x)
  rintro _ ⟨u,rfl⟩
  refine ⟨fun i => S₀.divide (u i),scale.injective ?_⟩
  rw [Function.comp_apply,scale.apply_symm_apply,tests,LinearMap.comp_apply,scale_annular,test_divide]
  exact FIO.Weights.test_base _

set_option maxHeartbeats 650000 in
theorem tests₂_dense : DenseRange tests₂ := by
  have hd := first.symm.surjective.denseRange.comp FIO.Spectral.intersection_dense
    first.symm.continuous
  intro x
  refine closure_mono ?_ (hd x)
  rintro _ ⟨u,rfl⟩
  refine ⟨fun i => S₀.divide (u i),first.injective ?_⟩
  rw [Function.comp_apply,first.apply_symm_apply,tests₂,LinearMap.comp_apply,first_annular,test_divide]
  exact FIO.Weights.test_graph _

theorem simultaneous (x : X₂) :
    ∃ u : ℕ → Core, Tendsto (fun n => tests₂ (u n)) atTop (𝓝 x) ∧
      Tendsto (fun n => tests (u n)) atTop (𝓝 (value x)) ∧
      Tendsto (fun n => square (power (tests₂ (u n)))) atTop (𝓝 (square (power x))) := by
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp (tests₂_dense x)
  choose u hu using hv
  have he : Tendsto (fun n => tests₂ (u n)) atTop (𝓝 x) := ht.congr' (.of_forall fun n => (hu n).symm)
  exact ⟨u,he,((value.continuous.tendsto x).comp he).congr' (.of_forall fun n => value_tests _),
    ((square.continuous.comp power.continuous).tendsto x).comp he⟩

end Curvature.Initial.CauchyRows
