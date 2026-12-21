import Curvature.Restart.GraphProduct
import Curvature.Geometry.Temporal.Basic

/-!
# The open graph slab and its spatial labels

For `st:fd205-2:cauchy`, use the graph coordinates before the
time restriction. The open clock domain and its fibres are
literal subtypes, with charts carried by the original labels.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace Module
open scoped ENNReal ContDiff Topology Manifold Real Curvature.NormalFoliation
noncomputable section

namespace Curvature.Restart.GraphSlab
open Harmonic (X)
open Graph.Clock (graphMap)
open NormalFoliation (Data)
open Temporal (Leaf inclusion FlatChart)
local notation "S" => 𝓘(ℝ,X)
local notation "A" => 𝓘(ℝ,ℝ × X)
local notation "R" => 𝓘(ℝ,ℝ)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    {J I : Opens ℝ}
variable {g₀ : BilinearField S Y} {d : Data (E := X) I Y} {f : J × Y → I}
    {a C l U : ℝ} (h : GraphProduct g₀ d f a C l U)

def metric (d : Data (E := X) I Y) (f : J × Y → I) :=
  inducedField A A (graphMap f) d.metric

def clock (q : J × Y) := q.1.val

def domain (h : GraphProduct g₀ d f a C l U) : Time.Domain where
  carrier := J
  connected := h.ordered.interval
  proper := by
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (J.isOpen.mem_nhds h.zero)
    refine ⟨0,h.zero,ε/2,he ?_,half_pos hε⟩
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hε)]
    exact half_lt_self hε

def time (h : GraphProduct g₀ d f a C l U) (s : domain h) : J := ⟨s.val,s.property⟩

abbrev Fibre (h : GraphProduct g₀ d f a C l U) (s : domain h) :=
  Leaf (domain h) (clock (J := J) (Y := Y)) s

def labels (h : GraphProduct g₀ d f a C l U) (s : domain h) : Fibre h s ≃ₜ Y where
  toFun p := p.val.2
  invFun y := ⟨(s,y),rfl⟩
  left_inv p := Subtype.ext (Prod.ext (Subtype.ext p.property.symm) rfl)
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _

@[implicit_reducible] def charts (h : GraphProduct g₀ d f a C l U) :
    ∀ s : domain h, ChartedSpace X (Fibre h s) :=
  fun s => Harmonic.SmallCarrier.inducedCharts (labels h s)

theorem leafManifold : letI := charts h
    ∀ s : domain h, IsManifold S ∞ (Fibre h s) :=
  fun s => Harmonic.SmallCarrier.inducedManifold (labels h s)

def identify (h : GraphProduct g₀ d f a C l U) (s : domain h) : letI := charts h
    Diffeomorph S S Y (Fibre h s) ∞ :=
  letI := charts h
  (Harmonic.SmallCarrier.inducedDiffeomorph (labels h s)).symm

theorem identify_apply (s : domain h) (y : Y) : (identify h s y).val = (s,y) := rfl

theorem inclusion_eq (s : domain h) : letI := charts h
    inclusion (domain h) (clock (J := J) (Y := Y)) s =
      (fun y : Y => (time h s,y)) ∘ (identify h s).symm :=
  letI := charts h
  funext fun p => Subtype.ext_iff.mp ((identify h s).apply_symm_apply p).symm

theorem inclusion_smooth (s : domain h) : letI := charts h
    ContMDiff S A ∞ (inclusion (domain h) (clock (J := J) (Y := Y)) s) := by
  letI := charts h
  rw [inclusion_eq h s]
  exact (NormalFoliation.leaf_smooth (time h s)).comp (identify h s).symm.contMDiff

theorem immersion (s : domain h) : letI := charts h
    ∀ x, Function.Injective (mfderiv S A
      (inclusion (domain h) (clock (J := J) (Y := Y)) s) x) := by
  letI := charts h
  letI := leafManifold h
  intro x u v he
  rw [inclusion_eq h s] at he
  have hd := (NormalFoliation.leaf_smooth (E := X) (time h s)).mdifferentiable (by simp)
    ((identify h s).symm x)
  have he' := (identify h s).symm.contMDiff.mdifferentiable (by simp) x
  erw [mfderiv_comp_apply x hd he',mfderiv_comp_apply x hd he',
    NormalFoliation.leaf_deriv,NormalFoliation.leaf_deriv] at he
  exact ((identify h s).symm.mfderivToContinuousLinearEquiv (by simp) x).injective (Prod.mk.inj he).2

end Curvature.Restart.GraphSlab
