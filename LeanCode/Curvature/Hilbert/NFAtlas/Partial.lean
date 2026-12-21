import Curvature.ClassicalLapse.Family.Norms
import Curvature.Calculus.CoordinateProducts
import Curvature.Analysis.MixedProduct.Open

/-!
# Scalar partials on an open chart

For the estimates of Lemma 6.36 a spatial multi-index may be split
at any one occurrence. All identities are local on the original
open target, before restriction to a smaller region.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.ClassicalLapse
open Harmonic (X metricMatrix volumeMeasure)
open Green (Comparison closedTail endCore endTail covectorLength)
open Weighted (exterior Region)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
open Extension.Classical (Wnorm MemW classicalPartial MatArray)
open Weighted (JetIndex vol Index)
open Sobolev (classicalGradient)

namespace NFAtlas
open Mixed (derivs unitIndex subindices binomial)
open Weighted (degree)
open Sobolev (axis)

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set X} {x : X} {f g : X → V}

def part (i : Fin 3) (f : X → V) (x : X) := fderiv ℝ f x (axis i)

theorem part_regular (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (i : Fin 3) :
    ContDiffOn ℝ ∞ (part i f) U :=
  (hf.fderiv_of_isOpen ho (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffOn_const

theorem regular (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (α : Index) :
    ContDiffOn ℝ ∞ (classicalPartial α f) U := by
  rw [classicalPartial,← Mixed.derivs_axis]
  exact Mixed.smooth_derivs axis hf ho _

@[simp] theorem partial_zero (f : X → V) : classicalPartial 0 f = f := by
  rw [classicalPartial,← Mixed.derivs_axis,Mixed.derivs_zero]

theorem outer (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (α : Index) (i : Fin 3) (hx : x ∈ U) :
    classicalPartial (α + unitIndex i) f x = fderiv ℝ (classicalPartial α f) x (axis i) := by
  simp only [classicalPartial,← Mixed.derivs_axis]
  exact Mixed.derivs_step axis hf ho _ _ hx

theorem inner_part (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (α : Index) (i : Fin 3) :
    EqOn (classicalPartial α (part i f)) (classicalPartial (α + unitIndex i) f) U := by
  induction α using Mixed.index_induction with
  | base =>
    intro x hx
    rw [partial_zero,outer ho hf _ _ hx,partial_zero]
    rfl
  | step α j ih =>
    intro x hx
    rw [outer ho (part_regular ho hf i) _ _ hx,(ih.eventuallyEq_of_mem (ho.mem_nhds hx)).fderiv_eq,
      add_right_comm α (unitIndex j),outer ho hf _ _ hx]

theorem partial_congr (ho : IsOpen U) (he : EqOn f g U) (α : Index) :
    EqOn (classicalPartial α f) (classicalPartial α g) U :=
  fun _ hx => (Sobolev.directional_congr (he.eventuallyEq_of_mem (ho.mem_nhds hx)) _).eq_of_nhds

theorem partial_post (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (L : V →L[ℝ] W)
    (α : Index) : EqOn (classicalPartial α (fun y => L (f y))) (fun y => L (classicalPartial α f y)) U := by
  induction α using Mixed.index_induction with
  | base => simp [EqOn]
  | step α i ih =>
    intro x hx
    have hd := ((regular ho hf α).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
    rw [outer ho (f := fun y => L (f y)) (L.contDiff.comp_contDiffOn hf) _ _ hx,
      (ih.eventuallyEq_of_mem (ho.mem_nhds hx)).fderiv_eq]
    change fderiv ℝ (L ∘ classicalPartial α f) x (axis i) = L (classicalPartial _ f x)
    rw [outer ho hf _ _ hx,(L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
    rfl

theorem partial_add (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (α : Index) : EqOn (classicalPartial α (fun y => f y + g y))
      (fun y => classicalPartial α f y + classicalPartial α g y) U := by
  induction α using Mixed.index_induction with
  | base => simp [EqOn]
  | step α i ih =>
    intro x hx
    have hd := ((regular ho hf α).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
    have he := ((regular ho hg α).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
    dsimp only
    rw [outer ho (hf.add hg) _ _ hx,(ih.eventuallyEq_of_mem (ho.mem_nhds hx)).fderiv_eq,
      outer ho hf _ _ hx,outer ho hg _ _ hx]
    exact DFunLike.congr_fun (hd.hasFDerivAt.add he.hasFDerivAt).fderiv (axis i)

theorem partial_sum {ι : Type*} [Fintype ι] {u : ι → X → V} (ho : IsOpen U)
    (hu : ∀ i, ContDiffOn ℝ ∞ (u i) U) (α : Index) :
    EqOn (classicalPartial α (fun y => ∑ i, u i y)) (fun y => ∑ i, classicalPartial α (u i) y) U := by
  simp only [classicalPartial,← Mixed.derivs_axis]
  exact CoordinateProducts.derivs_sum (m := degree α) ho (fun i _ =>
    (hu i).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)) le_rfl

theorem split_index {α : Index} (h : α ≠ 0) : ∃ β : Index, ∃ i, α = β + unitIndex i := by
  induction α using Mixed.index_induction with
  | base => exact (h rfl).elim
  | step β i _ => exact ⟨β,i,rfl⟩

end NFAtlas
end Curvature.ClassicalLapse
