import Curvature.DivCurl.Recovery.Regular
import Curvature.Harmonic.Buffered.Coordinates
import Curvature.Terminal.Setting.Norms

/-!
# Curvature in a terminal harmonic chart

Keep all four curvature slots ordered. A word in the four-element
index set specifies which slots receive the prescribed future normal.
Every remaining argument is a spatial coordinate vector transported
by the embedding. These vectors may have arbitrary metric lengths.
-/

open Filter MeasureTheory Module Set IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Terminal

open Harmonic (X)
open Tensor.WeightedContractions
open DivCurl (MaximalVacuum TimeOrientation)
local notation "I" => 𝓘(ℝ,X)
local notation "B" => Initial.basis

abbrev RIndex := Slot → Slot

def temporalSlots (a : RIndex) : Finset Slot := Finset.univ.filter fun i => a i = 0

def spatialSlots (a : RIndex) (i : Fin (4 - (temporalSlots a).card)) : Spatial :=
  Fin.cases 0 id (a ((temporalSlots a)ᶜ.orderEmbOfFin (spatial_card _) i))

theorem spatialSlots_succ (a : RIndex) (i : Fin (4 - (temporalSlots a).card)) :
    (spatialSlots a i).succ =
      a ((temporalSlots a)ᶜ.orderEmbOfFin (spatial_card _) i) := by
  let k := (temporalSlots a)ᶜ.orderEmbOfFin (spatial_card _) i
  have hn : a k ≠ 0 := by
    have hh := Finset.mem_compl.mp
      ((temporalSlots a)ᶜ.orderEmbOfFin_mem (spatial_card _) i)
    exact fun h => hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  change (Fin.cases 0 id (a k) : Spatial).succ = a k
  generalize a k = j at *
  cases j using Fin.cases with
  | zero => exact (hn rfl).elim
  | succ j => simp

variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace X M] [ChartedSpace K N] {J : ModelWithCorners ℝ F K}
    [IsManifold I ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := X) g j T o)
    (χ : OpenPartialHomeomorph M X)

def curvature (x : X) (a : RIndex) : ℝ :=
  Tensor.inChart B χ (h.U 0 (temporalSlots a)) Fin.elim0 (spatialSlots a) x

theorem curvature_smooth (hc : χ ∈ maximalAtlas I ∞ M) (a : RIndex) :
    ContDiffOn ℝ ∞ (fun x => curvature h χ x a) χ.target := by
  simpa only [preimage_univ,inter_univ] using!
    h.U_regular B 0 (temporalSlots a) χ hc Fin.elim0 (spatialSlots a)

def chartFrame {χ : OpenPartialHomeomorph M X} (hc : χ ∈ maximalAtlas I ∞ M)
    {p : M} (hp : p ∈ χ.source) : Slot → TangentSpace J (j p) :=
  Fin.cons (T p) (fun i => mfderiv I J j p (Atlas.coordinateBasis hc hp B i))

theorem curvature_apply (hc : χ ∈ maximalAtlas I ∞ M) {p : M} (hp : p ∈ χ.source)
    (a : RIndex) :
    curvature h χ (χ p) a =
      h.ambient.jet 0 (j p) (chartFrame (j := j) (T := T) hc hp ∘ a) := by
  letI := tangent_finite I p
  letI := tangent_finite J (j p)
  rw [curvature,Tensor.inChart_apply B hc hp,DivCurl.MaximalVacuum.U,temporal_components,
    h.W_apply]
  refine congrArg (h.ambient.jet 0 (j p)) (funext fun k => ?_)
  by_cases hk : a k = 0
  · have hs : k ∈ temporalSlots a := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩
    rw [arguments_normal _ _ _ _ hs,Function.comp_apply,hk,chartFrame,Fin.cons_zero]
  · have hs : k ∈ range ((temporalSlots a)ᶜ.orderEmbOfFin (spatial_card _)) := by
      rw [Finset.range_orderEmbOfFin]
      simpa [temporalSlots] using hk
    obtain ⟨i,rfl⟩ := hs
    rw [arguments_spatial,Function.comp_apply,Function.comp_apply,← spatialSlots_succ a i,chartFrame,Fin.cons_succ]
    rfl

end Curvature.Terminal
