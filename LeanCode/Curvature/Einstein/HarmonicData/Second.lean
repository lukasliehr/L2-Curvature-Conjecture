import Curvature.Einstein.HarmonicData.Initial

/-!
# Signed second form at time zero with within derivatives

The time derivative may be one-sided. The normal equals the
constant time vector along the slice, hence has zero ordinary
tangential partials. This also proves extension independence.
-/

open Filter Matrix Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein
open Sobolev (axis)
open CanonicalData (patch sliceIn pairing normal secondForm derivativeNormal g₀ g₁)
open CanonicalSlab (metric_pair)

namespace HarmonicData
variable {J : Time.Domain} {U : Set SpatialVector} {g : X → Sym 4}
    (P : HarmonicData J U g) {x : SpatialVector}

include P

theorem spatial_jet (hx : x ∈ U) (i : Fin 3) :
    (jetWithin (patch J U) g (point 0 x) i.succ).val =
      block 0 0 0 (Matrix.of (CanonicalData.dh (first g) x i)) := by
  ext a b
  have he : (fun y => (g (point 0 y)).val a b) =ᶠ[𝓝 x] fun y =>
      block (-1) 0 0 (first g y) a b := by
    filter_upwards [P.openSet.mem_nhds hx] with y hy using
      congrArg (fun A : Mat 4 => A a b) (P.block_eq hy)
  rw [CanonicalData.spatial_jet P.openSet P.zero hx P.smooth,he.fderiv_eq (𝕜 := ℝ)]
  cases a using Fin.cases <;> cases b using Fin.cases <;> simp [CanonicalData.dh]

theorem normal_derivative (hx : x ∈ U) (μ : Fin 4) :
    fderiv ℝ (fun y => normal (g (point 0 y)) μ) x = 0 := by
  have he : (fun y => normal (g (point 0 y)) μ) =ᶠ[𝓝 x]
      fun _ => (Pi.single (0:Fin 4) (1:ℝ) : Vec 4) μ := by
    filter_upwards [P.openSet.mem_nhds hx] with y hy using congrFun (P.normal_eq hy) μ
  rw [he.fderiv_eq (𝕜 := ℝ),fderiv_fun_const]
  rfl

theorem derivative (hx : x ∈ U) (i : Fin 3) (μ : Fin 4) :
    derivativeNormal (patch J U) g x i μ =
      christoffel (g (point 0 x)) (jetWithin (patch J U) g (point 0 x)) μ i.succ 0 := by
  rw [derivativeNormal,P.normal_derivative hx,P.normal_eq hx]
  simp [Pi.single_apply]

theorem extension (hx : x ∈ U) {N : X → X} (hn : ContDiffOn ℝ 1 N (patch J U))
    (he : ∀ y ∈ U, N (point 0 y) = axis 0) (i : Fin 3) :
    fderivWithin ℝ N (patch J U) (point 0 x) (axis i.succ) = 0 := by
  have hd := (hn.differentiableOn one_ne_zero _ (CanonicalData.mem_patch.mpr
    ⟨P.zero,hx⟩)).hasFDerivWithinAt
  have hc := (hd.comp x sliceIn.hasFDerivAt.hasFDerivWithinAt
    (show MapsTo sliceIn U (patch J U) from fun y hy => CanonicalData.mem_patch.mpr
      ⟨P.zero,hy⟩)).hasFDerivAt (P.openSet.mem_nhds hx)
  have heq : N ∘ point 0 =ᶠ[𝓝 x] fun _ => axis 0 := (P.openSet.eventually_mem hx).mono he
  have H := hc.fderiv
  rw [heq.fderiv_eq (𝕜 := ℝ),fderiv_fun_const] at H
  rw [← CanonicalData.sliceIn_axis]
  exact (DFunLike.congr_fun H (axis i)).symm

theorem second (hx : x ∈ U) (i j : Fin 3) :
    secondForm (patch J U) g x i j =
      -(1/2:ℝ) * (jetWithin (patch J U) g (point 0 x) 0).val i.succ j.succ := by
  rw [CanonicalData.secondForm_apply]
  simp only [P.derivative hx]
  rw [christoffel_lower (admissible_regular (P.admissible_at hx)),P.spatial_jet hx i,
    P.spatial_jet hx j]
  simp only [block_succ,block_zero,prepend_zero,prepend_succ,Pi.zero_apply]
  ring

theorem patch_data : CanonicalData.Patch U (first g) (secondForm (patch J U) g) := by
  have hm : MapsTo (point 0) U (patch J U) :=
    fun _ hx => CanonicalData.mem_patch.mpr ⟨P.zero,hx⟩
  refine ⟨P.openSet,fun i j => symmetric_entry
    (P.smooth.comp (CanonicalData.slice_smooth.of_le (by simp)).contDiffOn hm) i.succ j.succ,
    fun i j => ?_,fun _ hx => P.first_positive hx,fun x hx => ?_⟩
  · have hc : ContinuousOn (fun x => jetWithin (patch J U) g (point 0 x) 0) U :=
      ((P.smooth.continuousOn_fderivWithin (CanonicalData.patch_uniqueDiff J P.openSet)
        le_rfl).clm_apply continuousOn_const).comp CanonicalData.slice_smooth.continuous.continuousOn hm
    let L := (entry 4 i.succ j.succ).comp (selfAdjoint.submodule ℝ (Mat 4)).subtypeL
    exact (continuousOn_const.mul (L.continuous.comp_continuousOn hc)).congr
      (fun _ hx => P.second hx i j)
  · apply Matrix.IsSymm.ext
    intro i j
    rw [P.second hx,P.second hx,(symm _).apply]

end HarmonicData
end Curvature.Einstein
