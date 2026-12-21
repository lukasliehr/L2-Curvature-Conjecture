import Curvature.Initial.LocalLevels
import Curvature.Geometry.RiemannianGauss

/-!
# The level inclusion as a smooth embedded hypersurface

In adapted coordinates the level is the slice with fixed first
coordinate. Translating this coordinate to zero gives the normal form
of an immersion. The ambient normal restricts to the unit normal for
the signed hypersurface formulas.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]

local notation "I" => 𝓘(ℝ,V)

local notation "J" => 𝓘(ℝ,Plane)
open Atlas Hypersurface
namespace Data

variable {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)

variable (s : ℝ)

theorem embedding :
    letI := (D.embedded s).charted
    IsSmoothEmbedding J I ∞ (Subtype.val : level U u s → M) := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  refine ⟨IsImmersionOfComplement.isImmersion (F := ℝ) ?_, Topology.IsEmbedding.subtypeVal⟩
  intro q
  obtain ⟨A,hq⟩ := D.adapted q.property.1
  let χ := (A.slice s).coordinates q
  let c := D.split.symm (s,0)
  let ψ := A.chart.trans (Homeomorph.subRight c).toOpenPartialHomeomorph
  have hψ : ψ ∈ maximalAtlas I ∞ M := by
    apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
    constructor
    · have hs : ψ.source ⊆ A.chart.source := fun _ hx => hx.1
      exact ((contMDiffOn_of_mem_maximalAtlas A.smooth).mono hs).sub_const c
    · have ht : ContMDiff I I ∞ (fun y => y + c) := contMDiff_iff_contDiff.mpr (by fun_prop)
      exact (contMDiffOn_symm_of_mem_maximalAtlas A.smooth).comp ht.contMDiffOn (fun _ hy => hy.2)
  refine IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt
    ((ContinuousLinearEquiv.prodComm ℝ Plane ℝ).trans D.split.symm) χ ψ hq ⟨hq,trivial⟩
    (A.slice_atlas (D.embedded s) q) hψ ?_
  intro y hy
  have hy' : y ∈ χ.target := by simpa [mfld_simps] using hy
  change A.chart ((A.slice s).inverseParam q y) - c = D.split.symm (0,y)
  rw [(A.slice s).inverseParam_apply q hy']
  change A.chart (A.chart.symm ((A.slice s).insert y)) - c = D.split.symm (0,y)
  rw [A.chart.right_inv (show (A.slice s).insert y ∈ A.chart.target from hy')]
  change D.split.symm (s,y) - D.split.symm (s,0) = D.split.symm (0,y)
  rw [← map_sub]
  simp

/-- Smooth local extensions with prescribed value and constant
coefficients in a slice chart. -/
theorem extend (q : level U u s) :
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    ∀ v : TangentSpace J q, ∃ (χ : OpenPartialHomeomorph (level U u s) Plane)
      (w : Plane), χ ∈ maximalAtlas J ∞ (level U u s) ∧ q ∈ χ.source ∧
        SmoothOn (constantField χ w) χ.source ∧ constantField χ w q = v := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  intro v
  obtain ⟨A,hq⟩ := D.adapted q.property.1
  have hχ := A.slice_atlas (D.embedded s) q
  let χ := (A.slice s).coordinates q
  let L := Atlas.differential hχ hq
  refine ⟨χ,L v,hχ,hq,constantField_smooth hχ _,?_⟩
  exact (show (mfderiv J J χ q).IsInvertible from ⟨L, rfl⟩).inverse_apply_self v

theorem hypersurface :
    letI := (D.embedded s).charted
    Hypersurface.Embedded (E := Plane) g (Subtype.val : level U u s → M)
      (fun q => normal g u q.val) (1 : ℝ) := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  refine Hypersurface.Embedded.ofRiemannian D.metric (D.embedding s)
    (by simp [D.dim, Plane]) ?_ (fun q => D.unit q.property.1)
    (fun q w => (D.tangent_normal s q _).mp ⟨w,rfl⟩)
  intro A
  have hs := vectorCoords_regularOn A.hψ (by simp) D.open_set D.smooth_normal
  have hm : MapsTo A.L A.χ.target (A.ψ.target ∩ A.ψ.symm ⁻¹' U) := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := A.χ.surjOn hx
    rw [← A.coord _ hq]
    refine ⟨A.ψ.map_source (A.maps hq), ?_⟩
    rw [mem_preimage, A.ψ.left_inv (A.maps hq)]
    exact q.property.1
  refine (hs.comp A.L.contDiff.contDiffOn hm).congr ?_
  intro x hx
  obtain ⟨q,hq,rfl⟩ := A.χ.surjOn hx
  rw [Function.comp_apply, ← A.coord _ hq, A.coords_apply hq, vectorCoords_apply A.hψ (A.maps hq)]

theorem form_eq :
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    (D.hypersurface s).form = D.restrict s D.theta := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  ext q v w
  rw [(D.hypersurface s).riemannian_form, D.theta_restrict]
  rw [derivativeAlong_extension (Z := normal g u)
    (D.hypersurface s).ambient ((D.embedded s).inclusion_smooth.mdifferentiable (by simp) q)
    ((D.smooth_normal.contMDiffAt (D.open_set.mem_nhds q.property.1)).mdifferentiableAt (by simp))
    (Eventually.of_forall fun _ => rfl)]
  rfl

end Data
end Curvature.Initial.LocalLevels
