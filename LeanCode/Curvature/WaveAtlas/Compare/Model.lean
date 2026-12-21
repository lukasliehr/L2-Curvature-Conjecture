import Curvature.WaveAtlas.Compare.Evolution
import Curvature.Geometry.FoliatedMetric.Second

/-!
# Local isometries of a normal product

On a product with arbitrary boundaryless spatial manifold use
the actual smooth isometric map into the wave domain. Its
differential in a product chart gives a map of full rank and
an isomorphism of the two spatial tangent spaces.
-/

open Filter Module Set TopologicalSpace IsManifold Manifold
open scoped ENNReal ContDiff Topology Real Manifold Matrix.Norms.L2Operator
open scoped Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas.Compare
open Sobolev (axis)
open Weighted (X)
open Einstein (metric point spacePart Sym)
open NormalFoliation (Block Data box box_atlas)
open Forms (K₂ C₂)
local notation "D₄" => 𝓘(ℝ,Einstein.X)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {L J : ℝ} {I : Opens ℝ} {d : Data (E := E) I M} {q : I × M}
    {χ : OpenPartialHomeomorph M E} {s : I} {x : M}
local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)


/-- Local clock-preserving wave coordinates at one product point.
Equality of the metrics forces invertibility in equal dimensions. -/
structure Model (d : Data (E := E) I M) (L J : ℝ) (q : I × M) where
  U : Set (I × M)
  O : Set Einstein.X
  Y : I × M → Einstein.X
  G : Einstein.X → Sym 4
  openSet : IsOpen U
  mem : q ∈ U
  wave : Forms.Setting L J O G
  smooth : ContMDiffOn A D₄ ∞ Y U
  maps : MapsTo Y U O
  clock : ∀ p ∈ U, Y p 0 = p.1.val
  isometry : ∀ p ∈ U, ∀ u v, d.metric p u v =
    metric G (Y p) (mvfderiv A Y p u) (mvfderiv A Y p v)

def Model.coordinates (R : Model d L J (s,x)) (hE : finrank ℝ E = 3)
    (t : I) (hχ : χ ∈ maximalAtlas S ∞ M) (hx : x ∈ χ.source) :
    Coordinates L J (Atlas.coefficients (box t χ) d.metric) (s.val,χ x) := by
  let c := box t χ
  have hc := box_atlas t hχ
  have hq : (s,x) ∈ c.source := by rw [show c = _ from rfl,NormalFoliation.box_source]; exact ⟨trivial,hx⟩
  let D := c.target ∩ c.symm ⁻¹' R.U
  have ho : IsOpen D := c.isOpen_inter_preimage_symm R.openSet
  have hs : ContDiffOn ℝ ∞ (R.Y ∘ c.symm) D :=
    contMDiffOn_iff_contDiffOn.mp (R.smooth.comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hc).mono inter_subset_left) inter_subset_right)
  have hz : (s.val,χ x) ∈ D := ⟨c.map_source hq,
    show c.symm (c (s,x)) ∈ R.U by rw [c.left_inv hq]; exact R.mem⟩
  refine ⟨D,R.O,R.G,R.Y ∘ c.symm,hz,R.wave,
    ⟨(d.smooth.chart_metric hc).mono ho inter_subset_left,R.wave.metric_on,hs,ho.uniqueDiffOn,
      Subset.rfl,fun _ hy => R.maps hy.2,?_,?_⟩,?_⟩
  · rw [finrank_prod,finrank_self,hE]
    simp [Einstein.X,Sobolev.Domain]
  · intro y hy u v
    have h₁ := (R.smooth.contMDiffAt (R.openSet.mem_nhds
      (show c.symm y ∈ R.U from hy.2))).mdifferentiableAt (by simp)
    have h₂ := (contMDiffAt_symm_of_mem_maximalAtlas hc hy.1).mdifferentiableAt (by simp)
    have hd := mfderiv_comp y h₁ h₂
    rw [mfderiv_eq_fderiv] at hd
    rw [hd]
    exact R.isometry (c.symm y) hy.2 _ _
  · intro y hy
    exact (R.clock (c.symm y) hy.2).trans (congrArg Prod.fst (c.right_inv hy.1))

namespace Coordinates

def frame (C : Coordinates L J (Atlas.coefficients (box s χ) d.metric) (s.val,χ x))
    (hχ : χ ∈ maximalAtlas S ∞ M) (hx : x ∈ χ.source) : TangentSpace S x ≃ₗ[ℝ] X :=
  (Atlas.differential hχ hx).toLinearEquiv.trans C.equiv

theorem h_frame (C : Coordinates L J (Atlas.coefficients (box s χ) d.metric) (s.val,χ x))
    (hχ : χ ∈ maximalAtlas S ∞ M) (hx : x ∈ χ.source) (u v : TangentSpace S x) :
    d.h s x u v = Forms.h C.G (C.F (s.val,χ x))
      (C.frame hχ hx u) (C.frame hχ hx v) := by
  let D := Atlas.differential hχ hx
  have hh := C.first_form (d.block s hχ) (show (s.val,χ x) ∈ (I : Set ℝ) ×ˢ χ.target from
    ⟨s.property,χ.map_source hx⟩) (D u) (D v)
  rw [Data.spatialIn,Atlas.coefficients_apply hχ hx,
    show D = _ from rfl,ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply] at hh
  exact hh

theorem k_frame (C : Coordinates L J (Atlas.coefficients (box s χ) d.metric) (s.val,χ x))
    (hχ : χ ∈ maximalAtlas S ∞ M) (hx : x ∈ χ.source) (u v : TangentSpace S x) :
    d.second s x u v = Forms.k C.G (C.F (s.val,χ x))
      (C.frame hχ hx u) (C.frame hχ hx v) := by
  let D := Atlas.differential hχ hx
  have hh := C.second_form (d.block s hχ) (show (s.val,χ x) ∈ (I : Set ℝ) ×ˢ χ.target from
    ⟨s.property,χ.map_source hx⟩) (D u) (D v)
  rw [← d.second_inChart s hχ s.property (χ.map_source hx),Atlas.coefficients_apply hχ hx,
    show D = _ from rfl,ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply] at hh
  exact hh

end Coordinates
end Curvature.WaveAtlas.Compare
