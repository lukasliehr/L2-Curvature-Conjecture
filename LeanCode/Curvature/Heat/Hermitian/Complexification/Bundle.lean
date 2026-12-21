import Curvature.Heat.Hermitian.Bundle
import Curvature.Heat.Plane.Fibre

/-!
# The complexification of a real metric bundle

For `st:fm039-1:closed-gradient-form`, use the complexified fibres of
Section 4. A chart reads the two intrinsic real parts of a complex
vector in the same real trivialization. Its transition map is two
copies of the original transition map. In particular no regularity of
the arbitrary bases in `Sobolev.Complexified` is assumed.
-/

open Filter MeasureTheory Bundle FiberBundle Module Set Topology
open scoped Bundle ContDiff InnerProductSpace Manifold

noncomputable section

namespace Curvature.Heat.Hermitian.Complexification

open Sobolev Complexified Plane.Fibre

section Fibre

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]

/-- Real and imaginary parts identify one fibre with an ordered real pair. -/
def parts : Complexified V ≃L[ℝ] V × V :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => (realPart V z, imag z)
      invFun := fun p => ofPair p.1 p.2
      left_inv := Plane.Fibre.assemble
      right_inv := fun _ => by simp
      map_add' := fun _ _ => by simp
      map_smul' := fun c z => by
        change (realPart V ((c:ℂ) • z), imag ((c:ℂ) • z)) =
          (c • realPart V z, c • imag z)
        simp only [real_smul, imag_smul, Complex.ofReal_re, Complex.ofReal_im, zero_smul,
          sub_zero, add_zero] }

end Fibre

variable {M : Type*} [TopologicalSpace M] (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    (V : M → Type*) [TopologicalSpace (TotalSpace A V)] [∀ x, NormedAddCommGroup (V x)]
    [∀ x, InnerProductSpace ℝ (V x)] [∀ x, FiniteDimensional ℝ (V x)]
    [FiberBundle A V] [VectorBundle ℝ A V]

/-- Modelled on two copies of the original real model space. -/
abbrev Fibres (x : M) := Complexified (V x)

private def chart (a : M) : Pretrivialization (A × A) (π (A × A) (Fibres V)) where
  toFun z := (z.1,(trivializationAt A V a (TotalSpace.mk' A z.1 (realPart _ z.2))).2,
    (trivializationAt A V a (TotalSpace.mk' A z.1 (imag z.2))).2)
  invFun z := ⟨z.1, ofPair ((trivializationAt A V a).symm z.1 z.2.1)
    ((trivializationAt A V a).symm z.1 z.2.2)⟩
  source := (π (A × A) (Fibres V)) ⁻¹' (trivializationAt A V a).baseSet
  target := (trivializationAt A V a).baseSet ×ˢ univ
  map_source' _ hz := ⟨hz,trivial⟩
  map_target' _ hz := hz.1
  left_inv' := by
    rintro ⟨x,z⟩ hx
    change x ∈ (trivializationAt A V a).baseSet at hx
    simp only [Trivialization.symm_apply_apply_mk _ hx, Plane.Fibre.assemble]
  right_inv' := by
    rintro ⟨x,u,v⟩ ⟨hx,_⟩
    change x ∈ (trivializationAt A V a).baseSet at hx
    simp only [realPart_ofPair, imag_ofPair, Trivialization.apply_mk_symm _ hx]
  open_target := (trivializationAt A V a).open_baseSet.prod isOpen_univ
  baseSet := (trivializationAt A V a).baseSet
  open_baseSet := (trivializationAt A V a).open_baseSet
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

private theorem linear_chart (a : M) : (chart A V a).IsLinear ℝ := by
  constructor
  intro x hx
  let L := (trivializationAt A V a).continuousLinearEquivAt ℝ x hx
  exact ((parts (V x)).trans (L.prodCongr L)).toLinearEquiv.toLinearMap.isLinear

private def transition (a b x : M) : A × A →L[ℝ] A × A :=
  let L : A →L[ℝ] A := (trivializationAt A V a).coordChangeL ℝ (trivializationAt A V b) x
  L.prodMap L

private theorem transition_apply (a b x : M)
    (hx : x ∈ (chart A V a).baseSet ∩ (chart A V b).baseSet) (u : A × A) :
    transition A V a b x u = (chart A V b ⟨x,(chart A V a).symm x u⟩).2 := by
  have he : (chart A V a).symm x u =
      ofPair ((trivializationAt A V a).symm x u.1) ((trivializationAt A V a).symm x u.2) := by
    exact (TotalSpace.mk_injective (F := A × A) x) ((chart A V a).mk_symm hx.1 u)
  rw [he]
  have h := (trivializationAt A V a).coordChangeL_apply (R := ℝ) (trivializationAt A V b)
    (b := x) hx
  refine Prod.ext ?_ ?_
  · change _ = (trivializationAt A V b (TotalSpace.mk' A x (realPart (V x) _))).2
    rw [realPart_ofPair]
    exact h u.1
  · change _ = (trivializationAt A V b (TotalSpace.mk' A x (imag (V := V x) _))).2
    rw [imag_ofPair]
    exact h u.2

/-- The genuine real vector bundle structure on the complexification. -/
def prebundle : VectorPrebundle ℝ (A × A) (Fibres V) where
  pretrivializationAtlas := range (chart A V)
  pretrivialization_linear' := by rintro _ ⟨a,rfl⟩; exact linear_chart A V a
  pretrivializationAt := chart A V
  mem_base_pretrivializationAt x := mem_baseSet_trivializationAt A V x
  pretrivialization_mem_atlas x := mem_range_self x
  exists_coordChange := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    have hc := continuousOn_coordChange ℝ (trivializationAt A V a) (trivializationAt A V b)
    exact ⟨transition A V a b, hc.prod_mapL ℝ hc, transition_apply A V a b⟩
  totalSpaceMk_isInducing x := by
    let L := VectorBundle.continuousLinearEquivAt ℝ A V x
    exact isInducing_const_prod.mpr
      ((parts (V x)).trans (L.prodCongr L)).toHomeomorph.isInducing

scoped instance : TopologicalSpace (TotalSpace (A × A) (Fibres V)) :=
  (prebundle A V).totalSpaceTopology

scoped instance : FiberBundle (A × A) (Fibres V) := (prebundle A V).toFiberBundle

scoped instance : VectorBundle ℝ (A × A) (Fibres V) := (prebundle A V).toVectorBundle

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace H]
    {I : ModelWithCorners ℝ D H} [ChartedSpace H M] [ContMDiffVectorBundle ∞ A V I]

private theorem smooth_prebundle : (prebundle A V).IsContMDiff I ∞ where
  exists_contMDiffCoordChange := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    have hc := contMDiffOn_coordChangeL (IB := I) (trivializationAt A V a)
      (trivializationAt A V b) (n := ∞)
    exact ⟨transition A V a b, hc.clm_prodMap hc, transition_apply A V a b⟩

scoped instance : ContMDiffVectorBundle ∞ (A × A) (Fibres V) I :=
  letI := smooth_prebundle A V (I := I)
  (prebundle A V).contMDiffVectorBundle I

theorem chart_apply (a x : M) (z : Fibres V x) :
    (trivializationAt (A × A) (Fibres V) a (TotalSpace.mk' _ x z)).2 =
      ((trivializationAt A V a (TotalSpace.mk' A x (realPart _ z))).2,
        (trivializationAt A V a (TotalSpace.mk' A x (imag z))).2) := rfl

end Curvature.Heat.Hermitian.Complexification
