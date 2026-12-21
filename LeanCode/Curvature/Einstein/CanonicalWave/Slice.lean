import Curvature.Einstein.CanonicalData
import Curvature.Einstein.Inversion
import Curvature.Einstein.Signature
import Curvature.Geometry.Time.Regularity

/-!
# Canonical data on the initial slice of a time patch

For `st:einstein-a:canonical`, the interval may include zero at
either end. The ambient within-derivative restricts to the ordinary
spatial derivative on the open spatial domain.
-/

open Filter Matrix Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.CanonicalData
open Sobolev (axis)

def patch (J : Time.Domain) (U : Set SpatialVector) : Set X :=
  slab J ∩ spacePart ⁻¹' U

def sliceIn : SpatialVector →L[ℝ] X := LinearMap.toContinuousLinearMap {
  toFun := point 0
  map_add' x y := by
    ext i
    cases i using Fin.cases <;> simp
  map_smul' t x := by
    ext i
    cases i using Fin.cases <;> simp }

def spatialOut : X →L[ℝ] SpatialVector := LinearMap.toContinuousLinearMap {
  toFun := spacePart
  map_add' _ _ := rfl
  map_smul' _ _ := rfl }

@[simp] theorem sliceIn_apply (x : SpatialVector) : sliceIn x = point 0 x := rfl

@[simp] theorem spatialOut_apply (y : X) : spatialOut y = spacePart y := rfl

@[simp] theorem sliceIn_axis (i : Fin 3) : sliceIn (axis i) = axis i.succ := by
  ext j
  cases j using Fin.cases <;> simp [axis,PiLp.single_apply,Ne.symm (Fin.succ_ne_zero i)]

theorem slice_embedding : Topology.IsEmbedding (point 0) := by
  have he : spacePart ∘ point 0 = id := funext (spacePart_point 0)
  exact Topology.IsEmbedding.of_comp sliceIn.continuous spatialOut.continuous
    (by change Topology.IsEmbedding (spacePart ∘ point 0); rw [he]; exact .id)

theorem slice_smooth : ContDiff ℝ ∞ (point 0) := sliceIn.contDiff

theorem slice_injective : Function.Injective sliceIn :=
  slice_embedding.injective

variable {J : Time.Domain} {U : Set SpatialVector} {x : SpatialVector} {s : ℝ} {g : X → Sym 4}

theorem mem_patch : point s x ∈ patch J U ↔ s ∈ J.carrier ∧ x ∈ U := by
  simp [patch,slab]

theorem patch_uniqueDiff (J : Time.Domain) (ho : IsOpen U) : UniqueDiffOn ℝ (patch J U) := by
  let L : X →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hc : Convex ℝ (slab J) := J.connected.convex.linear_preimage L.toLinearMap
  have hn : (interior (slab J)).Nonempty := by
    obtain ⟨r,hr⟩ := J.interior_nonempty
    exact ⟨point r 0,preimage_interior_subset_interior_preimage L.continuous
      (show point r 0 ∈ L ⁻¹' interior J.carrier from hr)⟩
  exact (uniqueDiffOn_convex hc hn).inter (ho.preimage spatialOut.continuous)

/-- The within-derivative on the time line at zero. -/
theorem time_jet (h₀ : (0:ℝ) ∈ J.carrier) (hx : x ∈ U)
    (hg : ContDiffOn ℝ 1 g (patch J U)) :
    HasDerivWithinAt (fun r => g (point r x)) (jetWithin (patch J U) g (point 0 x) 0)
      J.carrier 0 := by
  have he : HasDerivAt (fun r => point r x) (axis 0) 0 := by
    have hh : (fun r => point r x) = fun r => point 0 x + r • (axis 0 : X) := by
      funext r
      ext i
      cases i using Fin.cases <;> simp [axis]
    rw [hh]
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (axis 0 : X)).const_add (point 0 x))
  have hd := (hg.differentiableOn one_ne_zero _ (mem_patch.mpr ⟨h₀,hx⟩)).hasFDerivWithinAt
  exact hd.comp_hasDerivWithinAt _ he.hasDerivWithinAt fun _ hr => mem_patch.mpr ⟨hr,hx⟩

theorem data_iff (h₀ : (0:ℝ) ∈ J.carrier) (hg : ContDiffOn ℝ 1 g (patch J U))
    (G H : SpatialVector → Sym 4) :
    HasData (patch J U) g G H ↔ ∀ x ∈ U, g (point 0 x) = G x ∧
      HasDerivWithinAt (fun r => g (point r x)) (H x) J.carrier 0 := by
  constructor
  · intro hd x hx
    obtain ⟨ha,hb⟩ := hd _ (mem_patch.mpr ⟨h₀,hx⟩)
    exact ⟨ha,hb ▸ time_jet h₀ hx hg⟩
  · intro hd x hx
    have hu := (mem_patch.mp hx).2
    exact ⟨(hd x hu).1,((time_jet h₀ hu hg).derivWithin (J.uniqueDiff _ h₀)).symm.trans
      ((hd x hu).2.derivWithin (J.uniqueDiff _ h₀))⟩

theorem spatial_jet (ho : IsOpen U) (h₀ : (0:ℝ) ∈ J.carrier) (hx : x ∈ U)
    (hg : ContDiffOn ℝ 1 g (patch J U)) (i : Fin 3) (a b : Fin 4) :
    (jetWithin (patch J U) g (point 0 x) i.succ).val a b =
      fderiv ℝ (fun y => (g (point 0 y)).val a b) x (axis i) := by
  let L := (entry 4 a b).comp (selfAdjoint.submodule ℝ (Mat 4)).subtypeL
  have hd := (hg.differentiableOn one_ne_zero _ (mem_patch.mpr ⟨h₀,hx⟩)).hasFDerivWithinAt
  have hc := (hd.comp x sliceIn.hasFDerivAt.hasFDerivWithinAt
    (show MapsTo sliceIn U (patch J U) from fun y hy => mem_patch.mpr ⟨h₀,hy⟩)).hasFDerivAt
      (ho.mem_nhds hx)
  have he := (L.hasFDerivAt.comp x hc).fderiv
  change _ = fderiv ℝ (L ∘ g ∘ point 0) x (axis i)
  rw [he]
  change _ = L (fderivWithin ℝ g (patch J U) (point 0 x) (sliceIn (axis i)))
  rw [sliceIn_axis]
  rfl

namespace Patch

variable {h k : Field} (p : Patch U h k) (h₀ : (0:ℝ) ∈ J.carrier)
    (hg : ContDiffOn ℝ 1 g (patch J U)) (hd : HasData (patch J U) g (g₀ h) (g₁ h k))

include p h₀ hd

theorem initial (hx : x ∈ U) :
    (g (point 0 x)).val = block (-1) 0 0 (h x) ∧
    (g (point 0 x)).val⁻¹ = block (-1) 0 0 (h x)⁻¹ ∧
    (jetWithin (patch J U) g (point 0 x) 0).val =
      block (2 * trace h k x) (shift h x) (shift h x) ((-2:ℝ) • k x) := by
  obtain ⟨ha,hb⟩ := hd x (mem_patch.mpr ⟨h₀,hx⟩)
  rw [ha,hb]
  exact ⟨p.g₀_val hx,p.g₀_inv hx,p.g₁_val hx⟩

include hg

theorem initial_space (hx : x ∈ U) (i : Fin 3) :
    (jetWithin (patch J U) g (point 0 x) i.succ).val =
      block 0 0 0 (Matrix.of (dh h x i)) := by
  ext a b
  have he : (fun y => (g (point 0 y)).val a b) =ᶠ[𝓝 x] fun y => block (-1) 0 0 (h y) a b := by
    filter_upwards [p.openSet.mem_nhds hx] with y hy using
      congrArg (fun A : Mat 4 => A a b) (p.initial h₀ hd hy).1
  rw [spatial_jet p.openSet h₀ hx hg,he.fderiv_eq (𝕜 := ℝ)]
  cases a using Fin.cases <;> cases b using Fin.cases <;> simp [dh]

theorem near_initial (hx : x ∈ U) :
    ∀ᶠ y in 𝓝[patch J U] (point 0 x), g y ∈ admissible := by
  have he := (hd _ (mem_patch.mpr ⟨h₀,hx⟩)).1
  exact (hg.continuousOn _ (mem_patch.mpr ⟨h₀,hx⟩)).eventually
    (isOpen_admissible.mem_nhds (he.symm ▸ p.g₀_admissible hx))

theorem signature_near (hx : x ∈ U) :
    ∀ᶠ y in 𝓝[patch J U] (point 0 x),
      Symmetric.negativeIndex (g y).val = 1 ∧ Symmetric.positiveIndex (g y).val = 3 ∧
      (g y).val 0 0 < 0 ∧ (spatial (g y).val).PosDef :=
  (p.near_initial h₀ hg hd hx).mono fun y hy => signature (symm (g y)) hy.1 hy.2.1 hy.2.2

end Patch
end Curvature.Einstein.CanonicalData
