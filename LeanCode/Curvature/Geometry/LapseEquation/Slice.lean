import Curvature.Geometry.LapseEquation.Electric
import Curvature.Hypersurface.Momentum

/-!
# Signed Gauss identities on a slice at arbitrary time

The inclusion x ↦ (t,x) is affine. Translate the time coordinate so
the inclusion is linear, apply the signed hypersurface calculation,
and return both Ricci tensors and the electric form to the original
chart. The argument retains the ambient Ricci term off vacuum.

See `sc:geometry:lapse`.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature

namespace Chart
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : F → Form F} {V : Set F}

theorem IsMetricOn.translate (hG : IsMetricOn G V) (a : F) :
    IsMetricOn (fun y => G (y+a)) ((fun y => y+a) ⁻¹' V) :=
  ⟨hG.isOpen.preimage (continuous_id.add continuous_const),
    hG.smooth.comp (f := fun y => y+a) (contDiffOn_id.add contDiffOn_const)
      (mapsTo_preimage _ _),fun _ hy => hG.symm _ hy,fun _ hy => hG.invertible _ hy⟩

theorem christoffel_translate (G : F → Form F) (a : F) :
    christoffel (fun y => G (y+a)) = fun y => christoffel G (y+a) := by
  funext y
  rw [christoffel,christoffel,fderiv_comp_add_right]

theorem curvatureOp_translate (G : F → Form F) (a y : F) :
    curvatureOp (christoffel (fun x => G (x+a))) y = curvatureOp (christoffel G) (y+a) := by
  rw [christoffel_translate,curvatureOp,curvatureOp,fderiv_comp_add_right]

theorem ricci_translate [FiniteDimensional ℝ F] (G : F → Form F) (a y : F) :
    ricci (fun x => G (x+a)) y = ricci G (y+a) := by
  rw [ricci,ricci,ricciEnd,ricciEnd,curvatureOp_translate]

end Chart

namespace NormalFoliation.Block
open Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {n : ℝ × E → ℝ} {h : ℝ × E → Form E}
    {g : ℝ × E → Form (ℝ × E)} {z : ℝ × E} (B : Block U n h g)
include B

omit B [FiniteDimensional ℝ E] in
private theorem translate_space (t : ℝ) (x : E) : spaceL E x + (t,0) = (t,x) := by
  simp [space]

/-- Timelike normal and its negative sign in the translated chart. -/
def hypersurface (t : ℝ) : Hypersurface.Slice E (ℝ × E) where
  U := sliceDomain U t
  V := (fun y => y + (t,0)) ⁻¹' U
  L := spaceL E
  g := fun y => g (y + (t,0))
  h := slice h t
  N := slice (normal n) t
  ε := -1
  sign := by norm_num
  codim := by rw [finrank_prod,finrank_self,add_comm]
  ambient := B.ambient.translate (t,0)
  metric := B.slice_metric t
  maps := by
    intro x hx
    change spaceL E x + (t,0) ∈ U
    rwa [translate_space]
  injective := fun _ _ he => congrArg Prod.snd he
  positive := fun _ hx => B.spacelike _ hx
  smooth := B.normal_smooth.comp (f := fun x => (t,x)) (contDiffOn_const.prodMk contDiffOn_id)
    (mapsTo_preimage _ _)
  unit := by
    intro x hx
    rw [translate_space]
    exact B.normal_unit hx
  normal := by
    intro x hx u
    rw [translate_space]
    exact B.orthogonal hx u
  induced := by
    intro x hx u v
    rw [translate_space]
    exact (B.space_space hx u v).symm

theorem hypersurface_ricci (z : ℝ × E) :
    ricci (B.hypersurface z.1).g ((B.hypersurface z.1).L z.2) = ricci g z := by
  change ricci (fun x => g (x + (z.1,0))) (spaceL E z.2) = _
  rw [ricci_translate,translate_space]

theorem hypersurface_electric (z : ℝ × E) (u v : E) :
    (B.hypersurface z.1).electric z.2 u v = electric n g z u v := by
  rw [Hypersurface.Slice.electric,curvatureValue]
  dsimp only [hypersurface]
  rw [curvatureOp_translate,translate_space]
  rfl

theorem hypersurface_normalD (hz : z ∈ U) :
    (B.hypersurface z.1).normalD z.2 = normalD n g z := by
  have hd := (B.normal_smooth.contDiffAt (B.isOpen.mem_nhds hz)).differentiableAt (by simp)
  apply ContinuousLinearMap.ext
  intro u
  rw [Hypersurface.Slice.normalD_apply,Hypersurface.Slice.along]
  dsimp only [hypersurface]
  simp only [christoffel_translate,translate_space,slice_derivative hd]
  rfl

theorem hypersurface_b (hz : z ∈ U) :
    (B.hypersurface z.1).b z.2 = k n g z := by
  ext u v
  rw [Hypersurface.Slice.b_apply,B.hypersurface_normalD hz]
  dsimp only [hypersurface]
  rw [translate_space,neg_one_mul]
  rfl

theorem hypersurface_shape (hz : z ∈ U) :
    (B.hypersurface z.1).shape z.2 = shape h (k n g) z := by
  rw [Hypersurface.Slice.shape,B.hypersurface_b hz]
  rfl

theorem hypersurface_mean (hz : z ∈ U) :
    (B.hypersurface z.1).mean z.2 = mean h (k n g) z := by
  rw [Hypersurface.Slice.mean,B.hypersurface_shape hz]
  rfl

theorem electric_trace (hz : z ∈ U) :
    mean h (electric n g) z = ricci g z (normal n z) (normal n z) := by
  obtain ⟨b,hb⟩ := exists_ortho_frame (B := (h z).toBilinForm) (B.spatial_symm hz)
    (B.spacelike _ hz) rfl
  have he := (B.hypersurface z.1).electric_trace (x := z.2) hz b hb
  simp only [B.hypersurface_electric, B.hypersurface_ricci] at he
  rw [B.mean_ortho hz b hb]
  exact he

theorem contracted_gauss (hz : z ∈ U) (u v : E) :
    electric n g z u v = ricci (slice h z.1) z.2 u v - ricci g z (space u) (space v) +
      mean h (k n g) z * k n g z u v - square h (k n g) z u v := by
  have he := (B.hypersurface z.1).signed_ricci (x := z.2) hz u v
  rw [B.hypersurface_ricci,B.hypersurface_electric,B.hypersurface_mean hz,B.hypersurface_b hz,
    B.hypersurface_shape hz] at he
  change ricci (slice h z.1) z.2 u v = ricci g z (space u) (space v) - -1 * electric n g z u v +
    -1 * (mean h (k n g) z * k n g z u v - square h (k n g) z u v) at he
  linarith only [he]

end NormalFoliation.Block
end Curvature
