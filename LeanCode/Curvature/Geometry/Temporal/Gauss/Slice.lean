import Curvature.Geometry.Temporal.Gauss.Coordinates

/-!
# Contracting the Gauss identity in the adapted coordinate system

For `st:fd010-1:normal-consequences`, the auxiliary coordinate vector
is the given normal along the slice. Its mixed derivative supplies the
ordinary derivative of the normal in the ambient chart. The ambient
Ricci term is retained in this identity.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Temporal.Gauss.Data
open Chart Hypersurface
open NormalFoliation (space time spaceL)

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f B : X → E} {g : E → Form E} {h : X → Form X} {U : Set X} {V : Set E}
    {x : X} (d : Data f B g h U V)

include d in
theorem mixed (hx : x ∈ U) (v : X) :
    fderiv ℝ (fderiv ℝ (extend f B)) (space x) (space v) (time X) = fderiv ℝ B x v := by
  have hd := ((d.smooth.fderiv_of_isOpen (d.spatial.isOpen.preimage continuous_snd)
    (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).contDiffAt ((d.spatial.isOpen.preimage continuous_snd).mem_nhds
      (show space x ∈ Prod.snd ⁻¹' U from hx))).differentiableAt (by simp)
  have he : (fun y => fderiv ℝ (extend f B) (space y) (time X)) =ᶠ[𝓝 x] B :=
    (d.spatial.isOpen.eventually_mem hx).mono fun _ hy => d.time_deriv hy
  rw [← he.fderiv_eq (𝕜 := ℝ)]
  exact DFunLike.congr_fun
    ((hasFDerivAt_eval hd.hasFDerivAt (time X)).comp x (spaceL X).hasFDerivAt).fderiv.symm v

variable [FiniteDimensional ℝ X] {W : Set (ℝ × X)}
    (Q : MetricPullbackOn (extend f B) (metric f B g) g W W V)

def slice : Slice X (ℝ × X) where
  U := U ∩ space ⁻¹' W
  V := W
  L := spaceL X
  g := metric f B g
  h := h
  N := fun _ => time X
  ε := -1
  sign := by norm_num
  codim := by rw [finrank_prod,finrank_self,add_comm]
  ambient := Q.source
  metric := d.spatial.mono
    (d.spatial.isOpen.inter (Q.source.isOpen.preimage (spaceL X).continuous)) inter_subset_left
  maps _ hz := hz.2
  injective := fun _ _ he => congrArg Prod.snd he
  positive _ hz := d.positive _ hz.1
  smooth := contDiffOn_const
  unit := by
    intro y hy
    rw [NormalFoliation.spaceL_apply,d.metric_zero hy.1,NormalLapse.diagonalBlock_apply]
    simp [time]
  normal := by
    intro y hy v
    rw [NormalFoliation.spaceL_apply,NormalFoliation.spaceL_apply,d.metric_zero hy.1,
      NormalLapse.diagonalBlock_apply]
    simp [time,space]
  induced := by
    intro y hy v w
    rw [NormalFoliation.spaceL_apply,d.metric_zero hy.1,NormalLapse.diagonalBlock_apply]
    simp [space]

variable [FiniteDimensional ℝ E]

theorem electric (hx : x ∈ U) (hw : space x ∈ W) (u v : X) :
    (d.slice Q).electric x u v =
      curvatureValue g (f x) (B x) (fderiv ℝ f x u) (B x) (fderiv ℝ f x v) := by
  change curvatureValue (metric f B g) (space x) (time X) (space u) (time X) (space v) = _
  rw [curvatureValue, Q.metric _ hw, Q.curvatureOp_map hw, d.space_deriv hx, d.space_deriv hx,
    d.time_deriv hx, extend_space]
  rfl

theorem second (hx : x ∈ U) (hw : space x ∈ W) (u v : X) :
    (d.slice Q).b x u v =
      -g (f x) (fderiv ℝ B x u + christoffel g (f x) (fderiv ℝ f x u) (B x))
        (fderiv ℝ f x v) := by
  rw [Slice.b_apply,Slice.normalD_apply,Slice.along]
  change -1 * metric f B g (space x) (fderiv ℝ (fun _ : X => time X) x u +
    christoffel (metric f B g) (space x) (space u) (time X)) (space v) = _
  rw [fderiv_fun_const,Pi.zero_apply,zero_apply,zero_add,neg_one_mul,Q.metric _ hw,Q.christoffel_map hw,
    d.mixed hx,d.space_deriv hx,d.space_deriv hx,d.time_deriv hx,extend_space]

include d in
theorem contracted (hx : x ∈ U) {k : Form X}
    (hk : ∀ u v, k u v =
      -g (f x) (fderiv ℝ B x u + christoffel g (f x) (fderiv ℝ f x u) (B x))
        (fderiv ℝ f x v)) (u v : X) :
    curvatureValue g (f x) (B x) (fderiv ℝ f x u) (B x) (fderiv ℝ f x v) =
      ricci h x u v - ricci g (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) +
      traceL ((h x).inverse.comp k) * k u v - k u ((h x).inverse (k v)) := by
  obtain ⟨W,hw,H⟩ := d.pullback hx
  have hb : (d.slice H).b x = k := ContinuousLinearMap.ext fun v =>
    ContinuousLinearMap.ext fun w => (d.second H hx hw v w).trans (hk v w).symm
  have hs := (d.slice H).signed_ricci (x := x) ⟨hx,hw⟩ u v
  rw [d.electric H hx hw,Slice.mean,Slice.shape,hb] at hs
  change ricci h x u v = ricci (metric f B g) (space x) (space u) (space v) -
    -1 * _ + -1 * (traceL ((h x).inverse.comp k) * k u v - k u ((h x).inverse (k v))) at hs
  rw [H.ricci_map hw,d.space_deriv hx,d.space_deriv hx,extend_space] at hs
  linarith only [hs]

end Curvature.Temporal.Gauss.Data
