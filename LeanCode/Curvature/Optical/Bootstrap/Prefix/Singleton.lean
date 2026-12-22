import Curvature.Optical.Bootstrap.Prefix.Jet

/-!
# The oriented singleton branch and its graph labels

No common open extension or off-cap field equations are required.
The overlap identities ensure the initial spatial metric and the
velocity used for the affine time extension are smooth everywhere.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap

open Sharp (X)
open Angular (Sphere Space)
open Angular.Frequency (Sign)
open Heat.Plane (Comparable)
open Chart (Form Lin)
open Tensor (ofBilinear oneFormEquiv)

structure Initial (K₀ : ℝ) (σ : Sign) (w₀ : Sphere) where
  one : 1 ≤ K₀
  localData : Space → Patch
  atZero : ∀ x : Space, (localData x).DataAt (0,x)
  overlap : ∀ a x : Space, (0,x) ∈ (localData a).D →
    JetEq 2 (localData a).n (localData x).n (0,x) ∧
    JetEq 2 (localData a).g (localData x).g (0,x) ∧
    JetEq 3 (localData a).U (localData x).U (0,x)
  o : Orientation ℝ Event (Fin 4)
  x : Labels ≃ₘ[ℝ] Space
  phase : ∀ y, (localData (x y)).U (0,x y) = y.1
  axes : Axes w₀
  graph : ∀ (z : ℝ) (y : X) i, ⟪x (z,y),axes.a i⟫ = y i
  metric : ∀ u v : Space,
    K₀⁻¹ * ‖v‖^2 ≤ (localData u).g (0,u) v v ∧ (localData u).g (0,u) v v ≤ K₀ * ‖v‖^2
  straight : Straight K₀ (fun u => (localData u).g (0,u)) x

namespace Initial

variable {K₀ : ℝ} {σ : Sign} {w₀ : Sphere} (B : Initial K₀ σ w₀)

def g (y : Space) := (B.localData y).g (0,y)
def velocity (y : Space) := (B.localData y).n (0,y) • (B.localData y).N (0,y)
def extension (q : ℝ × Labels) := B.x q.2 + q.1 • B.velocity (B.x q.2)
def phasePatch (x : Space) (p : Event) := σ.val * (B.localData x).U p

theorem smooth_x : ContDiff ℝ ∞ B.x := contMDiff_iff_contDiff.mp B.x.contMDiff

theorem smooth_g : ContDiff ℝ ∞ B.g := by
  rw [contDiff_iff_contDiffAt]
  intro y
  let i := fun x : Space => ((0:ℝ),x)
  have hi : ContDiffAt ℝ ∞ i y := contDiffAt_const.prodMk contDiffAt_id
  have hp := (B.localData y).isOpen.mem_nhds (B.atZero y).member
  refine (((B.localData y).metric.contDiffAt hp).comp y hi).congr_of_eventuallyEq ?_
  filter_upwards [hi.continuousAt.preimage_mem_nhds hp] with x hx using
    (B.overlap y x hx).2.1.value.symm

theorem smooth_velocity : ContDiff ℝ ∞ B.velocity := by
  rw [contDiff_iff_contDiffAt]
  intro y
  let i := fun x : Space => ((0:ℝ),x)
  have hi : ContDiffAt ℝ ∞ i y := contDiffAt_const.prodMk contDiffAt_id
  have hp := (B.localData y).isOpen.mem_nhds (B.atZero y).member
  refine (((B.atZero y).velocity_smooth).comp y hi).congr_of_eventuallyEq ?_
  filter_upwards [hi.continuousAt.preimage_mem_nhds hp] with x hx
  obtain ⟨hn,hg,hU⟩ := B.overlap y x hx
  dsimp only [velocity,Function.comp_apply,i,Patch.N,Patch.b,Patch.TU,NormalFoliation.grad,
    NormalFoliation.spatialD]
  rw [hn.value,hg.value,hU.first (by decide)]

theorem smooth_extension : ContDiff ℝ ∞ B.extension :=
  (B.smooth_x.comp contDiff_snd).add
    (contDiff_fst.smul (B.smooth_velocity.comp (B.smooth_x.comp contDiff_snd)))

theorem derivative (y : Labels) :
    HasDerivAt (fun t => (t,B.extension (t,y)))
      ((B.localData (B.x y)).n (0,B.x y) • (B.localData (B.x y)).L (0,B.x y)) 0 := by
  have hh : HasDerivAt (fun t => B.extension (t,y)) (B.velocity (B.x y)) 0 := by
    simpa [extension] using (((hasDerivAt_id' (0:ℝ)).smul_const (B.velocity (B.x y))).const_add (B.x y))
  have he : (B.localData (B.x y)).n (0,B.x y) • (B.localData (B.x y)).L (0,B.x y) =
      (1,B.velocity (B.x y)) := by
    ext1
    · simp [Patch.L,Patch.T,Patch.V,(B.atZero (B.x y)).positive_n.ne']
    · simp [Patch.L,Patch.T,Patch.V,velocity]
  rw [he]
  exact (hasDerivAt_id' (0:ℝ)).prodMk hh

theorem phase_derivative (y : Labels) :
    HasDerivAt (fun t => (B.localData (B.x y)).U (t,B.extension (t,y))) 0 0 := by
  let A := B.localData (B.x y)
  have h₀ : ((0:ℝ),B.extension (0,y)) = (0,B.x y) := by simp [extension]
  have hp : ((0:ℝ),B.extension (0,y)) ∈ A.D := h₀.symm ▸ (B.atZero _).member
  have hd := ((A.phase.contDiffAt (A.isOpen.mem_nhds hp)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt 0 (B.derivative y)
  rw [h₀,(B.atZero _).phase_tangent] at hd
  exact hd

variable (z : ℝ)
def face (y : X) := B.x (z,y)
def Z (y : X) := fderiv ℝ (B.face z) y

theorem face_smooth : ContDiff ℝ ∞ (B.face z) :=
  B.smooth_x.comp (contDiff_const.prodMk contDiff_id)

theorem Z_apply (y v : X) : B.Z z y v = fderiv ℝ B.x (z,y) (0,v) :=
  DFunLike.congr_fun ((((B.smooth_x.differentiable (by simp)) (z,y)).hasFDerivAt.comp y
    (hasFDerivAt_prodMk_right z y)).fderiv) v

def P : Comparable K₀ where
  one_le := B.one
  g y := (B.g (B.face z y)).bilinearComp (B.Z z y) (B.Z z y)
  smooth := by
    have hZ : ContDiff ℝ ∞ (B.Z z) := (B.face_smooth z).fderiv_right (by simp)
    let R := (ContinuousLinearMap.compL ℝ X Space ℝ).flip
    exact (R.contDiff.comp hZ).clm_comp ((B.smooth_g.comp (B.face_smooth z)).clm_comp hZ)
  symm y _ _ := (B.atZero (B.face z y)).symmetric _ _
  bounds y v := by
    have h := B.straight (z,y) (0,v)
    simp only [zero_pow (by decide : 2 ≠ (0:ℕ)),zero_add] at h
    change K₀⁻¹ * ‖v‖^2 ≤ B.g (B.face z y) (B.Z z y v) (B.Z z y v) ∧
      B.g (B.face z y) (B.Z z y v) (B.Z z y v) ≤ K₀ * ‖v‖^2
    rw [B.Z_apply]
    exact h

end Initial
end Curvature.Optical.Bootstrap
