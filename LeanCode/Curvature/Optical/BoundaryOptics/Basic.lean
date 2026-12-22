import Curvature.Optical.ClosedData.Extensions
import Curvature.Geometry.NullRiccati

/-!
# Boundary representatives for the positive-time eikonal equation

For `st:fd096-3:boundary-optics` the normal product is vacuum on the
open interval. No condition on the mean curvature is imposed. The
local extension calculus is the one for closed optical data, now
applied to the phase u with the increasing time sign.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Optical.BoundaryOptics

open NormalFoliation Coarea ClosedData

abbrev X := EuclideanSpace ℝ (Fin 3)
abbrev Z := ℝ × X
abbrev Interior (c : ℝ) := times 0 c × X
abbrev slab (c : ℝ) := cylinder 0 c X

variable {c : ℝ}

def diff (c : ℝ) (u : Z → ℝ) (z : Z) := fderivWithin ℝ u (slab c) z

def dx (c : ℝ) (u : Z → ℝ) (z : Z) := (diff c u z).comp (spaceL X)

def spatial (a : Data (E := X) (times 0 c) X) (z : Z) : Chart.Form X :=
  a.h z.1 z.2

def grad (a : Data (E := X) (times 0 c) X) (u : Z → ℝ) (z : Z) :=
  (spatial a z).inverse (dx c u z)

/-- The three local extension hypotheses are in Cartesian labels.
The normal product supplies its own time orientation. -/
structure Input (c : ℝ) where
  pos : 0 < c
  a : Data (E := X) (times 0 c) X
  vacuum : a.smooth.Vacuum
  positive : ∀ z ∈ slab c, 0 < a.n z
  metric : ∀ t ∈ Icc 0 c, IsRiemannian 𝓘(ℝ,X) (a.h t)
  n_ext : ∀ z ∈ slab c, ExtendsAt ∞ (slab c) z a.n
  h_ext : ∀ z ∈ slab c, ExtendsAt ∞ (slab c) z (spatial a)
  u : Z → ℝ
  u_ext : ∀ z ∈ slab c, ExtendsAt ∞ (slab c) z u
  eikonal : ∀ z ∈ slab c, (a.n z)⁻¹ * derivWithin (fun t => u (t,z.2)) (Icc 0 c) z.1 =
    √(spatial a z (grad a u z) (grad a u z))

namespace Input

variable (d : Input c) {z : Z}

def Tu (z : Z) := (d.a.n z)⁻¹ * diff c d.u z (time X)
def b (z : Z) := (d.Tu z)⁻¹
def N (z : Z) := (-d.b z) • grad d.a d.u z
def T (z : Z) := NormalFoliation.normal d.a.n z
def L (z : Z) := d.T z + space (d.N z)
def B (z : Z) := d.T z - space (d.N z)

def regular (z : Z) : Prop := dx c d.u z ≠ 0

theorem du_ext (hz : z ∈ slab c) : ExtendsAt ∞ (slab c) z (diff c d.u) :=
  (d.u_ext z hz).derivative (unique d.pos)

theorem dx_ext (hz : z ∈ slab c) : ExtendsAt ∞ (slab c) z (dx c d.u) :=
  (d.du_ext hz).smooth_comp (u := fun f : Z →L[ℝ] ℝ => f.comp (spaceL X)) hz
    (contDiff_id.clm_comp contDiff_const)

theorem slice_eq (hz : z ∈ slab c) :
    fderiv ℝ (slice d.u z.1) z.2 = dx c d.u z :=
  (slice_fderiv (z := z) hz.1
    (((d.u_ext z hz).regular hz).differentiableWithinAt (by simp))).fderiv

theorem inv (hz : z ∈ slab c) : (spatial d.a z).IsInvertible :=
  (d.metric z.1 hz.1).invertible z.2

theorem grad_ext (hz : z ∈ slab c) : ExtendsAt ∞ (slab c) z (grad d.a d.u) :=
  ((d.h_ext z hz).inverse hz (d.inv hz)).clm_apply (d.dx_ext hz) hz

theorem grad_pair (hz : z ∈ slab c) (v : X) :
    spatial d.a z (grad d.a d.u z) v = dx c d.u z v := by
  rw [grad, (d.inv hz).self_apply_inverse]

theorem time_eq (hz : z ∈ slab c) :
    d.Tu z = (d.a.n z)⁻¹ * derivWithin (fun t => d.u (t,z.2)) (Icc 0 c) z.1 := by
  rw [(time_derivative (z := z)
    (((d.u_ext z hz).regular hz).differentiableWithinAt (by simp))).derivWithin
      (uniqueDiffOn_Icc d.pos _ hz.1)]
  rfl

theorem length (hz : z ∈ slab c) :
    d.Tu z = √(spatial d.a z (grad d.a d.u z) (grad d.a d.u z)) :=
  (d.time_eq hz).trans (d.eikonal z hz)

theorem Tu_pos (hz : z ∈ slab c) (hr : d.regular z) : 0 < d.Tu z := by
  rw [d.length hz, Real.sqrt_pos]
  apply (d.metric z.1 hz.1).positive
  intro h
  change grad d.a d.u z = (0 : X) at h
  apply hr
  ext v
  rw [← d.grad_pair hz v, h, map_zero, zero_apply]

theorem b_eq (hz : z ∈ slab c) : d.b z =
    (√(spatial d.a z (grad d.a d.u z) (grad d.a d.u z)))⁻¹ := by
  rw [b, d.length hz]

theorem b_ext (hz : z ∈ slab c) (hr : d.regular z) : ExtendsAt ∞ (slab c) z d.b := by
  have hn := (d.n_ext z hz).inv hz (d.positive z hz).ne'
  have ht : ExtendsAt ∞ (slab c) z d.Tu :=
    (hn.pair (d.du_ext hz)).smooth_comp (u := fun p : ℝ × (Z →L[ℝ] ℝ) => p.1 * p.2 (time X)) hz
      (contDiff_fst.mul (contDiff_snd.clm_apply contDiff_const))
  exact ht.inv hz (d.Tu_pos hz hr).ne'

theorem N_ext (hz : z ∈ slab c) (hr : d.regular z) : ExtendsAt ∞ (slab c) z d.N :=
  ((d.b_ext hz hr).pair (d.grad_ext hz)).smooth_comp (u := fun p : ℝ × X => -p.1 • p.2) hz
    (contDiff_fst.neg.smul contDiff_snd)

theorem N_unit (hz : z ∈ slab c) (hr : d.regular z) :
    spatial d.a z (d.N z) (d.N z) = 1 := by
  have hp := d.Tu_pos hz hr
  have hs : spatial d.a z (grad d.a d.u z) (grad d.a d.u z) = d.Tu z ^ 2 := by
    rw [d.length hz] at hp ⊢
    exact (Real.sq_sqrt (Real.sqrt_pos.mp hp).le).symm
  rw [N, map_smul (spatial d.a z), smul_apply, map_smul, smul_eq_mul, smul_eq_mul, hs, b]
  field_simp

theorem regular_near (hz : z ∈ slab c) (hr : d.regular z) :
    ∀ᶠ y in 𝓝[slab c] z, d.regular y :=
  (((d.dx_ext hz).regular hz).continuousWithinAt).eventually (isOpen_ne.mem_nhds hr)

end Input
end Curvature.Optical.BoundaryOptics
