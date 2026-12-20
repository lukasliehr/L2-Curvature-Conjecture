import Curvature.Geometry.VectorFields
import Curvature.Calculus.ParameterODE.Rescale
import Curvature.Harmonic.Chart

/-!
# Smooth parallel frames by radial transport

For `st:fd019-2:chart-lengths`, solve a linear system along each ray.
Rescaling time identifies its values with a single smooth field on
the open coordinate domain. Commuting the radial field with a constant
direction recovers the full parallel equation by ODE uniqueness.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Harmonic.Flatten
open Chart ParameterODE

variable {U : Set X} {c x : X} {t : ℝ} {Γ : X → Lin X (Lin X X)}
    {g : X → Lin X (Lin X ℝ)}

/-- The ray in the original coordinates, with base point c. -/
private def ray (c x : X) (t : ℝ) : X := t • (x-c) + c

private theorem ray_mem (hU : Convex ℝ U) (hc : c ∈ U) (hx : x ∈ U)
    (ht : t ∈ Icc (0:ℝ) 1) : ray c x t ∈ U := by
  rw [ray, ← AffineMap.lineMap_apply_module']
  exact hU.lineMap_mem hc hx ht

private theorem ray_deriv (c x : X) (t : ℝ) : HasDerivAt (ray c x) (x-c) t := by
  simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (x-c)).add_const c

private theorem ray_one (c x : X) : ray c x 1 = x := by simp [ray]

private def coefficient (Γ : X → Lin X (Lin X X)) (c x : X) (t : ℝ) : Lin X X :=
  -Γ (ray c x t) (x-c)

private theorem coefficient_smooth (hU : Convex ℝ U) (hc : c ∈ U) (hΓ : ContDiffOn ℝ ∞ Γ U) :
    ContDiffOn ℝ ∞ (fun z : ℝ × X => coefficient Γ c z.2 z.1) (Icc 0 1 ×ˢ U) := by
  have hr : ContDiff ℝ ∞ (fun z : ℝ × X => ray c z.2 z.1) := by unfold ray; fun_prop
  have hm : MapsTo (fun z : ℝ × X => ray c z.2 z.1) (Icc 0 1 ×ˢ U) U :=
    fun z hz => ray_mem hU hc hz.2 hz.1
  exact ((hΓ.comp hr.contDiffOn hm).clm_apply (contDiffOn_snd.sub contDiffOn_const)).neg

private theorem coefficient_continuous (hU : Convex ℝ U) (hc : c ∈ U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (hx : x ∈ U) :
    ContinuousOn (coefficient Γ c x) (Icc 0 1) :=
  time_continuous (coefficient_smooth hU hc hΓ).continuousOn hx

private def transport (Γ : X → Lin X (Lin X X)) (c v x : X) : X :=
  solve (zero_le_one : (0:ℝ) ≤ 1) (coefficient Γ c x) v 1

private theorem transport_smooth (hU : Convex ℝ U) (ho : IsOpen U) (hc : c ∈ U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (v : X) : ContDiffOn ℝ ∞ (transport Γ c v) U := by
  have hs := solve_smooth zero_lt_one ho (coefficient_smooth hU hc hΓ) v
  exact hs.comp (f := fun y => ((1:ℝ),y)) (contDiffOn_const.prodMk contDiffOn_id)
    (fun _ hy => ⟨right_mem_Icc.mpr zero_le_one,hy⟩)

/-- The solution up to an intermediate time has the same endpoint
as the solution on the whole interval for the shorter ray. -/
private theorem transport_ray (hU : Convex ℝ U) (hc : c ∈ U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (hx : x ∈ U) (v : X) :
    EqOn (transport Γ c v ∘ ray c x)
      (solve zero_le_one (coefficient Γ c x) v) (Icc 0 1) := by
  intro t ht
  have he : coefficient Γ c (ray c x t) = scaled 0 t (coefficient Γ c x) := by
    funext s
    simp only [coefficient, scaled, stretch, sub_zero, zero_add, ray,
      add_sub_cancel_right, smul_smul, map_smul, smul_neg]
  rw [rescale zero_le_one (coefficient_continuous hU hc hΓ hx) v ht,
    Function.comp_apply, transport, he]

private theorem transport_center (hU : Convex ℝ U) (hc : c ∈ U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (v : X) : transport Γ c v c = v := by
  simpa only [Function.comp_apply, ray, zero_smul, zero_add, solve_initial] using
    transport_ray hU hc hΓ hc v (left_mem_Icc.mpr zero_le_one)

private theorem transport_radial (hU : Convex ℝ U) (ho : IsOpen U) (hc : c ∈ U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (v : X) (hx : x ∈ U) :
    vectorDeriv Γ (fun y => y-c) (transport Γ c v) x = 0 := by
  have h₁ : (1:ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have he := transport_ray hU hc hΓ hx v
  have hd := (solve_derivative zero_le_one (coefficient_continuous hU hc hΓ hx) v 1 h₁).congr
    (fun t ht => he ht) (he h₁)
  have hy := ray_mem hU hc hx h₁
  have hf := ((transport_smooth hU ho hc hΓ v).contDiffAt (ho.mem_nhds hy)).differentiableAt
    (by simp)
  have ht := hf.hasFDerivAt.comp_hasDerivWithinAt 1
    ((ray_deriv c x 1).hasDerivWithinAt (s := Icc 0 1))
  have hu := uniqueDiffOn_Icc (zero_lt_one : (0:ℝ) < 1) _ h₁
  have ha := (ht.derivWithin hu).symm.trans (hd.derivWithin hu)
  rw [← he h₁, Function.comp_apply, coefficient, ray_one, neg_apply] at ha
  exact eq_neg_iff_add_eq_zero.mp ha

/-- For a radially parallel field V and a constant v, flatness implies
∇_rad (∇_v V) + ∇_v V = 0. The last term comes from [rad, v] = −v. -/
private theorem radial_commutator (ho : IsOpen U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (hflat : ∀ y ∈ U, ∀ u v w, curvatureOp Γ y u v w = 0)
    {V : X → X} (hV : ContDiffOn ℝ ∞ V U)
    (hpar : ∀ y ∈ U, vectorDeriv Γ (fun z => z-c) V y = 0) (v : X) (hx : x ∈ U) :
    vectorDeriv Γ (fun y => y-c) (vectorDeriv Γ (fun _ => v) V) x +
      vectorDeriv Γ (fun _ => v) V x = 0 := by
  let ρ := fun y : X => y-c
  let W := fun _ : X => v
  have hn := ho.mem_nhds hx
  have hdρ : DifferentiableAt ℝ ρ x := differentiableAt_id.sub_const _
  have hdΓ := (hΓ.contDiffAt hn).differentiableAt (by simp)
  have he := curvatureOp_eq_commutator hdΓ hdρ (differentiableAt_const v)
    ((hV.contDiffAt hn).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
  have hz : vectorDeriv Γ ρ V =ᶠ[𝓝 x] fun _ => 0 :=
    mem_of_superset hn fun y hy => hpar y hy
  have hz' : vectorDeriv Γ W (vectorDeriv Γ ρ V) x = 0 := by
    rw [vectorDeriv, hz.fderiv_eq, hz.eq_of_nhds]
    simp
  have hb : VectorField.lieBracket ℝ ρ W x = -v := by
    have hr : fderiv ℝ ρ x = ContinuousLinearMap.id ℝ X :=
      (fderiv_sub_const (f := id) c).trans fderiv_id
    simp [VectorField.lieBracket, hr, W]
  have hb' : vectorDeriv Γ (VectorField.lieBracket ℝ ρ W) V x =
      -vectorDeriv Γ W V x := by
    rw [vectorDeriv, hb, vectorDeriv]
    simp only [map_neg,neg_apply,W]
    abel
  rw [hflat x hx,hz',hb',sub_zero,sub_neg_eq_add] at he
  exact he.symm

/-- The factor t removes the singular coefficient from the radial
equation. The product at t = 0 is zero without a division by t. -/
private theorem radial_zero (hU : Convex ℝ U) (ho : IsOpen U) (hc : c ∈ U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) {Z : X → X} (hZ : ContDiffOn ℝ ∞ Z U)
    (hz : ∀ y ∈ U, vectorDeriv Γ (fun z => z-c) Z y + Z y = 0)
    (hx : x ∈ U) : Z x = 0 := by
  let w := fun t : ℝ => t • Z (ray c x t)
  have hi : w 0 = 0 := by simp [w]
  have hd (t) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt w (coefficient Γ c x t (w t)) (Icc 0 1) t := by
    have hy := ray_mem hU hc hx ht
    have hdz := (hZ.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)
    have hd := (hasDerivAt_id' t).smul (hdz.hasFDerivAt.comp_hasDerivAt t (ray_deriv c x t))
    have he := hz _ hy
    rw [vectorDeriv, show ray c x t - c = t • (x-c) from add_sub_cancel_right _ _,
      map_smul, map_smul, smul_apply] at he
    have he' : coefficient Γ c x t (w t) =
        t • fderiv ℝ Z (ray c x t) (x-c) + (1:ℝ) • Z (ray c x t) := by
      rw [coefficient, neg_apply, show w t = _ from rfl, map_smul, one_smul]
      rw [add_right_comm] at he
      exact (eq_neg_iff_add_eq_zero.mpr he).symm
    rw [he']
    exact hd.hasDerivWithinAt
  have hA := coefficient_continuous hU hc hΓ hx
  have hz' (t) (_ : t ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun _ => (0:X)) (coefficient Γ c x t 0) (Icc 0 1) t := by
    rw [map_zero]
    exact (hasDerivAt_const _ _).hasDerivWithinAt
  have hu := (solve_unique zero_le_one hA hi hd).trans
    (solve_unique zero_le_one hA (u := fun _ => (0:X)) rfl hz').symm
  simpa only [w,one_smul,ray_one] using hu (right_mem_Icc.mpr zero_le_one)

/-- Every initial vector gives a smooth parallel field on a convex
open coordinate domain with smooth flat connection coefficients. -/
theorem parallel_field_on (hU : Convex ℝ U) (ho : IsOpen U) (hc : c ∈ U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (hflat : ∀ x ∈ U, ∀ u v w, curvatureOp Γ x u v w = 0)
    (e : X) :
    ∃ V : X → X, ContDiffOn ℝ ∞ V U ∧ V c = e ∧
      ∀ x ∈ U, ∀ v, fderiv ℝ V x v + Γ x v (V x) = 0 := by
  have hs := transport_smooth hU ho hc hΓ e
  refine ⟨transport Γ c e,hs,transport_center hU hc hΓ e,fun x hx v => ?_⟩
  have hw (y) (hy : y ∈ U) := transport_radial hU ho hc hΓ e hy
  exact radial_zero (Z := vectorDeriv Γ (fun _ => v) (transport Γ c e)) hU ho hc hΓ
    (contDiffOn_vectorDeriv ho hΓ (contDiffOn_const (c := v)) hs)
    (fun _ hy => radial_commutator ho hΓ hflat hs hw v hy) hx

/-- On the original domain, with the original Christoffel coefficients,
radial transport of the specified orthonormal frame is parallel in every
direction. Metric compatibility keeps all nine pairings constant. -/
theorem parallel_frame_on (hU : Convex ℝ U) (hc : c ∈ U) (hg : IsMetricOn g U)
    (hflat : ∀ x ∈ U, ∀ u v w, curvatureOp (christoffel g) x u v w = 0)
    (e : Fin 3 → X) (he : ∀ i j, g c (e i) (e j) = if i = j then 1 else 0) :
    ∃ E : Fin 3 → X → X, (∀ i, ContDiffOn ℝ ∞ (E i) U) ∧ (∀ i, E i c = e i) ∧
      (∀ x ∈ U, ∀ i v, fderiv ℝ (E i) x v + christoffel g x v (E i x) = 0) ∧
      (∀ x ∈ U, ∀ i j, g x (E i x) (E j x) = if i = j then 1 else 0) := by
  choose E hs hinit hp using fun i =>
    parallel_field_on hU hg.isOpen hc hg.smooth_christoffel hflat (e i)
  refine ⟨E,hs,hinit,fun x hx i => hp i x hx,fun x hx i j => ?_⟩
  have h := (hg.smooth.clm_apply (hs i)).clm_apply (hs j)
  have heq : EqOn (fderiv ℝ (fun y => g y (E i y) (E j y))) 0 U := by
    intro y hy
    apply ContinuousLinearMap.ext
    intro v
    have d (k) := ((hs k).contDiffAt (hg.isOpen.mem_nhds hy)).differentiableAt (by simp)
    rw [hg.vector_compatible hy v (d i) (d j),hp i y hy v,hp j y hy v]
    simp
  have ha := hg.isOpen.is_const_of_fderiv_eq_zero hU.isPreconnected
    (h.differentiableOn (by simp)) heq hx hc
  exact ha.trans (by rw [hinit, hinit, he])

theorem parallel_frame {r : ℝ} (hr : 0 < r) (hg : IsMetricOn g (ball c r))
    (hflat : ∀ x ∈ ball c r, ∀ u v w, curvatureOp (christoffel g) x u v w = 0)
    (e : Fin 3 → X) (he : ∀ i j, g c (e i) (e j) = if i = j then 1 else 0) :
    ∃ E : Fin 3 → X → X, (∀ i, ContDiffOn ℝ ∞ (E i) (ball c r)) ∧ (∀ i, E i c = e i) ∧
      (∀ x ∈ ball c r, ∀ i v, fderiv ℝ (E i) x v + christoffel g x v (E i x) = 0) ∧
      (∀ x ∈ ball c r, ∀ i j, g x (E i x) (E j x) = if i = j then 1 else 0) :=
  parallel_frame_on (convex_ball _ _) (mem_ball_self hr) hg hflat e he

end Curvature.Harmonic.Flatten
