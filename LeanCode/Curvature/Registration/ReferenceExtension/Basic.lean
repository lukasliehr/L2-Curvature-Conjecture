import Curvature.Registration.Reference.Basic
import Curvature.Measure.Coarea.Boundary
import Curvature.Bel.Extension

/-!
# An ambient terminal metric in four coordinates

Part 6, `st:registration:reference-extension`. Time is coordinate zero.
We use congruence of nearby symmetric forms to retain the Lorentz
signature. Positivity on the fixed time hyperplane is a separate open
condition, tested on its compact Euclidean unit sphere.
-/

open Filter Module Set Metric TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

open Scalar (Target)
open Sobolev (axis)
open Chart

/-- An open metric together with its entire common past side. Only
the strict negative part is required to satisfy the vacuum equation. -/
structure ReferenceExtension (Q E : Set Target) (G : Target → Form Target) where
  V : Opens Target
  B : Target → Form Target
  contains : Q ⊆ V
  domain : (V : Set Target) ∩ {y | y 0 ≤ 0} ⊆ E
  agrees : EqOn B G ((V : Set Target) ∩ {y | y 0 ≤ 0})
  metric : IsMetricOn B V
  time : ∀ y ∈ V, B y (axis 0) (axis 0) < 0
  space : ∀ y ∈ V, ∀ w : Target, w 0 = 0 → w ≠ 0 → 0 < B y w w
  frame : ∀ y ∈ V, ∃ b : Basis (Fin 4) ℝ Target, Observer.LorentzFrame (B y).toBilinForm b 0
  vacuum : ∀ y ∈ V, y 0 < 0 → ricci B y = 0

namespace ReferenceExtension

variable {B G : Target → Form Target} {x : Target}

theorem ricci_eq (he : B =ᶠ[𝓝 x] G) : ricci B x = ricci G x := by
  have hc : christoffel B =ᶠ[𝓝 x] christoffel G := by
    filter_upwards [eventually_eventually_nhds.mpr he] with y hy
    change B =ᶠ[𝓝 y] G at hy
    rw [christoffel,christoffel,hy.eq_of_nhds,hy.fderiv_eq]
  rw [ricci,ricci,ricciEnd,ricciEnd,curvatureOp,curvatureOp,hc.eq_of_nhds,hc.fderiv_eq]

private theorem space_near (hc : Continuous B)
    (hs : ∀ w : Target, w 0 = 0 → w ≠ 0 → 0 < B x w w) :
    ∀ᶠ y in 𝓝 x, ∀ w : Target, w 0 = 0 → w ≠ 0 → 0 < B y w w := by
  let S := sphere (0 : Target) 1 ∩ {w | w 0 = 0}
  have hk : IsCompact S := (isCompact_sphere _ _).inter_right
    (isClosed_eq (EuclideanSpace.proj 0 : Target →L[ℝ] ℝ).continuous continuous_const)
  let A := {z : Target × Target | 0 < B z.1 z.2 z.2}
  have ho : IsOpen A := isOpen_lt continuous_const
    (((hc.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd)
  have hi : {x} ×ˢ S ⊆ A := by
    rintro ⟨_,w⟩ ⟨rfl,hw,ht⟩
    exact hs w ht (by intro h; simp [h] at hw)
  obtain ⟨U,_,hu,_,hx,hS,h⟩ := generalized_tube_lemma isCompact_singleton hk ho hi
  filter_upwards [hu.mem_nhds (hx (mem_singleton x))] with y hy
  intro w ht hn
  have hw : ‖w‖⁻¹ • w ∈ S := by
    refine ⟨?_,by simp [ht]⟩
    rw [mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) hn
  have hp : 0 < B y (‖w‖⁻¹ • w) (‖w‖⁻¹ • w) := h (show (y,‖w‖⁻¹ • w) ∈ _ from ⟨hy,hS hw⟩)
  rw [map_smul (B y),smul_apply,map_smul,smul_eq_mul,smul_eq_mul] at hp
  have hr := inv_pos.mpr (norm_pos_iff.mpr hn)
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hp hr.le) hr.le

private theorem invertible {g : Form Target} {b : Basis (Fin 4) ℝ Target}
    (hb : Observer.LorentzFrame g.toBilinForm b 0) : g.IsInvertible := by
  apply Form.invertible_of_injective
  intro u v huv
  by_contra hn
  have hh := hb.ortho.pos (sub_ne_zero.mpr hn)
  rw [Observer.form_apply] at hh
  simp only [ContinuousLinearMap.toBilinForm_apply,map_sub g,huv,sub_self,zero_apply,mul_zero,
    add_zero,lt_self_iff_false] at hh

/-- Pointwise tests used to shrink the open set after gluing. -/
def Good (g : Form Target) : Prop :=
  g.IsInvertible ∧ g (axis 0) (axis 0) < 0 ∧
  (∀ w : Target, w 0 = 0 → w ≠ 0 → 0 < g w w) ∧
  ∃ b : Basis (Fin 4) ℝ Target, Observer.LorentzFrame g.toBilinForm b 0

theorem good_near (hc : Continuous B) (hs : ∀ y u v, B y u v = B y v u)
    {b : Basis (Fin 4) ℝ Target} (hb : Observer.LorentzFrame (B x).toBilinForm b 0)
    (ht : B x (axis 0) (axis 0) < 0)
    (hsp : ∀ w : Target, w 0 = 0 → w ≠ 0 → 0 < B x w w) :
    ∀ᶠ y in 𝓝 x, Good (B y) := by
  have h := hc.continuousAt.eventually (Form.eventually_congruent (invertible hb) (hs x))
  have htime : Continuous (fun y => B y (axis 0) (axis 0)) :=
    (hc.clm_apply continuous_const).clm_apply continuous_const
  filter_upwards [h,htime.continuousAt.eventually (gt_mem_nhds ht),space_near hc hsp]
    with y hy hty hsy
  obtain ⟨P,hP⟩ := hy.2 (hs y)
  refine ⟨hy.1,hty,hsy,b.map P.symm,fun i j => ?_⟩
  rw [ContinuousLinearMap.toBilinForm_apply,Basis.map_apply,Basis.map_apply,hP,
    P.apply_symm_apply,P.apply_symm_apply]
  exact hb i j

end ReferenceExtension
end Curvature.Registration
