import Curvature.Optical.SectionCurl.Commutator.Calculus

/-!
# The time and section connections in fixed coordinates

Lemma 72.4 (`st:alignment:commutator`). The time form is half
the actual metric derivative on the prescribed interval. Raising
its first slot gives the matrix on coordinate vectors. The
Christoffel symbols use only the spatial derivative.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.SectionCurl.Commutator

open Sharp (X)
open Chart (Lin Form)

local notation "R" => 𝓘(ℝ,X)

structure Metric (J : Time.Domain) (γ : Base → Form X) : Prop where
  smooth : ContDiffOn ℝ ∞ γ (strip J)
  positive : ∀ t ∈ J.carrier, IsRiemannian R (fun y => γ (t,y))

def K (J : Time.Domain) (γ : Base → Form X) (z : Base) : Form X :=
  (1/2:ℝ) • D J T γ z

def A (J : Time.Domain) (γ : Base → Form X) (z : Base) : Lin X X :=
  (γ z).inverse.comp (K J γ z)

def Γ (γ : Base → Form X) (z : Base) := Chart.christoffel (slice γ z.1) z.2

def B (J : Time.Domain) (γ : Base → Form X) := D J T (Γ γ)

variable {J : Time.Domain} {γ : Base → Form X} {z : Base}

theorem D_metric (J : Time.Domain) (γ : Base → Form X) (z : Base) :
    D J T γ z = (2:ℝ) • K J γ z := by
  rw [K,smul_smul]
  norm_num

theorem D_metric_apply (J : Time.Domain) (γ : Base → Form X) (z : Base) (u v : X) :
    D J T γ z u v = 2 * K J γ z u v := by
  rw [D_metric,smul_apply,smul_apply,smul_eq_mul]

theorem smooth_spatial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Base → F} (hf : ContDiffOn ℝ ∞ f (strip J)) :
    ContDiffOn ℝ ∞ (fun z : Base => fderiv ℝ (slice f z.1) z.2) (strip J) := by
  let L : X →L[ℝ] Base := ContinuousLinearMap.inr ℝ ℝ X
  refine ((hf.fderivWithin (unique J) (m := ∞) (by simp)).clm_comp
    (contDiffOn_const (c := L))).congr ?_
  intro z hz
  exact ContinuousLinearMap.ext fun v => (D_space hf hz v).symm

namespace Metric
variable (h : Metric J γ)
include h

theorem chart {t : ℝ} (ht : t ∈ J.carrier) : Chart.IsMetricOn (slice γ t) univ := by
  have hh := (h.positive t ht).toSmoothMetric.chart_metric
    (chart_mem_maximalAtlas (I := R) (n := ∞) (0:X))
  have he : Atlas.coefficients (chartAt X (0:X)) (fun y => γ (t,y)) = slice γ t :=
    Temporal.Interior.coefficients_refl _
  rw [he] at hh
  exact hh

theorem symm (hz : z ∈ strip J) (u v : X) : γ z u v = γ z v u :=
  (h.chart hz.1).symm _ (mem_univ z.2) u v

theorem invertible (hz : z ∈ strip J) : (γ z).IsInvertible :=
  (h.chart hz.1).invertible _ (mem_univ z.2)

theorem K_smooth : ContDiffOn ℝ ∞ (K J γ) (strip J) :=
  (D_smooth T h.smooth).const_smul _

theorem K_symm (hz : z ∈ strip J) (u v : X) : K J γ z u v = K J γ z v u := by
  have he : EqOn (fun y => γ y u v) (fun y => γ y v u) (strip J) := fun _ hy => h.symm hy _ _
  have hh := D_congr T hz he
  rw [D_eval₂ T hz h.smooth,D_eval₂ T hz h.smooth] at hh
  rw [K,smul_apply,smul_apply,smul_apply,smul_apply,hh]

theorem A_smooth : ContDiffOn ℝ ∞ (A J γ) (strip J) := by
  have hi : ContDiffOn ℝ ∞ (fun y => (γ y).inverse) (strip J) :=
    fun z hz => (h.invertible hz).contDiffAt_map_inverse.comp_contDiffWithinAt z (h.smooth z hz)
  exact hi.clm_comp h.K_smooth

theorem A_pair (hz : z ∈ strip J) (u v : X) : γ z (A J γ z u) v = K J γ z u v := by
  rw [A,ContinuousLinearMap.comp_apply,(h.invertible hz).self_apply_inverse]

theorem A_pair_right (hz : z ∈ strip J) (u v : X) : γ z u (A J γ z v) = K J γ z u v := by
  rw [h.symm hz,h.A_pair hz,h.K_symm hz]

theorem compatible_time (hz : z ∈ strip J) (u v : X) :
    D J T γ z u v = γ z (A J γ z u) v + γ z u (A J γ z v) := by
  rw [h.A_pair hz,h.A_pair_right hz,D_metric_apply,two_mul]

theorem compatible_space (hz : z ∈ strip J) (u v w : X) :
    D J (Z u) γ z v w = γ z (Γ γ z u v) w + γ z v (Γ γ z u w) := by
  rw [D_space h.smooth hz]
  exact (h.chart hz.1).compatible (mem_univ _) u v w

theorem Γ_symm (hz : z ∈ strip J) (u v : X) : Γ γ z u v = Γ γ z v u :=
  (h.chart hz.1).christoffel_symm (mem_univ _) u v

theorem Γ_smooth : ContDiffOn ℝ ∞ (Γ γ) (strip J) := by
  have hd := smooth_spatial h.smooth
  let L' : Lin (Lin X (Form X)) (Lin X (Form X)) :=
    (ContinuousLinearMap.flipₗᵢ ℝ X X (Lin X ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hf := L'.contDiff.comp_contDiffOn hd
  let L : Lin (Form X) (Form X) :=
    (ContinuousLinearMap.flipₗᵢ ℝ X X ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hL : ContDiffOn ℝ ∞ (fun _ : Base => L) (strip J) := contDiffOn_const
  have hk : ContDiffOn ℝ ∞
      (fun z : Base => Chart.koszul (fderiv ℝ (slice γ z.1) z.2)) (strip J) :=
    ((hd.add hf).sub (hL.clm_comp hf)).const_smul (1/2:ℝ)
  have hi : ContDiffOn ℝ ∞ (fun y => (γ y).inverse) (strip J) :=
    fun z hz => (h.invertible hz).contDiffAt_map_inverse.comp_contDiffWithinAt z (h.smooth z hz)
  exact ((ContinuousLinearMap.compL ℝ X (Lin X ℝ) X).contDiff.comp_contDiffOn hi).clm_comp hk

theorem B_symm (hz : z ∈ strip J) (u v : X) : B J γ z u v = B J γ z v u := by
  have he : EqOn (fun y => Γ γ y u v) (fun y => Γ γ y v u) (strip J) :=
    fun _ hy => h.Γ_symm hy _ _
  have hh := D_congr T hz he
  rw [D_eval₂ T hz h.Γ_smooth,D_eval₂ T hz h.Γ_smooth] at hh
  exact hh

end Metric
end Curvature.Optical.SectionCurl.Commutator
