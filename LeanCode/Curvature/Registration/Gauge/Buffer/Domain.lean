import Curvature.Registration.GaugeUniqueness.Basic

/-!
# Uniform neighbourhoods of a compact cap

For `st:registration:gauge-uniqueness`, a compact spatial ball admits a
slightly larger cylinder in every open neighbourhood. A strict increase
of the causal speed bound leaves all faster unit directions spacelike
on a common neighbourhood of the cap.
-/

open Filter Module Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Registration.Gauge
open Einstein
open Sobolev (axis Domain)

variable {b r C c : ℝ} {O : Set X}

theorem cylinder_buffer (hr : 0 < r) (ho : IsOpen O) (hs : cap b r ⊆ O) :
    ∃ T R : ℝ, 0 < T ∧ r < R ∧
      ∀ t ∈ Icc (b-T) (b+T), ∀ y ∈ closedBall 0 R, point t y ∈ O := by
  have he : {b} ×ˢ closedBall (0 : Domain 3) r ⊆ spacetime ⁻¹' O := by
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    change t = b at ht
    subst t
    exact hs (cap_point.mpr hy)
  obtain ⟨U,V,hu,hv,hm,hn,hi⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) (ho.preimage spacetime.continuous) he
  obtain ⟨T,ht,ht'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hu.mem_nhds (hm (mem_singleton b)))
  obtain ⟨ε,hε,hε'⟩ := (isCompact_closedBall _ _).exists_thickening_subset_open hv hn
  rw [thickening_closedBall hε hr.le] at hε'
  refine ⟨T,r+ε/2,ht,by linarith,?_⟩
  intro t h y hy
  have htU : t ∈ U := ht' (by
    rw [mem_closedBall,Real.dist_eq,abs_le]
    constructor <;> linarith [h.1,h.2])
  have hyV : y ∈ V := hε' (closedBall_subset_ball (by linarith) hy)
  exact hi (show (t,y) ∈ U ×ˢ V from ⟨htU,hyV⟩)

private theorem fast_unit_positive {z : Chart.Form X} (hCc : C < c)
    (hv : ∀ v : X, z v v ≤ 0 → ‖spacePart v‖ ≤ C * |v 0|) {v : X}
    (hu : v ∈ sphere (0:X) 1) (hf : c * |v 0| ≤ ‖spacePart v‖) : 0 < z v v := by
  by_contra! hn
  have hh := hv v hn
  have h₀ : v 0 = 0 := by
    by_contra hne
    exact (mul_lt_mul_of_pos_right hCc (abs_pos.mpr hne)).not_ge (hf.trans hh)
  rw [h₀,abs_zero,mul_zero] at hh
  have hs := norm_le_zero_iff.mp hh
  have he : v = 0 := by
    rw [← point_spacePart v,h₀,hs]
    exact spacetime.map_zero
  exact ne_zero_of_mem_unit_sphere ⟨v,hu⟩ he

theorem speed_buffer {g : Field} (_hr : 0 < r) (_hC : 0 < C) (hCc : C < c)
    (ho : IsOpen O) (hs : cap 0 r ⊆ O) (hg : ContDiffOn ℝ ∞ g O)
    (hv : ∀ x ∈ cap 0 r, ∀ v : X, metric g x v v ≤ 0 → ‖spacePart v‖ ≤ C * |v 0|) :
    ∃ W, IsOpen W ∧ cap 0 r ⊆ W ∧ ∀ x ∈ W, ∀ u : Domain 3,
      metric g x (point 1 u) (point 1 u) ≤ 0 → ‖u‖ ≤ c := by
  let S := sphere (0:X) 1 ∩ {v : X | c * |v 0| ≤ ‖spacePart v‖}
  have ht : Continuous (fun v : X => v 0) := (EuclideanSpace.proj 0 : X →L[ℝ] ℝ).continuous
  have hx : Continuous spacePart := (spacetime.symm.continuous.snd : Continuous
    (fun v => (spacetime.symm v).2))
  have hk : IsCompact S := (isCompact_sphere _ _).inter_right
    (isClosed_le (continuous_const.mul ht.abs) hx.norm)
  let A := O ×ˢ (univ : Set X)
  let Q := fun p : X × X => metric g p.1 p.2 p.2
  have hq : ContinuousOn Q A :=
    (((metric_smooth hg).continuousOn.comp continuous_fst.continuousOn
      (fun _ hp => hp.1)).clm_apply continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn
  have he : cap 0 r ×ˢ S ⊆ A ∩ Q ⁻¹' Ioi 0 := fun p hp =>
    ⟨⟨hs hp.1,mem_univ _⟩,fast_unit_positive hCc (hv _ hp.1) hp.2.1 hp.2.2⟩
  obtain ⟨W,V,hw,_,hw',hv',h⟩ := generalized_tube_lemma (cap_compact 0 r) hk
    (hq.isOpen_inter_preimage (ho.prod isOpen_univ) isOpen_Ioi) he
  refine ⟨W,hw,hw',?_⟩
  intro x hxW u hneg
  by_contra! hfast
  let v := point 1 u
  have hn : v ≠ 0 := by
    intro he
    have hh := congrArg (fun w : X => w 0) he
    exact one_ne_zero hh
  let d := ‖v‖⁻¹
  have hd : 0 < d := inv_pos.mpr (norm_pos_iff.mpr hn)
  have hu : d • v ∈ S := by
    refine ⟨?_,?_⟩
    · rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
      exact inv_mul_cancel₀ (norm_pos_iff.mpr hn).ne'
    · change c * |d * (1:ℝ)| ≤ ‖d • spacePart (point 1 u)‖
      rw [mul_one,abs_of_pos hd,spacePart_point,norm_smul,Real.norm_eq_abs,abs_of_pos hd,mul_comm c]
      exact mul_le_mul_of_nonneg_left hfast.le hd.le
  have hp : 0 < metric g x (d • v) (d • v) :=
    (h (show (x,d • v) ∈ W ×ˢ V from ⟨hxW,hv' hu⟩)).2
  rw [map_smul (metric g x),smul_apply,map_smul,smul_eq_mul,smul_eq_mul] at hp
  exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos hd.le (mul_nonpos_of_nonneg_of_nonpos hd.le hneg))

end Curvature.Registration.Gauge
