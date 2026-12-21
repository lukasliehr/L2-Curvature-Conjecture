import Curvature.Einstein.ConeSpeed.Speed

/-!
# Cone speed for the symmetric reduction

Lemma `st:einstein-b:cone-speed`. Maximize the sharp directional
bound on the compact product of the region and the unit sphere.
An extremal null velocity for a maximizing direction then realizes
the same number as its Euclidean length. This proves attainment of
the original maximum over null velocities without a compactness
assumption on the variable family of ellipsoids.
-/

open Filter Matrix Module Set Metric
open scoped Matrix.Norms.L2Operator Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein

namespace ConeSpeed

variable (K : Region)

theorem directional_continuous :
    ContinuousOn (fun p : Sym 4 × SpatialVector => directional p.1 p.2)
      (K.carrier ×ˢ sphere (0 : SpatialVector) 1) := by
  let D := K.carrier ×ˢ sphere (0 : SpatialVector) 1
  have he (i j : Fin 4) : ContinuousOn (fun p : Sym 4 × SpatialVector => p.1.val⁻¹ i j) D :=
    (continuous_id.matrix_elem i j).comp_continuousOn
      (inverse_smooth.continuousOn.comp continuous_fst.continuousOn
        (fun _ hp => K.regular_subset hp.1))
  have hv (i : Fin 3) : ContinuousOn (fun p : Sym 4 × SpatialVector => p.2 i) D :=
    ((EuclideanSpace.proj i).continuous.comp continuous_snd).continuousOn
  have ha : ContinuousOn (fun p => a p.1) D := (he 0 0).neg
  have hn : ∀ p ∈ D, a p.1 ≠ 0 := fun _ hp => (a_pos (K.subset hp.1)).ne'
  have hb : ContinuousOn (fun p => b p.1 ⬝ᵥ p.2.ofLp) D :=
    continuousOn_finsetSum Finset.univ fun i _ => (he 0 i.succ).mul (hv i)
  have hc : ContinuousOn (fun p => p.2.ofLp ⬝ᵥ c p.1 *ᵥ p.2.ofLp) D :=
    continuousOn_finsetSum Finset.univ fun i _ => (hv i).mul
      (continuousOn_finsetSum Finset.univ fun j _ => (he i.succ j.succ).mul (hv j))
  simp only [directional,direction_eq]
  exact (hb.abs.div ha hn).add (((hc.add ((ha.inv₀ hn).mul (hb.pow 2))).div ha hn).sqrt)

theorem directional_max :
    ∃ z ∈ K.carrier, ∃ ω : SpatialVector, ‖ω‖ = 1 ∧
      ∀ w ∈ K.carrier, ∀ e : SpatialVector, ‖e‖ = 1 → directional w e ≤ directional z ω := by
  obtain ⟨u,hu⟩ := unit_exists
  obtain ⟨⟨z,ω⟩,hp,he⟩ := (K.compact.prod (isCompact_sphere (0 : SpatialVector) 1)).exists_isMaxOn
    (K.nonempty.prod ⟨u,mem_sphere_zero_iff_norm.mpr hu⟩) (directional_continuous K)
  refine ⟨z,hp.1,ω,mem_sphere_zero_iff_norm.mp hp.2,fun w hw e h₁ => ?_⟩
  exact (isMaxOn_iff.mp he) (w,e) ⟨hw,mem_sphere_zero_iff_norm.mpr h₁⟩

theorem norm_direction (u : SpatialVector) :
    ∃ ω : SpatialVector, ‖ω‖ = 1 ∧ |ω.ofLp ⬝ᵥ u.ofLp| = ‖u‖ := by
  by_cases hu : u = 0
  · obtain ⟨ω,hω⟩ := unit_exists
    exact ⟨ω,hω,by simp [hu]⟩
  have hp := norm_pos_iff.mpr hu
  refine ⟨‖u‖⁻¹ • u,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  · rw [← Symmetric.inner_eq_dot,real_inner_smul_left,real_inner_self_eq_norm_sq,
      sq,inv_mul_cancel_left₀ hp.ne',abs_norm]

end ConeSpeed

namespace Region
open ConeSpeed

variable (K : Region)

/-- The supremum over velocities uses the original covariant null
equation. The theorem below exhibits a member attaining it. -/
def coneSpeed : ℝ :=
  sSup {v | ∃ z ∈ K.carrier, ∃ u : SpatialVector, velocityForm z u = 0 ∧ ‖u‖ = v}

theorem coneSpeed_spec :
    0 < K.coneSpeed ∧
    (∃ z ∈ K.carrier, ∃ u : SpatialVector, velocityForm z u = 0 ∧ ‖u‖ = K.coneSpeed) ∧
    ∀ z ∈ K.carrier, ∀ u, velocityForm z u ≤ 0 → ‖u‖ ≤ K.coneSpeed := by
  obtain ⟨z,hz,ω,hω,hmax⟩ := directional_max K
  let v := directional z ω
  have hp : 0 < v := directional_pos (K.subset hz) hω
  have hb (w) (hw : w ∈ K.carrier) (u) (hu : velocityForm w u ≤ 0) : ‖u‖ ≤ v := by
    obtain ⟨e,he,hu'⟩ := norm_direction u
    exact hu'.symm.trans_le ((projection_le (K.subset hw) he hu).trans (hmax _ hw _ he))
  obtain ⟨u,hu,h₁⟩ := attained (K.subset hz) hω
  have hn : ‖u‖ = v := le_antisymm (hb z hz u hu.le) (h₁.symm.trans_le (dual_unit hω u))
  have hm : IsGreatest {r | ∃ w ∈ K.carrier, ∃ x : SpatialVector, velocityForm w x = 0 ∧ ‖x‖ = r} v := by
    refine ⟨⟨z,hz,u,hu,hn⟩,?_⟩
    rintro _ ⟨w,hw,x,hx,rfl⟩
    exact hb w hw x hx.le
  rw [coneSpeed,hm.csSup_eq]
  exact ⟨hp,hm.1,hb⟩

theorem coneSpeed_pos : 0 < K.coneSpeed := K.coneSpeed_spec.1

theorem coneSpeed_attained :
    ∃ z ∈ K.carrier, ∃ u : SpatialVector,
      prepend 1 u.ofLp ⬝ᵥ z.val *ᵥ prepend 1 u.ofLp = 0 ∧ ‖u‖ = K.coneSpeed :=
  K.coneSpeed_spec.2.1

theorem causal_speed {z : Sym 4} (hz : z ∈ K.carrier) (u : SpatialVector)
    (hu : prepend 1 u.ofLp ⬝ᵥ z.val *ᵥ prepend 1 u.ofLp ≤ 0) : ‖u‖ ≤ K.coneSpeed :=
  K.coneSpeed_spec.2.2 z hz u hu

theorem null_speed {z : Sym 4} (hz : z ∈ K.carrier) (u : SpatialVector)
    (hu : prepend 1 u.ofLp ⬝ᵥ z.val *ᵥ prepend 1 u.ofLp = 0) : ‖u‖ ≤ K.coneSpeed :=
  K.causal_speed hz u hu.le

theorem coneSpeed_le_iff (v : ℝ) :
    K.coneSpeed ≤ v ↔ ∀ z ∈ K.carrier, ∀ u : SpatialVector,
      prepend 1 u.ofLp ⬝ᵥ z.val *ᵥ prepend 1 u.ofLp = 0 → ‖u‖ ≤ v := by
  refine ⟨fun h _ hz u hu => (K.null_speed hz u hu).trans h,fun h => ?_⟩
  obtain ⟨z,hz,u,hu,he⟩ := K.coneSpeed_attained
  exact he.symm.trans_le (h _ hz u hu)

end Region

namespace Frozen

theorem speedAt (K : Region) {z : Sym 4} (hz : z ∈ K.carrier)
    (q : ℕ) {g : Wave.Point 3 → Mat 4} {p : Wave.Point 3} (he : g p = z.val) :
    (system q g).SpeedAt K.coneSpeed p :=
  speedAt_of_bound (K.subset hz) (K.null_speed hz) q he

theorem speedAt_of_null (K : Region) {v : ℝ}
    (hv : ∀ z ∈ K.carrier, ∀ u : SpatialVector,
      prepend 1 u.ofLp ⬝ᵥ z.val *ᵥ prepend 1 u.ofLp = 0 → ‖u‖ ≤ v)
    {z : Sym 4} (hz : z ∈ K.carrier) (q : ℕ)
    {g : Wave.Point 3 → Mat 4} {p : Wave.Point 3} (he : g p = z.val) :
    (system q g).SpeedAt v p :=
  speedAt_of_bound (K.subset hz) (hv _ hz) q he

end Frozen
end Curvature.Einstein
