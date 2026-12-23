import Curvature.Optical.AngularGeometry.Algebra
import Curvature.Optical.AngularGeometry.PhaseAmbient
import Curvature.Optical.AngularGeometry.SlabSpace
import Curvature.Optical.AngularGeometry.SphereAngles
import Curvature.Optical.MassiveShear.Geometry
import Curvature.Optical.PhaseSlab.Regular

/-!
# First consequences of the qualitative hypotheses

For `st:a19-massive-shear:setting`. The slice metrics are uniformly comparable to the Euclidean
metric, by the exterior bound of order zero at infinity and by compactness and positivity on the
remaining ball. The optical coordinates satisfy `nL(y°) = 0`, by differentiation of the null
equation in the angle.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.NormalSlab
open Angular (Sphere Space ChartPlane planeAt)

section Ray

variable {J : Time.Domain} {E M V A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace A] [ChartedSpace V A]
    [IsManifold 𝓘(ℝ,V) ∞ A] {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D V O)
    {p : ℝ × M} {θ : A} (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O)
include hp hθ

/-- The phase is constant along L. -/
theorem phase_ray : diff J (P.phase θ) p (P.L p θ) = 0 := by
  rw [PositivePhase.phase_diff hp hθ,show D.metric p (P.L p θ) (P.L p θ) = 0 from
    (P.laws hp hθ).LL,mul_zero]

/-- The angular derivatives of the phase are constant along L. -/
theorem angular_ray (ϑ : TangentSpace 𝓘(ℝ,V) θ) :
    diff J (fun q => AngularGeometry.angular V (fun θ' => P.u (q.1,q.2,θ')) θ ϑ) p
      (P.L p θ) = 0 := by
  have hL : P.JointVector P.L := .of fun _ hψ => ⟨_,fun _ h => PositivePhase.comp_L hψ h⟩
  have h := PositivePhase.angular_along (ϑ := ϑ) hL (PhaseSlab.joint_u (P := P)) hp hθ
  have h₀ : AngularGeometry.angular V (fun θ' => diff J (P.phase θ') p (P.L p θ')) θ ϑ = 0 := by
    have ho : (fun θ' => diff J (P.phase θ') p (P.L p θ')) =ᶠ[𝓝 θ] fun _ => 0 := by
      filter_upwards [P.isOpen.mem_nhds hθ] with θ' h' using phase_ray P hp h'
    rw [AngularGeometry.angular,ho.mfderiv_eq,mfderiv_const]
    rfl
  have h₁ : diff J (P.phase θ) p (AngularGeometry.angular V (P.L p) θ ϑ) = 0 := by
    have hl := P.laws hp hθ
    rw [PositivePhase.angular_L hp hθ,PositivePhase.phase_diff hp hθ,
      ← PositivePhase.W_screen hp hθ,show D.metric p (P.L p θ) (P.proj p θ _) = 0 from
      hl.L_pair _,mul_zero]
  exact (zero_add _).symm.trans ((congrArg (· + _) h₁.symm).trans (h.symm.trans h₀))

end Ray

namespace Geometry

variable {S : ℝ} (G : Geometry S)

/-- The components of `d_ωu` are constant along `nL`. -/
theorem coordinate_ray {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (θ : Sphere) (ϑ : planeAt θ) :
    diff (Time.Domain.closedInterval G.pos)
      (fun q => Dispersive.angularD (fun θ' => G.phase.u (q.1,q.2,θ')) θ ϑ) p
      (G.slab.n p • G.phase.L p θ) = 0 := by
  have h := angular_ray G.phase (p := p) hp (mem_univ θ) (direction θ ϑ)
  simp only [angular_direction] at h
  rw [map_smul,h,smul_zero]

/-- The slice metrics are smooth on the closed slab. -/
theorem metric_smooth : Slab.Smooth (Icc 0 S) fun z : ℝ × Space => G.metric z.1 z.2 :=
  fun z hz => by
    have h := G.slab.smooth_h _ (chart_mem_maximalAtlas z.2) z.1 hz.1 z.2
      (mem_chart_source Space z.2)
    exact h.congr (Eventually.of_forall fun q => coefficients_self (G.slab.h q.1) z.2 q.2)

/-- On a compact set of times and points the metric is comparable to the Euclidean one. -/
private theorem compact_bounds (R : ℝ) : ∃ m > 0, ∀ t ∈ Icc 0 S, ∀ x : Space, ‖x‖ ≤ R →
    ∀ w, m * ‖w‖^2 ≤ G.metric t x w w := by
  let K : Set ((ℝ × Space) × Space) := (Icc 0 S ×ˢ Metric.closedBall 0 R) ×ˢ Metric.sphere 0 1
  have hK : IsCompact K :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).prod (isCompact_sphere _ _)
  have hg : ContinuousOn (fun q : (ℝ × Space) × Space => G.metric q.1.1 q.1.2 q.2 q.2) K := by
    have h : ContinuousOn (fun q : (ℝ × Space) × Space => G.metric q.1.1 q.1.2) K :=
      G.metric_smooth.smooth.continuousOn.comp (f := Prod.fst) continuousOn_fst
        fun q hq => ⟨hq.1.1,mem_univ _⟩
    exact (h.clm_apply continuousOn_snd).clm_apply continuousOn_snd
  have hp : ∀ q ∈ K, 0 < G.metric q.1.1 q.1.2 q.2 q.2 := fun q hq =>
    (G.slab.riemannian q.1.1 hq.1.1).positive q.1.2 q.2 fun h => by
      have := mem_sphere_zero_iff_norm.mp hq.2
      rw [show q.2 = (0 : Space) from h,norm_zero] at this
      exact zero_ne_one this
  obtain ⟨m,hm,hb⟩ : ∃ m > 0, ∀ q ∈ K, m ≤ G.metric q.1.1 q.1.2 q.2 q.2 := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1,one_pos,fun q hq => absurd hq (h ▸ notMem_empty q)⟩
    · obtain ⟨q,hq,hmin⟩ := hK.exists_isMinOn h hg
      exact ⟨_,hp q hq,fun q' hq' => hmin hq'⟩
  refine ⟨m,hm,fun t ht x hx w => ?_⟩
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have h := hb ((t,x),‖w‖⁻¹ • w) ⟨⟨ht,mem_closedBall_zero_iff.mpr hx⟩,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hn])⟩
  simp only [map_smul,smul_apply,smul_eq_mul] at h
  calc m * ‖w‖^2 ≤ (‖w‖⁻¹ * (‖w‖⁻¹ * G.metric t x w w)) * ‖w‖^2 :=
        mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = _ := by field_simp

/-- The slice metrics are uniformly comparable to the Euclidean metric. -/
theorem comparable (h : G.Exterior) : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ t ∈ Icc 0 S, ∀ x w : Space,
    Λ⁻¹ * ‖w‖^2 ≤ G.metric t x w w ∧ G.metric t x w w ≤ Λ * ‖w‖^2 := by
  obtain ⟨C,hC⟩ := h.metric 0
  have hl : Tendsto (fun i : ℕ => C * ((2:ℝ)^i)^(-(1/2:ℝ) - (0:ℕ))) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun i : ℕ => ((2:ℝ)^i)^(-(1/2:ℝ) - (0:ℕ))) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (y := 1/2) (by norm_num)).comp
        (tendsto_pow_atTop_atTop_of_one_lt (r := (2:ℝ)) one_lt_two)
      simpa only [Nat.cast_zero,sub_zero,Function.comp_def] using this
    simpa only [mul_zero] using h₁.const_mul C
  obtain ⟨i₀,hi⟩ := ((hC.and (hl.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).and
    (eventually_ge_atTop 0)).exists_forall_of_atTop
  obtain ⟨m,hm,hb⟩ := G.compact_bounds (2^i₀)
  have hK : IsCompact (Icc 0 S ×ˢ Metric.closedBall (0 : Space) (2^i₀)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨Q,hQ⟩ := hK.exists_bound_of_continuousOn (G.metric_smooth.smooth.continuousOn.mono
    fun z hz => ⟨hz.1,mem_univ _⟩)
  have hu (t : ℝ) (x w : Space) (B : ℝ) (hB : ‖G.metric t x‖ ≤ B) :
      G.metric t x w w ≤ B * ‖w‖^2 := by
    refine (le_abs_self _).trans (((G.metric t x).le_opNorm₂ w w).trans ?_)
    rw [mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_right hB (sq_nonneg _)
  refine ⟨max 2 (max m⁻¹ Q),(by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _),
    fun t ht x w => ?_⟩
  have h2 : (max 2 (max m⁻¹ Q))⁻¹ ≤ 1/2 := by
    rw [one_div]
    exact inv_anti₀ two_pos (le_max_left _ _)
  rcases le_total ‖x‖ (2^i₀) with hx | hx
  · constructor
    · refine (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans (hb t ht x hx w)
      exact inv_le_of_inv_le₀ hm ((le_max_left _ _).trans (le_max_right _ _))
    · exact hu t x w _ ((hQ (t,x) ⟨ht,mem_closedBall_zero_iff.mpr hx⟩).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
  · obtain ⟨i,h₁,h₂⟩ := exists_nat_pow_near ((one_le_pow₀ one_le_two).trans hx) one_lt_two
    have hle : i₀ ≤ i := by
      by_contra hn
      exact absurd (hx.trans_lt h₂) (not_lt.mpr (pow_le_pow_right₀ one_le_two (by omega)))
    obtain ⟨⟨hd,hs⟩,-⟩ := hi i hle
    have he := (le_add_of_nonneg_right (by positivity)).trans (hd t ht x h₁
      (h₂.le.trans_eq (pow_succ' 2 i))) |>.trans hs.le
    rw [norm_iteratedFDeriv_zero] at he
    have hf : |G.metric t x w w - ‖w‖^2| ≤ 1/2 * ‖w‖^2 := by
      have h₃ := ((G.metric t x - innerForm Space).le_opNorm₂ w w)
      rw [mul_assoc,← sq] at h₃
      have h₄ : (G.metric t x - innerForm Space) w w = G.metric t x w w - ‖w‖^2 := by
        rw [sub_apply,sub_apply]
        exact congrArg (_ - ·) (real_inner_self_eq_norm_sq w)
      rw [h₄] at h₃
      exact h₃.trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))
    have hs := sq_nonneg ‖w‖
    obtain ⟨h₅,h₆⟩ := abs_le.mp hf
    constructor
    · exact (mul_le_mul_of_nonneg_right h2 hs).trans (by linarith)
    · exact (by linarith : _ ≤ 2 * ‖w‖^2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hs)

end Geometry
end Curvature.Optical.MassiveShear
