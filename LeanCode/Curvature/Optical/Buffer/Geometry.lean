import Curvature.Optical.Buffer.ConnectionBounds
import Curvature.Optical.Buffer.Cutoff
import Curvature.Optical.Buffer.PhaseBound

/-!
# Fixed phase and frame buffers

Proposition `st:a19-optical-buffer:geometry`. All radii are explicit functions of `R_*`, `Λ` and
`A`. The slab, ray, cutoff, phase and connection statements of the preceding lemmas are used with
`r = 3R_*` and `r₂ = r₁+2`. The two spatial cutoffs are the profile functions `χ_{5R_*/2,3R_*}` and
`χ_{r₁,r₂-1}`.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open Dispersive (angularD)
open Metric (ball closedBall)
open NormalData (Ψ)
open PhaseSlab (sectionArea face roundH)

/-- The Euclidean differential of a radial cutoff. -/
theorem cutoff_fderiv_le {c d : ℝ} (hc : 0 < c) (hd : c < d) (x w : Space) :
    |fderiv ℝ (cutoff c d) x w| ≤ 6*d*bound 1/(d^2-c^2) * ‖w‖ := by
  have hp := gap_pos hc hd
  have hb := bound_nonneg 1
  by_cases hx : ‖x‖ ≤ d
  · rw [cutoff_fderiv,abs_mul,abs_div,abs_mul,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ) < 6)]
    have h1 : |⟪x,w⟫| ≤ d * ‖w‖ :=
      (abs_real_inner_le_norm x w).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg w))
    calc _ ≤ bound 1 * (6 * (d * ‖w‖) / (d^2-c^2)) :=
          mul_le_mul (deriv_le _) (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 (by norm_num)) hp.le) (by positivity) hb
      _ = _ := by ring
  · have h1 : x ∉ tsupport (cutoff c d) := fun h =>
      hx (mem_closedBall_zero_iff.mp (cutoff_support hc hd h))
    rw [fderiv_of_notMem_tsupport ℝ h1,zero_apply,abs_zero]
    have := hc.trans hd
    positivity

/-- The slice gradient of a radial cutoff is bounded uniformly in time. -/
theorem BufferSlab.cutoff_grad {S Λ t c d : ℝ} (B : BufferSlab S Λ) (ht : t ∈ Icc 0 S)
    (hc : 0 < c) (hd : c < d) (x : Space) :
    B.slab.length (t,x) (B.slab.grad (t,x) fun q => cutoff c d q.2) ≤
      6*√Λ*d*bound 1/(d^2-c^2) := by
  obtain ⟨G,hG⟩ : ∃ G, G = B.slab.grad (t,x) fun q => cutoff c d q.2 := ⟨_,rfl⟩
  have h1 : B.slab.slice (t,x) G G = fderiv ℝ (cutoff c d) x G := by
    rw [hG]
    refine (B.slab.grad_pair (p := (t,x)) ht _ _).trans ?_
    rw [mvfderiv,mfderiv_eq_fderiv]
    rfl
  have h2 : 0 ≤ B.slab.slice (t,x) G G :=
    (mul_nonneg (inv_pos.mpr B.Λ_pos).le (sq_nonneg _)).trans (B.lower t ht x G)
  have hK : 0 ≤ 6*d*bound 1/(d^2-c^2) := by
    have := gap_pos hc hd
    have := hc.trans hd
    have := bound_nonneg 1
    positivity
  have h3 : B.slab.length (t,x) G^2 ≤ 6*√Λ*d*bound 1/(d^2-c^2) * B.slab.length (t,x) G := by
    calc _ = B.slab.slice (t,x) G G := Real.sq_sqrt h2
      _ ≤ 6*d*bound 1/(d^2-c^2) * ‖G‖ := h1.le.trans ((le_abs_self _).trans
          (cutoff_fderiv_le hc hd x G))
      _ ≤ 6*d*bound 1/(d^2-c^2) * (√Λ * B.slab.length (t,x) G) :=
          mul_le_mul_of_nonneg_left (B.norm_le_length ht x G) hK
      _ = _ := by ring
  rw [← hG]
  rcases (length_nonneg B.slab (t,x) G).eq_or_lt with h | h
  · rw [← h]
    calc (0:ℝ) ≤ 6*d*bound 1/(d^2-c^2) * √Λ := mul_nonneg hK (Real.sqrt_nonneg _)
      _ = _ := by ring
  · rw [sq] at h3
    exact le_of_mul_le_mul_right h3 h

/-- The spatial output cutoff `ψ = χ_{5R_*/2,3R_*}`. -/
def outputCut (R : ℝ) : Space → ℝ := cutoff (5*R/2) (3*R)

/-- The radius `r₁` at `r = 3R_*`. -/
abbrev radiusOne (A Λ R : ℝ) : ℝ := BufferSlab.innerRadius A Λ (3*R)

/-- The radius `r₂ = r₁+2` at `r = 3R_*`. -/
abbrev radiusTwo (A Λ R : ℝ) : ℝ := BufferSlab.outerRadius A Λ (3*R)

/-- The spatial cutoff `χ_K = χ_{r₁,r₂-1}`. -/
def bufferCut (A Λ R : ℝ) : Space → ℝ := cutoff (radiusOne A Λ R) (radiusTwo A Λ R - 1)

/-- The bound `C_χ` for the slice gradients of `χ_K`. -/
def bufferSlope (A Λ R : ℝ) : ℝ :=
  6*√Λ*(radiusTwo A Λ R - 1)*bound 1/((radiusTwo A Λ R - 1)^2 - radiusOne A Λ R^2)

/-- The constant `C_R` of the connection traces, a function of `R_*`, `Λ`, `A`, `C_𝒜` and the
fixed profile. -/
def traceConst (A Λ C R : ℝ) : ℝ := connectionConst (radiusTwo A Λ R) Λ A C

namespace BufferInput

variable {S Λ A I₀ C η R : ℝ} (Q : BufferInput S Λ A I₀ C η R)

/-- The transported cutoff `ϑ_ω` with radius `ρ = a(r₂+√Λ)`. -/
def rayCut (θ : Sphere) : ℝ × Space → ℝ :=
  Q.transportCut (BufferSlab.cutRadius A Λ (radiusTwo A Λ R)) θ

/-- The open optical ball `D_{t,ω} = B(Ψ_{t,ω}(0),ar+1)`. -/
def opticalBall (t : ℝ) (θ : Sphere) : Set (PhaseSpace θ) :=
  ball (Ψ Q.u t θ 0) (A*√Λ*(3*R) + 1)

include Q

theorem R_pos : 0 < R := zero_lt_one.trans_le Q.one_le_R

theorem radius_pos : 0 < 3*R := mul_pos (by norm_num) Q.R_pos

/-- `0 < r₁ < r₂-1 < r₂` and `r+2 ≤ r₁`. -/
theorem radii_order : 1 ≤ radiusOne A Λ R ∧ 3*R + 2 ≤ radiusOne A Λ R ∧
    radiusOne A Λ R < radiusTwo A Λ R - 1 ∧ 0 < radiusTwo A Λ R := by
  obtain ⟨h1,h2⟩ := Q.charts.radii Q.radius_pos
  refine ⟨h1,h2,?_,?_⟩ <;> simp only [radiusTwo,BufferSlab.outerRadius,radiusOne] at * <;> linarith

/-- The support of ι lies strictly inside `B_r`, and ψ is one near it and supported in K. -/
theorem output_cutoffs : tsupport Q.ι ⊆ closedBall 0 (2*R) ∧
    closedBall (0:Space) (2*R) ⊆ ball 0 (3*R) ∧ ContDiff ℝ ∞ (outputCut R) ∧
    (∀ x, outputCut R x ∈ Icc (0:ℝ) 1) ∧ (∀ x ∈ tsupport Q.ι, outputCut R =ᶠ[𝓝 x] 1) ∧
    (tsupport fun p : ℝ × Space => outputCut R p.2) ∩ Icc 0 S ×ˢ univ ⊆
      Icc 0 S ×ˢ closedBall 0 (3*R) := by
  have hR := Q.R_pos
  have h1 : tsupport Q.ι ⊆ closedBall 0 (2*R) := closure_minimal (fun x hx => by
    rw [mem_closedBall_zero_iff]
    exact le_of_not_ge fun h => hx (Q.ι_zero x h)) Metric.isClosed_closedBall
  have hc : 0 < 5*R/2 := by positivity
  have hd : 5*R/2 < 3*R := by linarith
  refine ⟨h1,Metric.closedBall_subset_ball (by linarith),cutoff_smooth _ _,cutoff_mem _ _,
    fun x hx => ?_,fun p hp => ⟨hp.2.1,?_⟩⟩
  · have h2 : ball (0:Space) (5*R/2) ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds
      (Metric.closedBall_subset_ball (by linarith) (h1 hx))
    filter_upwards [h2] with z hz using cutoff_one hc hd (Metric.ball_subset_closedBall hz)
  · have h2 : IsClosed {p : ℝ × Space | p.2 ∈ closedBall (0:Space) (3*R)} :=
      Metric.isClosed_closedBall.preimage continuous_snd
    have h3 : (Function.support fun p : ℝ × Space => outputCut R p.2) ⊆
        {p : ℝ × Space | p.2 ∈ closedBall (0:Space) (3*R)} := fun p hp =>
      cutoff_support hc hd (subset_tsupport _ hp)
    exact closure_minimal h3 h2 hp.1

/-- `D_{t,ω}` contains the open unit neighbourhood of `Ψ_{t,ω}(B_r)` and its preimage lies in
`B_{r₁}`. -/
theorem opticalBall_spec {t : ℝ} (ht : t ∈ Icc 0 S) (θ : Sphere) :
    IsOpen (Q.opticalBall t θ) ∧
    Metric.thickening 1 (Ψ Q.u t θ '' closedBall 0 (3*R)) ⊆ Q.opticalBall t θ ∧
    Ψ Q.u t θ ⁻¹' Q.opticalBall t θ ⊆ closedBall 0 (radiusOne A Λ R) := by
  refine ⟨Metric.isOpen_ball,fun z hz => ?_,fun x hx => ?_⟩
  · obtain ⟨w,⟨x,hx,rfl⟩,hw⟩ := Metric.mem_thickening_iff.mp hz
    rw [dist_eq_norm] at hw
    exact mem_ball_iff_norm.mpr
      (Q.charts.neighbourhood ht θ (mem_closedBall_zero_iff.mp hx) hw)
  · have h1 := Q.charts.preimage ht θ (mem_ball_iff_norm.mp hx)
    rw [mem_closedBall_zero_iff]
    exact h1.le.trans (le_add_of_nonneg_right zero_le_one)

/-- The transported cutoff has values in `[0,1]`, is smooth up to the caps, satisfies
`nLϑ_ω = 0` and is one on `K₂`. -/
theorem rayCut_spec (θ : Sphere) : (∀ p, Q.rayCut θ p ∈ Icc (0:ℝ) 1) ∧
    Slab.Smooth (Icc 0 S) (Q.rayCut θ) ∧
    (∀ p : ℝ × Space, p.1 ∈ Icc 0 S → diff (Time.Domain.closedInterval Q.pos) (Q.rayCut θ) p
      (Q.slab.n p • Q.phase.L p θ) = 0) ∧
    ∀ p ∈ Icc 0 S ×ˢ closedBall (0:Space) (radiusTwo A Λ R), Q.rayCut θ p = 1 :=
  ⟨Q.transportCut_mem _ θ,Q.charts.transportCut_smooth θ,
    fun _ hp => Q.charts.transportCut_transport θ hp,fun _ hp =>
      Q.charts.transportCut_one θ Q.radii_order.2.2.2 hp.1 (mem_closedBall_zero_iff.mp hp.2)⟩

/-- Support, area and planar label derivatives of the transported cutoff, with
`ρ = a(r₂+√Λ)`. -/
theorem rayCut_support (θ : Sphere) {ρ : ℝ} (hρ : ρ = BufferSlab.cutRadius A Λ (radiusTwo A Λ R)) :
    0 < ρ ∧ (tsupport fun x => Q.rayCut θ (0,x)) ⊆ closedBall 0 (2*(A*√Λ)*ρ) ∧
    (∀ x ∈ tsupport fun x => Q.rayCut θ (0,x),
      ‖(Ψ Q.u 0 θ x).snd - (Ψ Q.u 0 θ 0).snd‖ ≤ 2*ρ) ∧
    (∀ v, sectionArea Q.phase 0 v θ (tsupport fun x => Q.rayCut θ (0,x)) ≤
      ENNReal.ofReal (16*A^2*ρ^2)) ∧
    ∀ (a : NormalizedPhase.AngularBasis θ), ∀ t ∈ Icc 0 S, ∀ v y,
      ‖fderiv ℝ (fun y => Q.rayCut θ (t,Q.chart a (t,(v,y)))) y‖ ≤ 4*bound 1/ρ ∧
      ‖fderiv ℝ (fderiv ℝ fun y => Q.rayCut θ (t,Q.chart a (t,(v,y)))) y‖ ≤
        (2*bound 1 + 16*bound 2)/ρ^2 := by
  have h0 : 0 < ρ := hρ ▸ Q.charts.cutRadius_pos Q.radii_order.2.2.2
  subst hρ
  exact ⟨h0,Q.charts.transportCut_support θ h0,
    fun x hx => Q.charts.transportCut_disk θ h0 hx,Q.charts.transportCut_area θ h0,
    fun a t ht v y => Q.charts.transportCut_derivatives a h0 ht v y⟩

/-- The spatial cutoff `χ_K` is one on `K₁` and supported in the spatial interior of `K₂`, and its
slice gradients are at most `C_χ`. -/
theorem bufferCut_spec : ContDiff ℝ ∞ (bufferCut A Λ R) ∧
    (∀ x, bufferCut A Λ R x ∈ Icc (0:ℝ) 1) ∧
    (∀ x ∈ closedBall 0 (radiusOne A Λ R), bufferCut A Λ R x = 1) ∧
    tsupport (bufferCut A Λ R) ⊆ interior (closedBall 0 (radiusTwo A Λ R)) ∧
    0 ≤ bufferSlope A Λ R ∧ ∀ t ∈ Icc 0 S, ∀ x,
      Q.slab.length (t,x) (Q.slab.grad (t,x) fun q => bufferCut A Λ R q.2) ≤
        bufferSlope A Λ R := by
  obtain ⟨h1,-,h2,h3⟩ := Q.radii_order
  have hc : 0 < radiusOne A Λ R := zero_lt_one.trans_le h1
  have hg (t) (ht : t ∈ Icc 0 S) (x) := Q.cutoff_grad ht hc h2 x
  refine ⟨cutoff_smooth _ _,cutoff_mem _ _,fun x hx => cutoff_one hc h2 hx,?_,
    (length_nonneg _ _ _).trans (hg 0 (left_mem_Icc.mpr Q.pos.le) 0),hg⟩
  rw [interior_closedBall _ h3.ne']
  exact (cutoff_support hc h2).trans (Metric.closedBall_subset_ball (by linarith))

/-- `|u| + |d_ωu| + |∇^σd_ωu| ≤ B` on `K₂`. -/
theorem phase_bound {p : ℝ × Space} (hp : p ∈ Icc 0 S ×ˢ closedBall (0:Space) (radiusTwo A Λ R))
    (θ : Sphere) : |Q.u (p.1,p.2,θ)| + ‖angularD (fun ν => Q.u (p.1,p.2,ν)) θ‖ +
      ‖roundH (fun ν => Q.u (p.1,p.2,ν)) θ‖ ≤ BufferSlab.phaseConst A Λ I₀ (3*R) :=
  Q.charts.phase_bound Q.aligned hp.1 (mem_closedBall_zero_iff.mp hp.2) θ

/-- Each of the two sums of norms of 𝒜 and 𝒜₀, on the sections in `B_{r₂}` and on the faces in
`K₂`, is at most `C_Rη`. -/
theorem trace_bounds (v : ℝ) (θ : Sphere) :
    (∀ t ∈ Icc 0 S, eLpNorm (fun x => SliceFrame.size Q.frame.spatial (t,x)) 2
          ((sectionArea Q.phase t v θ).restrict (closedBall 0 (radiusTwo A Λ R))) +
        eLpNorm (fun x => SliceFrame.size Q.frame.temporal (t,x)) 2
          ((sectionArea Q.phase t v θ).restrict (closedBall 0 (radiusTwo A Λ R))) ≤
      ENNReal.ofReal (traceConst A Λ C R * η)) ∧
    eLpNorm (SliceFrame.size Q.frame.spatial) 2
          ((face Q.phase v θ).restrict (Icc 0 S ×ˢ closedBall 0 (radiusTwo A Λ R))) +
        eLpNorm (SliceFrame.size Q.frame.temporal) 2
          ((face Q.phase v θ).restrict (Icc 0 S ×ˢ closedBall 0 (radiusTwo A Λ R))) ≤
      ENNReal.ofReal (traceConst A Λ C R * η) := by
  have h := Q.connection_traces Q.radii_order.2.2.2 v θ
  exact ⟨fun t ht => (le_iSup₂_of_le t ht le_rfl).trans (le_self_add.trans h),
    le_add_self.trans h⟩

/-- For `|ω-ν| ≤ c_F` the closed `πAB|ω-ν|` neighbourhood of `K ∩ Σ_t` in the slice distance lies in
`K₁ ∩ Σ_t`. -/
theorem neighbourhood {t : ℝ} (ht : t ∈ Icc 0 S) {α ν : Sphere}
    (hd : ‖(α:Space) - ν‖ ≤ BufferSlab.angleConst A Λ I₀ (3*R)) :
    {x | ⨅ x' : closedBall (0:Space) (3*R), (Q.riemannian ht).dist x x' ≤
      Real.pi*A*BufferSlab.phaseConst A Λ I₀ (3*R)*‖(α:Space) - ν‖} ⊆
        closedBall (0:Space) (radiusOne A Λ R) :=
  Q.charts.enlargement_subset Q.aligned.nonneg Q.radius_pos ht hd

/-- The constants `B`, `c_F` and `C_R` are positive. -/
theorem constants_pos : 1 ≤ BufferSlab.phaseConst A Λ I₀ (3*R) ∧
    0 < BufferSlab.angleConst A Λ I₀ (3*R) ∧ 1 ≤ traceConst A Λ C R :=
  ⟨Q.charts.phaseConst_pos Q.aligned.nonneg Q.radius_pos,
    Q.charts.angleConst_pos Q.aligned.nonneg Q.radius_pos,one_le_connectionConst _ _ _ _⟩

end BufferInput
end Curvature.Optical.Buffer
