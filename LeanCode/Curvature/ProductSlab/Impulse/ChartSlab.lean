import Curvature.LinearAlgebra.Determinant
import Curvature.ProductSlab.Completed.Chart
import Curvature.ProductSlab.Impulse.Slab

/-!
# The slab of a common chart

The geometric part of Definition `st:fm161-2:short-data`. A normal product with metric bounds on
`[0,S]`, jointly smooth phases and a finite norm `‖dn‖_{L^∞L³(dμ)}` gives the slab of the impulse
construction, with the same lapse, slice metrics, frame and phases in the fixed coordinates. The
trace condition holds since the density of the slices does not depend on time.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal Matrix
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

section Determinant

open scoped Matrix.Norms.Elementwise

/-- The derivative of the determinant along a line. -/
theorem det_line {n : ℕ} (M K : Matrix (Fin n) (Fin n) ℝ) (h : M.det ≠ 0) :
    HasDerivAt (fun s : ℝ => (M + s • K).det) (M.det * (M⁻¹ * K).trace) 0 := by
  have hl : HasDerivAt (fun s : ℝ => M + s • K) K 0 := by
    have h := ((hasDerivAt_id (0:ℝ)).smul_const K).const_add M
    rwa [one_smul] at h
  have h₀ : M + (0:ℝ) • K = M := by rw [zero_smul,add_zero]
  have hd := hasDerivAt_det hl (by rwa [h₀])
  rwa [h₀] at hd

end Determinant

open scoped Matrix.Norms.L2Operator

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open Chart (Form gram)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Restart.Completed (axes axes_apply length)
open Wave (Point)
open Wave.Normal

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

namespace Framed

variable {S : ℝ} (D : Framed S) (W : Window S) {lam K : ℝ}

/-- The coordinates of the spatial frame vectors are smooth. -/
theorem leg_smooth (i j : Fin 3) : SmoothScalar A fun q : W.J × Space => D.leg W i q j := by
  have hc : SmoothScalar A fun q : W.J × Space => q.2 j :=
    slice_constant (f := fun x : Space => x j) (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have he : (fun q => (D.setting W).d (fun q : W.J × Space => q.2 j) q i) =
      fun q => D.leg W i q j := by
    funext ⟨r,x⟩
    rw [D.d_slice W hc]
    exact congrArg (fun L : Space →L[ℝ] ℝ => L (D.leg W i (r,x)))
      (EuclideanSpace.proj (𝕜 := ℝ) j : Space →L[ℝ] ℝ).fderiv
  rw [← he]
  exact smooth_d (D.setting W) hc i

/-- The spatial frame as functions on `ℝ × ℝ³`, constant in time outside `[0,S]`. -/
def legAt (i : Fin 3) (z : ℝ × Space) : Space := D.leg D.full i (D.nearest z.1,z.2)

theorem legAt_apply (i : Fin 3) {z : ℝ × Space} (hz : z.1 ∈ Icc 0 S) :
    D.legAt i z = D.leg D.full i (⟨z.1,hz⟩,z.2) :=
  congrArg (fun r : D.J => D.leg D.full i (r,z.2)) (D.nearest_of D.full ⟨z.1,hz⟩)

theorem legAt_smooth (i : Fin 3) : ContDiffOn ℝ ∞ (D.legAt i) (strip 0 S) := by
  refine contDiffOn_euclidean.mpr fun j => ?_
  exact strip_smooth D.full (D.leg_smooth D.full i j) fun q =>
    congrArg (fun r : D.J => D.leg D.full i (r,q.2) j) (D.nearest_of D.full q.1)

theorem legAt_pair (i j : Fin 3) {z : ℝ × Space} (hz : z.1 ∈ Icc 0 S) :
    D.leaf z.1 z.2 (D.legAt i z) (D.legAt j z) = if i = j then 1 else 0 := by
  rw [D.legAt_apply i hz,D.legAt_apply j hz,D.leaf_apply D.full hz]
  exact D.leg_pair D.full i j (⟨z.1,hz⟩,z.2)

variable {D W}

/-- The forms of the normal metric of a cut are the slice metrics. -/
theorem Cut.normal_leaf (hc : D.Cut W lam K) (p : Point 3) :
    hc.normal.leaf p = D.leaf p.1 p.2 := by
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  rw [hc.normal.leaf_apply,Restart.Completed.apply_eq_sum (D.leaf p.1 p.2) v,sum_apply]
  simp only [dotProduct,Matrix.mulVec,smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => congrArg (v i * ·) ?_
  rw [Restart.Completed.apply_eq_sum (D.leaf p.1 p.2 (Sobolev.axis i)) w]
  refine Finset.sum_congr rfl fun j _ => ?_
  change gram (D.leaf p.1 p.2) (axes 3) i j * w j = _
  rw [Chart.gram_apply,axes_apply,axes_apply,mul_comm]
  rfl

/-- The trace `g^{ij}∂_tg_{ij}` vanishes. -/
theorem Cut.trace_zero (hc : D.Cut W lam K) {p : Point 3} (hp : p ∈ strip W.a W.b) :
    ∑ i, ∑ j, (hc.normal.g p)⁻¹ i j * timeD W.a W.b (fun q => hc.normal.g q i j) p = 0 := by
  have hp' : p ∈ part W.a W.b (univ : Set (Point 3)) := ⟨hp,mem_univ p⟩
  have hg : DifferentiableOn ℝ hc.normal.g (part W.a W.b (univ : Set (Point 3))) :=
    (hc.normal.smooth_g.mono inter_subset_left).differentiableOn (by simp)
  have hF := timeD_has isOpen_univ hg hp'
  set M := hc.normal.g p with hM
  set M' := timeD W.a W.b hc.normal.g p with hM'
  have h₀ : 0 < M.det := (hc.normal.posDef hp).det_pos
  have hd : HasFDerivAt (fun B : Matrix (Fin 3) (Fin 3) ℝ => B.det)
      (fderiv ℝ (fun B : Matrix (Fin 3) (Fin 3) ℝ => B.det) M) M := by
    have h : ContDiff ℝ ∞ fun B : Matrix (Fin 3) (Fin 3) ℝ => B.det := by
      simp only [Matrix.det_apply']
      exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ =>
        (Matrix.entryLinearMap ℝ ℝ (σ i) i).toContinuousLinearMap.contDiff)
    exact (h.differentiable (by simp) M).hasFDerivAt
  have h₁ : fderiv ℝ (fun B : Matrix (Fin 3) (Fin 3) ℝ => B.det) M M' =
      M.det * (M⁻¹ * M').trace := by
    have hl : HasDerivAt (fun s : ℝ => M + s • M') M' 0 := by
      have h := ((hasDerivAt_id (0:ℝ)).smul_const M').const_add M
      rwa [one_smul] at h
    have h : M + (0:ℝ) • M' = M := by rw [zero_smul,add_zero]
    exact ((h.symm ▸ hd : HasFDerivAt _ _ (M + (0:ℝ) • M')).comp_hasDerivAt (0:ℝ) hl).unique
      (det_line M M' h₀.ne')
  have h₂ : HasDerivWithinAt (fun τ => (hc.normal.g (τ,p.2)).det) 0 (Icc W.a W.b) p.1 := by
    refine (hasDerivWithinAt_const p.1 (Icc W.a W.b) M.det).congr (fun τ hτ => ?_) rfl
    have hq := (hc.normal.posDef (p := (τ,p.2)) ⟨hτ,mem_univ _⟩).det_pos
    refine (Real.sqrt_inj hq.le h₀.le).mp ?_
    exact (hc.density_normal hτ p.2).trans ((D.density_constant W ⟨τ,hτ⟩ ⟨p.1,hp.1⟩ p.2).trans
      (hc.density_normal hp.1 p.2).symm)
  have h₃ := (uniqueDiffOn_Icc W.lt p.1 hp.1).eq_deriv _ (hd.comp_hasDerivWithinAt p.1 hF) h₂
  rw [h₁] at h₃
  rw [← (mul_eq_zero.mp h₃).resolve_left h₀.ne',Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => congrArg (M⁻¹ i j * ·) ?_
  have he : timeD W.a W.b (fun q => hc.normal.g q i j) p =
      timeD W.a W.b (fun q => hc.normal.g q j i) p :=
    derivWithin_congr (fun τ hτ => congrFun (congrFun (hc.normal.symm (p := (τ,p.2))
      ⟨hτ,mem_univ _⟩) j) i) (congrFun (congrFun (hc.normal.symm hp) j) i)
  rw [he]
  exact timeD_clm W.lt isOpen_univ hp' hg (Matrix.entryLinearMap ℝ ℝ j i).toContinuousLinearMap

/-- The normal metric of a cut over the full interval. -/
def Cut.whole (hc : D.Cut D.full lam K) : NormalMetric 0 S lam := hc.normal

theorem Cut.whole_leaf (hc : D.Cut D.full lam K) (p : Point 3) :
    hc.whole.leaf p = D.leaf p.1 p.2 := hc.normal_leaf p

theorem Cut.whole_lapse (hc : D.Cut D.full lam K) : hc.whole.n = D.lapseAt := rfl

end Framed

namespace Data

variable {S : ℝ} (D : Data S) {lam K : ℝ}

/-- The phases as functions on `ℝ × ℝ³`, constant in time outside `[0,S]`. -/
def phaseAt (σ : Sign) (θ : Sphere) (z : ℝ × Space) : ℝ := D.u σ θ (D.nearest z.1,z.2)

theorem phaseAt_incl (σ : Sign) (θ : Sphere) (q : D.full.J × Space) :
    D.phaseAt σ θ (incl q) = D.phi D.full σ θ q :=
  congrArg (fun r : D.J => D.u σ θ (r,q.2)) (D.nearest_of D.full q.1)

theorem phaseAt_smooth (σ : Sign) (θ : Sphere) : ContDiffOn ℝ ∞ (D.phaseAt σ θ) (strip 0 S) :=
  strip_smooth D.full (D.phase D.full σ θ).smooth_u (D.phaseAt_incl σ θ)

variable {D}

theorem phase_length (hc : D.Cut D.full lam K) (σ : Sign) (θ : Sphere) {p : Point 3}
    (hp : p.1 ∈ Icc 0 S) : hc.whole.gradLength (D.phaseAt σ θ) p =
      Coarea.slope A (D.metric D.full) (cutClock D.full.J) (D.phi D.full σ θ) (⟨p.1,hp⟩,p.2) := by
  rw [slope_frame (D.setting D.full)]
  refine Eq.trans ?_ (D.gradLen_slice D.full (D.phase D.full σ θ).smooth_u ⟨p.1,hp⟩ p.2).symm
  have he : (fun y => D.phaseAt σ θ (p.1,y)) = fun y => D.phi D.full σ θ (⟨p.1,hp⟩,y) :=
    funext fun y => D.phaseAt_incl σ θ (⟨p.1,hp⟩,y)
  rw [NormalMetric.gradLength,hc.whole_leaf,he,D.leaf_apply D.full hp]

theorem phase_velocity (hc : D.Cut D.full lam K) (σ : Sign) (θ : Sphere) {p : Point 3}
    (hp : p.1 ∈ Icc 0 S) : hc.whole.vel (D.phaseAt σ θ) p =
      (D.setting D.full).T (D.phi D.full σ θ) (⟨p.1,hp⟩,p.2) := by
  have h := D.T_incl D.full (D.phaseAt_smooth σ θ) ⟨p.1,hp⟩ p.2
  have he : D.phaseAt σ θ ∘ incl = D.phi D.full σ θ := funext (D.phaseAt_incl σ θ)
  rw [he] at h
  exact h.symm

/-- The slab of the impulse construction over a normal product with jointly smooth phases. -/
def impulseSlab (hc : D.Cut D.full lam K)
    (hu : ∀ σ, SmoothScalar ((A).prod (𝓡 2)) fun q : (D.J × Space) × Sphere => D.u σ q.2 q.1)
    (hs : hc.whole.slope < ⊤) : Impulse.Slab S lam where
  toNormalMetric := hc.whole
  le_one := D.le_one
  maximal := hc.trace_zero
  e := D.legAt
  smooth_e := D.legAt_smooth
  orthonormal {p} hp i j := by
    rw [hc.whole_leaf]
    exact D.legAt_pair i j hp.1
  slope_lt := hs
  u := D.phaseAt
  smooth_u σ := by
    have he : (fun q : (D.J × Space) × Sphere => D.phaseAt σ q.2 (incl q.1)) =
        fun q => D.u σ q.2 q.1 :=
      funext fun q => D.phaseAt_incl σ q.2 q.1
    exact he ▸ hu σ
  slope_pos σ θ {p} hp := by
    rw [phase_length hc σ θ hp.1]
    exact (D.phase D.full σ θ).slope_pos _
  signed σ θ {p} hp := by
    rw [phase_length hc σ θ hp.1,phase_velocity hc σ θ hp.1]
    refine Eq.trans ?_ ((D.phase D.full σ θ).signed (⟨p.1,hp.1⟩,p.2))
    exact congrArg (mvfderiv A (D.phi D.full σ θ) (⟨p.1,hp.1⟩,p.2))
      ((D.setting D.full).first (⟨p.1,hp.1⟩,p.2))

end Data
end Curvature.ProductSlab
