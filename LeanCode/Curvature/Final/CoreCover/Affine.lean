import Curvature.Harmonic.GluedMetric.Charts
import Curvature.Restart.SmoothNorms
import Curvature.WaveAtlas.Input.Charts

/-!
# Small balls of a chart in unit coordinates

For Lemma 133.17 (`st:fd204-2:core-cover`), translate and dilate a
coordinate ball to the ball of radius two. The components of a
covariant two-tensor acquire the square of the scale. Each ordered
derivative gives one further factor. The chart extends across the
compact closure of its domain.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Final
open Harmonic (X metricMatrix)
open RicciCoordinates (Mat)
open Restart (D)

local notation "I" => 𝓘(ℝ,X)

section Derivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- No differentiability is needed for an affine change of variables. -/
theorem directional_affine (l : List X) (f : X → E) (a s : ℝ) (c : X) :
    Sobolev.directional l (fun y => a • f (c + s • y)) =
      fun y => (a * s ^ l.length) • Sobolev.directional l f (c + s • y) := by
  induction l with
  | nil => simp [Sobolev.directional]
  | cons v l ih =>
    funext y
    let g := Sobolev.directional l f
    have h₁ := congrFun (fderiv_const_smul_field (𝕜 := ℝ) (a * s ^ l.length)
      (f := fun y => g (c + s • y))) y
    have h₂ := fderiv_comp_smul (𝕜 := ℝ) (f := fun z => g (c + z)) (x := y) s
    rw [fderiv_comp_add_left] at h₂
    rw [Sobolev.directional,ih]
    have h := h₁.trans (congrArg (fun L : X →L[ℝ] E => (a * s ^ l.length) • L) h₂)
    refine (congrArg (fun L : X →L[ℝ] E => L v) h).trans ?_
    change (a * s ^ l.length) • s • fderiv ℝ g (c + s • y) v = _
    rw [smul_smul,List.length_cons,pow_succ,mul_assoc]
    rfl

theorem D_affine (j : ℕ) (f : X → E) (a s : ℝ) (c y : X) :
    D j (fun y => a • f (c + s • y)) y = (a * s ^ j) • D j f (c + s • y) := by
  refine PiLp.ext fun σ => ?_
  have h := congrFun (directional_affine (Weighted.directions σ) f a s c) y
  rwa [show (Weighted.directions σ).length = j by simp [Weighted.directions]] at h

theorem directional_sub_const (v : X) (l : List X) (f : X → E) (a : E) :
    Sobolev.directional (v::l) (fun y => f y - a) = Sobolev.directional (v::l) f := by
  induction l generalizing v with
  | nil =>
    funext y
    exact congrArg (· v) (fderiv_sub_const (𝕜 := ℝ) (f := f) (x := y) a)
  | cons w l ih => rw [Sobolev.directional,ih w]; rfl

theorem D_sub_const (j : ℕ) (f : X → E) (a : E) : D (j+1) (fun y => f y - a) = D (j+1) f := by
  funext y
  refine PiLp.ext fun (σ : Weighted.StringIndex (j+1)) => ?_
  change Sobolev.directional (Weighted.directions σ) _ y =
    Sobolev.directional (Weighted.directions σ) _ y
  rw [Weighted.directions,List.ofFn_succ,List.map_cons,directional_sub_const]

theorem D_congr {U : Set X} (hU : IsOpen U) {f g : X → E} (he : EqOn f g U) (j : ℕ) :
    EqOn (D j f) (D j g) U := fun _ hx => PiLp.ext fun _ =>
  (Sobolev.directional_congr (he.eventuallyEq_of_mem (hU.mem_nhds hx)) _).eq_of_nhds

end Derivatives

/-- The coordinate `(x-c)/s` on the ball of radius `s ρ`. -/
def affineBall (c : X) {s : ℝ} (hs : 0 < s) (ρ : ℝ) : OpenPartialHomeomorph X X where
  source := ball c (s*ρ)
  target := ball 0 ρ
  toFun x := s⁻¹ • (x - c)
  invFun y := c + s • y
  map_source' x hx := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hs).le,
      inv_mul_lt_iff₀ hs,← dist_eq_norm]
    exact hx
  map_target' y hy := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs.le]
    exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hy) hs
  left_inv' x _ := by rw [smul_inv_smul₀ hs.ne',add_sub_cancel]
  right_inv' y _ := by rw [add_sub_cancel_left,inv_smul_smul₀ hs.ne']
  open_source := isOpen_ball
  open_target := isOpen_ball
  continuousOn_toFun := by fun_prop
  continuousOn_invFun := by fun_prop

variable {M : Type*} [TopologicalSpace M] {ξ : OpenPartialHomeomorph M X} {c : X} {s ρ : ℝ}
    (hs : 0 < s)

/-- The rescaled part of a chart over a small coordinate ball. -/
def ballChart (ξ : OpenPartialHomeomorph M X) (c : X) (hs : 0 < s) (ρ : ℝ) :
    OpenPartialHomeomorph M X := ξ.trans (affineBall c hs ρ)

theorem ballChart_apply (x : M) : ballChart ξ c hs ρ x = s⁻¹ • (ξ x - c) := rfl

theorem ballChart_source : (ballChart ξ c hs ρ).source = ξ.source ∩ ξ ⁻¹' ball c (s*ρ) := rfl

theorem ballChart_target (hb : ball c (s*ρ) ⊆ ξ.target) :
    (ballChart ξ c hs ρ).target = ball 0 ρ := by
  rw [ballChart,OpenPartialHomeomorph.trans_target]
  exact inter_eq_left.mpr fun y hy => hb ((affineBall c hs ρ).map_target hy)

include hs in
theorem affine_mem {y : X} (hy : y ∈ ball (0:X) ρ) : c + s • y ∈ ball c (s*ρ) :=
  (affineBall c hs ρ).map_target hy

theorem ballChart_inner {σ : ℝ} (hσ : σ ≤ ρ) {x : M} (hx : x ∈ ξ.source)
    (hy : ξ x ∈ ball c (s*σ)) :
    x ∈ (ballChart ξ c hs ρ).source ∩ ballChart ξ c hs ρ ⁻¹' ball 0 σ :=
  ⟨⟨hx,ball_subset_ball (mul_le_mul_of_nonneg_left hσ hs.le) hy⟩,
    (affineBall c hs σ).map_source hy⟩

variable [ChartedSpace X M] [IsManifold I ∞ M]

theorem ballChart_atlas (hξ : ξ ∈ maximalAtlas I ∞ M) :
    ballChart ξ c hs ρ ∈ maximalAtlas I ∞ M := by
  apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
  constructor
  · have h : ContDiff ℝ ∞ (fun x : X => s⁻¹ • (x - c)) := by fun_prop
    exact h.contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hξ).mono inter_subset_left)
  · have h : ContDiff ℝ ∞ (fun y : X => c + s • y) := by fun_prop
    exact (contMDiffOn_symm_of_mem_maximalAtlas hξ).comp h.contMDiff.contMDiffOn
      (fun _ hy => hy.2)

/-- Covariant two-tensors scale by the square of the radius. -/
theorem ballChart_matrix (hξ : ξ ∈ maximalAtlas I ∞ M) (hb : ball c (s*ρ) ⊆ ξ.target)
    (k : BilinearField I M) : EqOn (metricMatrix (ballChart ξ c hs ρ) k)
      (fun y => s^2 • metricMatrix ξ k (c + s • y)) (ball 0 ρ) := by
  intro y hy
  let φ := ballChart ξ c hs ρ
  have ht : φ.target = ball 0 ρ := ballChart_target hs hb
  have he : ξ ∘ φ.symm =ᶠ[𝓝 y] fun y => c + s • y := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    exact ξ.right_inv (hb (affine_mem hs hz))
  refine (Harmonic.metricMatrix_changed hξ (ballChart_atlas hs hξ) k (ht.ge hy)
    (φ.map_target (ht.ge hy)).1).trans ?_
  have hj : Harmonic.MetricChange.jac (ξ ∘ φ.symm) y = s • (1 : Mat 3) := by
    have hd : fderiv ℝ (fun y : X => c + s • y) y = s • ContinuousLinearMap.id ℝ X :=
      (((hasFDerivAt_id (𝕜 := ℝ) y).const_smul s).const_add c).fderiv
    rw [Harmonic.MetricChange.jac,he.fderiv_eq,hd,map_smul]
    congr 1
    ext i j
    change (Sobolev.axis j : X) i = _
    simp [Sobolev.axis,Matrix.one_apply]
  change (Harmonic.MetricChange.jac (ξ ∘ φ.symm) y)ᵀ * metricMatrix ξ k ((ξ ∘ φ.symm) y) *
    Harmonic.MetricChange.jac (ξ ∘ φ.symm) y = _
  rw [hj,he.eq_of_nhds,Matrix.transpose_smul,Matrix.transpose_one,smul_mul_assoc,one_mul,
    mul_smul_comm,mul_one,smul_smul,sq]

/-- The larger concentric ball supplies the extension. -/
def ballChart_extension [T2Space M] (hξ : ξ ∈ maximalAtlas I ∞ M) {σ : ℝ} (hσ : ρ < σ)
    (hb : ball c (s*σ) ⊆ ξ.target) : WaveAtlas.ChartExtension (ballChart ξ c hs ρ) := by
  have hr : s*ρ < s*σ := mul_lt_mul_of_pos_left hσ hs
  have hB : closedBall c (s*ρ) ⊆ ξ.target := (closedBall_subset_ball hr).trans hb
  let K := ξ.symm '' closedBall c (s*ρ)
  have hK : IsCompact K :=
    (isCompact_closedBall c _).image_of_continuousOn (ξ.continuousOn_symm.mono hB)
  have hc : closure (ballChart ξ c hs ρ).source ⊆ K := by
    refine closure_minimal (fun x hx => ?_) hK.isClosed
    exact ⟨ξ x,ball_subset_closedBall hx.2,ξ.left_inv hx.1⟩
  refine ⟨hK.of_isClosed_subset isClosed_closure hc,ballChart ξ c hs σ,ballChart_atlas hs hξ,
    hc.trans ?_,fun _ _ => rfl⟩
  rintro _ ⟨y,hy,rfl⟩
  refine ⟨ξ.map_target (hB hy),?_⟩
  change ξ (ξ.symm y) ∈ ball c (s*σ)
  rw [ξ.right_inv (hB hy)]
  exact closedBall_subset_ball hr hy

end Curvature.Final
