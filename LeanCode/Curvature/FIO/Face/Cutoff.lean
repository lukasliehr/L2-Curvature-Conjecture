import Curvature.FIO.Face.Norms
import Curvature.Optical.Buffer.Angular.ShearIncrement
import Curvature.Optical.CapProducts.RayTransport.Lengths

/-!
# Derivatives of the two cutoff coefficients

Lemma `st:fd140-1:cutoff-coefficients`. For `C₀ = χ₀(x)` one has `TC₀ = 0` and
`C₁ = LC₀ = NC₀ = dχ₀(N)`. In the coordinates of the slice
`∂_vC₁ = ∂²χ₀(v,N) + dχ₀(∇_vN - Γ(v,N))`, so that the metric gradient and `∇N` are used only where
`dχ₀ ≠ 0`. Outside the ball all derivatives of `χ₀` vanish nearby.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.FIO.Face

open Angular (Space Sphere)
open Chart (Form Lin christoffel)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (BufferSlab cartesianPartials coefMatrix diff_space function_of_contDiff
  gradN opNorm_le_columns ordinaryLength ordinaryLength_nonneg)
open Optical.FixedFace (turnObserver)
open Slab (side)
open Sobolev (axis)

/-! ### Coordinate derivatives -/

section Euclid

/-- The length `|∂_xg|` of the first Cartesian derivatives of the entries of a field of forms, as a
Euclidean square sum. -/
def slopeLength (g : Space → Form Space) (x : Space) : ℝ :=
  √(∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, fderiv ℝ (fun y => g y (axis j) (axis k)) x (axis i) ^ 2)

private theorem entry_fderiv {g : Space → Form Space} {x : Space} (hg : DifferentiableAt ℝ g x)
    (u v w : Space) : fderiv ℝ (fun y => g y v w) x u = fderiv ℝ g x u v w := by
  have h := (hg.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)
  rw [h.fderiv]
  simp

/-- The square sum is the length of the first Cartesian derivatives of the coefficient matrix. -/
theorem slopeLength_eq {g : Space → Form Space} {x : Space} (hg : DifferentiableAt ℝ g x) :
    slopeLength g x = cartesianPartials 1 (fun y => coefMatrix (g y)) x := by
  let L : Form Space →L[ℝ] NormalData.Mat := LinearMap.toContinuousLinearMap Buffer.coefLinear
  have h : fderiv ℝ (fun y => coefMatrix (g y)) x = L.comp (fderiv ℝ g x) :=
    (L.hasFDerivAt.comp x hg.hasFDerivAt).fderiv
  rw [slopeLength,Buffer.cartesianPartials_one]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
  rw [frobenius_norm_sq]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [entry_fderiv hg]
  exact congrArg (fun M : NormalData.Mat => M j k ^ 2) (DFunLike.congr_fun h (axis i)).symm

theorem fderiv_le_slope {g : Space → Form Space} {x : Space} (hg : DifferentiableAt ℝ g x) :
    ‖fderiv ℝ g x‖ ≤ slopeLength g x := by
  rw [slopeLength_eq hg]
  exact Buffer.fderiv_form_le hg

/-- A covector whose entries are at most `K` has norm at most `2K`. -/
theorem covector_norm_le {a : Space →L[ℝ] ℝ} {K : ℝ} (hK : 0 ≤ K) (h : ∀ i, |a (axis i)| ≤ K) :
    ‖a‖ ≤ 2 * K := by
  refine (opNorm_le_columns (EuclideanSpace.basisFun (Fin 3) ℝ) a).trans
    (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  refine (Finset.sum_le_sum fun i _ => (?_ : _ ≤ K ^ 2)).trans ?_
  · rw [EuclideanSpace.basisFun_apply]
    exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    nlinarith [sq_nonneg K]

/-- A form whose entries are at most `K` has norm at most `4K`. -/
theorem form_norm_le {F : Form Space} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i j, |F (axis i) (axis j)| ≤ K) : ‖F‖ ≤ 4 * K := by
  refine (opNorm_le_columns (EuclideanSpace.basisFun (Fin 3) ℝ) F).trans
    (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  refine (Finset.sum_le_sum fun i _ => (?_ : _ ≤ (2 * K) ^ 2)).trans ?_
  · rw [EuclideanSpace.basisFun_apply]
    exact pow_le_pow_left₀ (norm_nonneg _) (covector_norm_le hK (h i)) 2
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    nlinarith [sq_nonneg K]

end Euclid

/-! ### The coefficients on the slab -/

section Coefficients
variable {S K : ℝ} (B : BufferSlab S K) (θ : Sphere) (χ₀ : Space → ℝ)

local notation "Jt" => Time.Domain.closedInterval B.pos

/-- The coefficient `C₀ = χ₀(x)` in the normal labels. -/
def cutoff₀ (p : ℝ × Space) : ℝ := χ₀ p.2

/-- The coefficient `C₁ = LC₀`. -/
def cutoff₁ (p : ℝ × Space) : ℝ := diff Jt (cutoff₀ χ₀) p (B.phase.L p θ)

variable {B θ χ₀} {p : ℝ × Space}

section Values
variable (hχ : ContDiff ℝ ∞ χ₀) (hp : p.1 ∈ Icc 0 S)
include hχ hp

theorem cutoff₀_diff (X : ℝ × Space) :
    diff Jt (cutoff₀ χ₀) p X = fderiv ℝ χ₀ p.2 X.2 := by
  have h := ((hχ.differentiable (by simp) p.2).hasFDerivAt.comp p
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := Space))).hasFDerivWithinAt
      (s := side (Jt).carrier Space)
  rw [diff_space]
  exact congrArg (fun L => L X) (h.fderivWithin (Buffer.side_unique Jt p ⟨hp,mem_univ _⟩))

/-- `C₁ = NC₀ = dχ₀(N)`, since `TC₀ = 0`. -/
theorem cutoff₁_eq : cutoff₁ B θ χ₀ p = diff Jt (cutoff₀ χ₀) p (B.phase.N p θ) ∧
    cutoff₁ B θ χ₀ p = fderiv ℝ χ₀ p.2 (PhaseSlab.normal B.phase p θ) := by
  have h : (B.phase.L p θ).2 = PhaseSlab.normal B.phase p θ := by
    change (0:Space) + PhaseSlab.normal B.phase p θ = _
    rw [zero_add]
  have h₁ : cutoff₁ B θ χ₀ p = fderiv ℝ χ₀ p.2 (PhaseSlab.normal B.phase p θ) := by
    rw [cutoff₁,cutoff₀_diff (B := B) hχ hp,h]
  refine ⟨?_,h₁⟩
  rw [h₁,cutoff₀_diff (B := B) hχ hp]
  rfl

omit hχ in
/-- The coordinate derivative of N on the slice through the connection. -/
theorem normal_derivative (v : Space) : fderivWithin ℝ (fun q => PhaseSlab.normal B.phase q θ)
    (side (Jt).carrier Space) p ((0:ℝ),v) =
      PhaseSlab.covE B.slab p (fun q => PhaseSlab.normal B.phase q θ) ((0:ℝ),v) -
        christoffel (fun x => B.slab.slice (p.1,x)) p.2 v (PhaseSlab.normal B.phase p θ) := by
  have hu : UniqueDiffWithinAt ℝ (side (Jt).carrier Space) p :=
    Buffer.side_unique Jt p ⟨hp,mem_univ _⟩
  have hd : DifferentiableWithinAt ℝ (fun q => PhaseSlab.normal B.phase q θ)
      (side (Jt).carrier Space) p :=
    (Buffer.vector_contDiff (Buffer.smooth_N B.phase θ)).snd.differentiableOn (by simp) p
      ⟨hp,mem_univ _⟩
  have h₁ := NormalSlab.cov_space B.slab (p := p)
    (fun q => ((0:ℝ),PhaseSlab.normal B.phase q θ)) ((0:ℝ),v)
  have h₂ := NormalSlab.cov_space B.slab (p := p)
    (fun _ => ((0:ℝ),PhaseSlab.normal B.phase p θ)) ((0:ℝ),v)
  rw [fderivWithin_const_apply,zero_apply,zero_add] at h₂
  have h₃ := Buffer.cov_constant (D := B.slab) hp v (PhaseSlab.normal B.phase p θ)
  have h₄ : fderivWithin ℝ (fun q => ((0:ℝ),PhaseSlab.normal B.phase q θ))
      (side (Jt).carrier Space) p ((0:ℝ),v) = ((0:ℝ),fderivWithin ℝ
        (fun q => PhaseSlab.normal B.phase q θ) (side (Jt).carrier Space) p ((0:ℝ),v)) := by
    rw [((hasFDerivWithinAt_const (0:ℝ) p _).prodMk hd.hasFDerivWithinAt).fderivWithin hu]
    rfl
  rw [Buffer.covE_snd hp,h₁,h₄,← h₃,h₂]
  exact (add_sub_cancel_right _ _).symm

/-- `∂_vC₁ = ∂²χ₀(v,N) + dχ₀(∇_vN - Γ(v,N))`. -/
theorem cutoff₁_diff (v : Space) : diff Jt (cutoff₁ B θ χ₀) p ((0:ℝ),v) =
    fderiv ℝ (fderiv ℝ χ₀) p.2 v (PhaseSlab.normal B.phase p θ) +
      fderiv ℝ χ₀ p.2 (PhaseSlab.covE B.slab p (fun q => PhaseSlab.normal B.phase q θ) ((0:ℝ),v) -
        christoffel (fun x => B.slab.slice (p.1,x)) p.2 v (PhaseSlab.normal B.phase p θ)) := by
  have hu : UniqueDiffWithinAt ℝ (side (Jt).carrier Space) p :=
    Buffer.side_unique Jt p ⟨hp,mem_univ _⟩
  have hd : DifferentiableWithinAt ℝ (fun q => PhaseSlab.normal B.phase q θ)
      (side (Jt).carrier Space) p :=
    (Buffer.vector_contDiff (Buffer.smooth_N B.phase θ)).snd.differentiableOn (by simp) p
      ⟨hp,mem_univ _⟩
  have hs : DifferentiableAt ℝ (fderiv ℝ χ₀) p.2 :=
    (hχ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p.2
  have h₁ := (hs.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := Space))
    ).hasFDerivWithinAt (s := side (Jt).carrier Space)
  have h₂ := (h₁.clm_apply hd.hasFDerivWithinAt).fderivWithin hu
  have h₃ : diff Jt (cutoff₁ B θ χ₀) p =
      diff Jt (fun q => fderiv ℝ χ₀ q.2 (PhaseSlab.normal B.phase q θ)) p :=
    Buffer.diff_same (E := Space) (fun q hq => (cutoff₁_eq hχ hq).2) hp
  rw [h₃,diff_space]
  refine (congrArg (fun L => L ((0:ℝ),v)) h₂).trans ?_
  rw [← normal_derivative hp v]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
  exact add_comm _ _

end Values

/-- The coefficients are smooth on the closed slab. -/
theorem cutoff₀_smooth (hχ : ContDiff ℝ ∞ χ₀) : SmoothFunction Jt Space (cutoff₀ χ₀) :=
  function_of_contDiff (hχ.comp contDiff_snd).contDiffOn

theorem cutoff₁_smooth (hχ : ContDiff ℝ ∞ χ₀) : SmoothFunction Jt Space (cutoff₁ B θ χ₀) := by
  refine function_of_contDiff (ContDiffOn.congr (f := fun q : ℝ × Space =>
    fderiv ℝ χ₀ q.2 (PhaseSlab.normal B.phase q θ)) ?_ fun q hq => (cutoff₁_eq hχ hq.1).2)
  exact ((hχ.fderiv_right (m := ∞) (by simp)).comp contDiff_snd).contDiffOn.clm_apply
    (Buffer.vector_contDiff (Buffer.smooth_N B.phase θ)).snd

/-! ### Bounds by the comparison constant -/

private theorem cartesian_derivative (f : Space → ℝ) (x v : Space) :
    mvfderiv 𝓘(ℝ,Space) f x v = fderiv ℝ f x v :=
  congrArg (fun L : Space →L[ℝ] ℝ => L v) mfderiv_eq_fderiv

section Bounds
variable (hp : p.1 ∈ Icc 0 S)
include hp

/-- The inverse metric bound on covectors: `|∇f| ≤ √K |∂_xf|`. -/
theorem grad_length_le (f : ℝ × Space → ℝ) : B.slab.length p (B.slab.grad p f) ≤
    √K * ‖fderiv ℝ (fun x => f (p.1,x)) p.2‖ := by
  set w := B.slab.grad p f with hw
  have h₀ : 0 ≤ B.slab.length p w := Real.sqrt_nonneg _
  have h₁ : B.slab.length p w ^ 2 = fderiv ℝ (fun x => f (p.1,x)) p.2 w := by
    rw [Buffer.length_eq_sqrt,Real.sq_sqrt (PhaseSlab.slice_nonneg hp _)]
    exact (B.slab.grad_pair hp f w).trans (cartesian_derivative _ _ _)
  have h₂ : B.slab.length p w ^ 2 ≤
      √K * ‖fderiv ℝ (fun x => f (p.1,x)) p.2‖ * B.slab.length p w := by
    rw [h₁]
    refine (Real.le_norm_self _).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    refine (mul_le_mul_of_nonneg_left (B.norm_le_length hp p.2 w) (norm_nonneg _)).trans_eq ?_
    change _ * (√K * B.slab.length p w) = _
    ring
  rcases h₀.eq_or_lt with h | h
  · rw [← h]
    positivity
  · rw [sq] at h₂
    exact le_of_mul_le_mul_right h₂ h

/-- `|N| ≤ √K` for the Euclidean length. -/
theorem normal_norm_le : ‖PhaseSlab.normal B.phase p θ‖ ≤ √K := by
  have h := B.norm_le_length hp p.2 (PhaseSlab.normal B.phase p θ)
  rwa [show B.slab.length (p.1,p.2) (PhaseSlab.normal B.phase p θ) = 1 from
    Buffer.normal_length_one hp,mul_one] at h

/-- `|∇_vN| ≤ |∇N||v|`. -/
theorem turn_apply_le (v : Space) : B.slab.length p (PhaseSlab.covE B.slab p
    (fun q => PhaseSlab.normal B.phase q θ) ((0:ℝ),v)) ≤
      ordinaryLength B.phase θ .gradN p * B.slab.length p v := by
  set w := PhaseSlab.covE B.slab p (fun q => PhaseSlab.normal B.phase q θ) ((0:ℝ),v) with hw
  have h₀ : 0 ≤ B.slab.length p w := Real.sqrt_nonneg _
  have h₁ := Optical.CapProducts.value_le B.slab hp
    (two ((PhaseSlab.observer B.slab p).comp (gradN B.phase θ p))) ![((0:ℝ),v),((0:ℝ),w)]
  rw [Fin.prod_univ_two] at h₁
  have h₂ : two ((PhaseSlab.observer B.slab p).comp (gradN B.phase θ p))
      ![((0:ℝ),v),((0:ℝ),w)] = B.slab.length p w ^ 2 := by
    rw [← PhaseSlab.vsize_slice B.slab hp,PhaseSlab.vsize_sq B.slab hp]
    rfl
  rw [h₂,Real.norm_of_nonneg (sq_nonneg _)] at h₁
  change _ ≤ ordinaryLength B.phase θ .gradN p * (PhaseSlab.vsize B.slab p ((0:ℝ),v) *
    PhaseSlab.vsize B.slab p ((0:ℝ),w)) at h₁
  rw [PhaseSlab.vsize_slice B.slab hp,PhaseSlab.vsize_slice B.slab hp,← mul_assoc,sq] at h₁
  rcases h₀.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg (ordinaryLength_nonneg B.phase θ _ p) (Real.sqrt_nonneg _)
  · exact le_of_mul_le_mul_right h₁ h

/-- `|∇_vN| ≤ K|∇N||v|` for the Euclidean lengths. -/
theorem turn_norm_le (v : Space) : ‖PhaseSlab.covE B.slab p
    (fun q => PhaseSlab.normal B.phase q θ) ((0:ℝ),v)‖ ≤
      K * ordinaryLength B.phase θ .gradN p * ‖v‖ := by
  have hn := ordinaryLength_nonneg B.phase θ .gradN p
  refine (B.norm_le_length hp p.2 _).trans ((mul_le_mul_of_nonneg_left
    ((turn_apply_le hp v).trans (mul_le_mul_of_nonneg_left (B.length_le hp p.2 v) hn))
      (Real.sqrt_nonneg K)).trans_eq ?_)
  have h := Real.mul_self_sqrt B.Λ_pos.le
  calc
    _ = √K * √K * ordinaryLength B.phase θ .gradN p * ‖v‖ := by ring
    _ = _ := by rw [h]

/-- The Christoffel coefficients of a slice are bounded by `(3/2)K|∂_xg_t|`. -/
theorem christoffel_slice_le : ‖christoffel (fun x => B.slab.slice (p.1,x)) p.2‖ ≤
    3/2 * K * slopeLength (fun x => B.slab.slice (p.1,x)) p.2 := by
  have hd : DifferentiableAt ℝ (fun x => B.slab.slice (p.1,x)) p.2 :=
    (B.slice_smooth.spatial hp).differentiable (by simp) p.2
  refine (Buffer.christoffel_norm B.Λ_pos (PhaseSlab.slice_invertible hp)
    (B.lower p.1 hp p.2)).trans (mul_le_mul_of_nonneg_left (fderiv_le_slope hd) ?_)
  have := B.Λ_pos
  positivity

/-- The Cartesian derivative of `C₁`. The metric gradient and `∇N` come with the factor `dχ₀`. -/
theorem cutoff₁_slope_le (hχ : ContDiff ℝ ∞ χ₀) :
    ‖fderiv ℝ (fun x => cutoff₁ B θ χ₀ (p.1,x)) p.2‖ ≤ ‖fderiv ℝ (fderiv ℝ χ₀) p.2‖ * √K +
      ‖fderiv ℝ χ₀ p.2‖ * (K * ordinaryLength B.phase θ .gradN p +
        3/2 * K * slopeLength (fun x => B.slab.slice (p.1,x)) p.2 * √K) := by
  have hK := B.Λ_pos
  have hn := ordinaryLength_nonneg B.phase θ .gradN p
  have hs : 0 ≤ slopeLength (fun x => B.slab.slice (p.1,x)) p.2 := Real.sqrt_nonneg _
  have hN := normal_norm_le (B := B) (θ := θ) hp
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h : fderiv ℝ (fun x => cutoff₁ B θ χ₀ (p.1,x)) p.2 v =
      diff Jt (cutoff₁ B θ χ₀) p ((0:ℝ),v) :=
    ((PhaseSlab.diff_slice (cutoff₁_smooth hχ) hp B.slab v).trans
      (cartesian_derivative _ _ _)).symm
  rw [h,cutoff₁_diff hχ hp,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine ((fderiv ℝ (fderiv ℝ χ₀) p.2).le_opNorm₂ v _).trans ?_
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ χ₀) p.2‖ * ‖v‖ * √K := by gcongr
      _ = _ := by ring
  · refine ((fderiv ℝ χ₀ p.2).le_opNorm _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    rw [add_mul]
    refine add_le_add (turn_norm_le hp v) ?_
    refine ((christoffel (fun x => B.slab.slice (p.1,x)) p.2).le_opNorm₂ v _).trans ?_
    have hc := christoffel_slice_le (B := B) hp
    calc
      _ ≤ 3/2 * K * slopeLength (fun x => B.slab.slice (p.1,x)) p.2 * ‖v‖ * √K := by gcongr
      _ = _ := by ring

end Bounds
end Coefficients

/-! ### The two coefficients -/

/-- **Lemma** `st:fd140-1:cutoff-coefficients`. Let `χ₀` be smooth with support in a closed ball and
Cartesian derivatives of order at most two bounded by `K`, and let `|∂_xg_t| + |∇N| ≤ K` wherever
`dχ₀ ≠ 0`. Then `C₁ = NC₀` and `|C_i| + |∇C_i| ≤ C_b(K) 1` on the closed slab, with the indicator of
the product of `[0,S]` with the ball. -/
theorem cutoff_coefficients {K : ℝ} (hK : 1 ≤ K) : ∃ c : ℝ, 0 < c ∧
    ∀ {S : ℝ} (B : BufferSlab S K) (θ : Sphere) {χ₀ : Space → ℝ} {x₀ : Space} {r : ℝ},
      ContDiff ℝ ∞ χ₀ → tsupport χ₀ ⊆ closedBall x₀ r → (∀ x, |χ₀ x| ≤ K) →
      (∀ x i, |fderiv ℝ χ₀ x (axis i)| ≤ K) →
      (∀ x i j, |fderiv ℝ (fun y => fderiv ℝ χ₀ y (axis j)) x (axis i)| ≤ K) →
      (∀ p : ℝ × Space, p.1 ∈ Icc 0 S → fderiv ℝ χ₀ p.2 ≠ 0 →
        slopeLength (fun y => B.slab.slice (p.1,y)) p.2 + ordinaryLength B.phase θ .gradN p ≤ K) →
      ∀ p : ℝ × Space, p.1 ∈ Icc 0 S →
        cutoff₁ B θ χ₀ p =
          diff (Time.Domain.closedInterval B.pos) (cutoff₀ χ₀) p (B.phase.N p θ) ∧
        |cutoff₀ χ₀ p| + B.slab.length p (B.slab.grad p (cutoff₀ χ₀)) ≤
          c * (Icc 0 S ×ˢ closedBall x₀ r).indicator 1 p ∧
        |cutoff₁ B θ χ₀ p| + B.slab.length p (B.slab.grad p (cutoff₁ B θ χ₀)) ≤
          c * (Icc 0 S ×ˢ closedBall x₀ r).indicator 1 p := by
  have hK₀ : 0 < K := one_pos.trans_le hK
  refine ⟨11 * K ^ 4,by positivity,fun {S} B θ {χ₀ x₀ r} hχ hsupp h₀ h₁ h₂ hg p hp => ?_⟩
  refine ⟨(cutoff₁_eq hχ hp).1,?_⟩
  have hs : 0 ≤ slopeLength (fun y => B.slab.slice (p.1,y)) p.2 := Real.sqrt_nonneg _
  have hn := ordinaryLength_nonneg B.phase θ .gradN p
  have g₀ := grad_length_le (B := B) hp (cutoff₀ χ₀)
  have g₁ := grad_length_le (B := B) hp (cutoff₁ B θ χ₀)
  have e₀ : fderiv ℝ (fun x => cutoff₀ χ₀ (p.1,x)) p.2 = fderiv ℝ χ₀ p.2 := rfl
  rw [e₀] at g₀
  have g₂ := cutoff₁_slope_le (B := B) (θ := θ) hp hχ
  have e₁ : |cutoff₁ B θ χ₀ p| ≤ ‖fderiv ℝ χ₀ p.2‖ * √K := by
    rw [(cutoff₁_eq hχ hp).2]
    exact ((fderiv ℝ χ₀ p.2).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (normal_norm_le hp) (norm_nonneg _))
  by_cases hx : p.2 ∈ closedBall x₀ r
  · rw [indicator_of_mem (show p ∈ Icc 0 S ×ˢ closedBall x₀ r from ⟨hp,hx⟩),Pi.one_apply,mul_one]
    have hd : ‖fderiv ℝ χ₀ p.2‖ ≤ 2 * K := covector_norm_le hK₀.le (h₁ p.2)
    have hdd : ‖fderiv ℝ (fderiv ℝ χ₀) p.2‖ ≤ 4 * K := by
      refine form_norm_le hK₀.le fun i j => ?_
      have hs : DifferentiableAt ℝ (fderiv ℝ χ₀) p.2 :=
        (hχ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p.2
      have h := (hs.hasFDerivAt.clm_apply (hasFDerivAt_const (axis j) p.2)).fderiv
      have h' := h₂ p.2 i j
      rw [h] at h'
      simpa using h'
    have hq : √K ≤ K := Real.sqrt_le_iff.mpr ⟨hK₀.le,by nlinarith⟩
    have hq₁ : 1 ≤ √K := Real.one_le_sqrt.mpr hK
    have hqq : √K * √K = K := Real.mul_self_sqrt hK₀.le
    have p₁ : K ≤ K ^ 3 := le_self_pow₀ hK (by norm_num)
    have p₂ : K ^ 2 ≤ K ^ 4 := pow_le_pow_right₀ hK (by norm_num)
    have p₃ : K ≤ K ^ 4 := le_self_pow₀ hK (by norm_num)
    have g₃ : ‖fderiv ℝ (fun x => cutoff₁ B θ χ₀ (p.1,x)) p.2‖ ≤ 9 * K ^ 3 * √K := by
      have h₃ : ‖fderiv ℝ χ₀ p.2‖ * (K * ordinaryLength B.phase θ .gradN p +
          3/2 * K * slopeLength (fun x => B.slab.slice (p.1,x)) p.2 * √K) ≤ 5 * K ^ 3 * √K := by
        by_cases hz : fderiv ℝ χ₀ p.2 = 0
        · rw [norm_eq_zero.mpr hz,zero_mul]
          positivity
        · have h := hg p hp hz
          have hN : ordinaryLength B.phase θ .gradN p ≤ K := by linarith
          have hG : slopeLength (fun x => B.slab.slice (p.1,x)) p.2 ≤ K := by linarith
          calc
            _ ≤ 2 * K * (K * K + 3/2 * K * K * √K) := by gcongr
            _ = 2 * K ^ 3 * 1 + 3 * K ^ 3 * √K := by ring
            _ ≤ 2 * K ^ 3 * √K + 3 * K ^ 3 * √K := by gcongr
            _ = _ := by ring
      calc
        _ ≤ 4 * K * √K + 5 * K ^ 3 * √K :=
          g₂.trans (add_le_add (mul_le_mul_of_nonneg_right hdd (Real.sqrt_nonneg K)) h₃)
        _ ≤ 4 * K ^ 3 * √K + 5 * K ^ 3 * √K := by gcongr
        _ = _ := by ring
    constructor
    · calc
        _ ≤ K + √K * (2 * K) := add_le_add (h₀ p.2) (g₀.trans (by gcongr))
        _ ≤ K + K * (2 * K) := by gcongr
        _ = K + 2 * K ^ 2 := by ring
        _ ≤ 11 * K ^ 4 := by linarith [pow_pos hK₀ 4]
    · calc
        _ ≤ 2 * K * √K + √K * (9 * K ^ 3 * √K) :=
          add_le_add (e₁.trans (by gcongr)) (g₁.trans (by gcongr))
        _ = 2 * K * √K + 9 * K ^ 3 * (√K * √K) := by ring
        _ ≤ 2 * K * K + 9 * K ^ 3 * (√K * √K) := by gcongr
        _ = 2 * K ^ 2 + 9 * K ^ 4 := by
          rw [hqq]
          ring
        _ ≤ 11 * K ^ 4 := by linarith
  · have h : p.2 ∉ tsupport χ₀ := fun h => hx (hsupp h)
    have z₀ : cutoff₀ χ₀ p = 0 := (image_eq_zero_of_notMem_tsupport h : χ₀ p.2 = 0)
    have z₁ : ‖fderiv ℝ χ₀ p.2‖ = 0 := norm_eq_zero.mpr (fderiv_of_notMem_tsupport ℝ h)
    have z₃ : fderiv ℝ (fderiv ℝ χ₀) p.2 = 0 :=
      fderiv_of_notMem_tsupport ℝ fun h' => h (tsupport_fderiv_subset ℝ h')
    have z₂ : ‖fderiv ℝ (fderiv ℝ χ₀) p.2‖ = 0 := by
      rw [z₃]
      exact ContinuousLinearMap.opNorm_zero
    rw [z₁,z₂,zero_mul,zero_mul,add_zero] at g₂
    rw [z₁,mul_zero] at g₀
    rw [z₁,zero_mul] at e₁
    have g₄ : ‖fderiv ℝ (fun x => cutoff₁ B θ χ₀ (p.1,x)) p.2‖ = 0 :=
      le_antisymm g₂ (norm_nonneg _)
    rw [g₄,mul_zero] at g₁
    rw [indicator_of_notMem (fun h' : p ∈ Icc 0 S ×ˢ closedBall x₀ r => hx h'.2),mul_zero,z₀,
      abs_zero,zero_add]
    exact ⟨g₀,by linarith⟩

end Curvature.FIO.Face
