import Curvature.Aggregation.SignedPrefix.Basic
import Curvature.Geometry.SlabMetric.Basic
import Curvature.Optical.Buffer.Angular.PhaseBox

/-!
# The wave operator of the phase of a signed prefix

Definition `st:zp-s136:signed-prefix`, the identities of its proof. On the closed product the clock
has squared inverse length `-n⁻²`, spacelike levels and only the two time faces as boundary. At
each angle `grad u = -aL`, `div L = τ + L(log b)` and `La = -aL(log b)`. Hence `c = □u = -aτ`, up
to both time faces, and the amplitude of the spectral integrals is `af = -χ₀cβ^r`.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (box_basis box_phase exists_adapted function_contDiff hessian hessian_phase
  lapse_contDiff side_unique)
open Optical.NormalizedPhase.Interval (dι incl incl_mem)
open Optical.NormalizedPhase.Product (cutClock)
open Optical.PhaseSlab (du_pair metric_slice)
open Optical.Slab (side)
open Optical.SlabCalculus (box)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "𝓐" => Optical.NormalizedPhase.Interval.model

section Slab

variable {J : Time.Domain} (D : NormalSlab J Space Space)

/-- The metric `-n²dt² + g_t` of a normal slab as a metric on the manifold `J × ℝ³` with its time
faces. -/
def normalMetric : Curvature.SlabMetric J where
  n := D.n
  h := D.slice
  smooth_n := TransportCap.lapse_regular D
  smooth_h := TransportCap.slice_regular D
  n_pos hp := D.positive _ hp.1 _
  h_symm hp v w := (D.riemannian _ hp.1).symm _ v w
  h_pos hp v hv := (D.riemannian _ hp.1).positive _ v hv

theorem normalMetric_eq (p : ℝ × Space) : (normalMetric D).metric p = D.metric p :=
  ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v =>
    ((normalMetric D).metric_apply p u v).trans (metric_slice D u v).symm

/-- The product clock. Its squared inverse length is `-n⁻²`, its levels are spacelike and the
boundary of the product consists of the two time faces. -/
theorem product_clock {S : ℝ} (hS : 0 < S)
    (D : NormalSlab (Time.Domain.closedInterval hS) Space Space) :
    (∀ q, clockSquare 𝓐 (normalMetric D).field (cutClock (Time.Domain.closedInterval hS)) q =
      -((D.n (incl q))⁻¹) ^ 2) ∧
    (∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ v : Space, v ≠ 0 → 0 < D.metric p (0,v) (0,v)) ∧
    ∀ q : Time.Domain.closedInterval hS × Space,
      (𝓐).IsBoundaryPoint q ↔ q.1.val = 0 ∨ q.1.val = S := by
  refine ⟨(normalMetric D).clock_square,fun p hp v hv => ?_,fun q => ?_⟩
  · rw [metric_slice,mul_zero,zero_add]
    exact (D.riemannian _ hp).positive _ v hv
  · have h1 := (normalMetric D).temporal.interior q
    have h2 : interior (Time.Domain.closedInterval hS).carrier = Ioo 0 S := interior_Icc
    have h3 : q.1.val ∈ Icc 0 S := q.1.property
    rw [h2] at h1
    change _ ↔ q.1.val ∈ Ioo 0 S at h1
    rw [← not_iff_not,← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,h1]
    constructor
    · rintro ⟨h4,h5⟩ (h6 | h6)
      · exact h4.ne' h6
      · exact h5.ne h6
    · intro h4
      push Not at h4
      exact ⟨lt_of_le_of_ne h3.1 h4.1.symm,lt_of_le_of_ne h3.2 h4.2⟩

variable {D} (P : SpherePhase D) (θ : Sphere)

/-- `grad u = -aL` on the closed product, with `a = b⁻¹`. -/
theorem phase_gradient (q : J × Space) :
    dι q (gradient 𝓐 (normalMetric D).field (P.phase θ ∘ incl) q) =
      -((P.b (incl q) θ)⁻¹ • P.L (incl q) θ) := by
  have hp : (incl q).1 ∈ J.carrier := q.1.property
  have hF : DifferentiableWithinAt ℝ (P.phase θ) (side J.carrier Space) (incl q) :=
    ((function_contDiff (P.smooth_phase (mem_univ θ))) _
      ⟨hp,mem_univ _⟩).differentiableWithinAt (by simp)
  refine SlabMetric.restrict_gradient (P := normalMetric D) hF fun Y => ?_
  rw [normalMetric_eq,map_neg,map_smul]
  exact (du_pair P hp (mem_univ θ) Y).symm

variable {p : ℝ × Space} (hp : p.1 ∈ J.carrier)
include hp

/-- `Ya = -aY(log b)` for `a = b⁻¹`. -/
theorem inverse_lapse_deriv (Y : ℝ × Space) : diff J (fun q => (P.b q θ)⁻¹) p Y =
    -((P.b p θ)⁻¹ * diff J (fun q => Real.log (P.b q θ)) p Y) := by
  have hq : p ∈ side J.carrier Space := ⟨hp,mem_univ _⟩
  have hb : P.b p θ ≠ 0 := (P.b_pos hp (mem_univ θ)).ne'
  have h1 := (((lapse_contDiff P θ) p hq).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h2 : diff J (fun q => (P.b q θ)⁻¹) p Y =
      -(P.b p θ ^ 2)⁻¹ * diff J (fun q => P.b q θ) p Y :=
    DFunLike.congr_fun (((hasDerivAt_inv hb).comp_hasFDerivWithinAt p h1).fderivWithin
      (side_unique J p hq)) Y
  have h3 : diff J (fun q => Real.log (P.b q θ)) p Y =
      (P.b p θ)⁻¹ * diff J (fun q => P.b q θ) p Y :=
    DFunLike.congr_fun ((h1.log hb).fderivWithin (side_unique J p hq)) Y
  rw [h2,h3]
  field_simp

omit hp in
/-- The coordinates in an orthonormal basis of a nondegenerate form. -/
theorem orthonormal_coordinate {b : Basis (Fin 4) ℝ (ℝ × Space)} {ε : Fin 4 → ℝ}
    (hε : ∀ i, ε i * ε i = 1) (hb : ∀ i j, D.metric p (b i) (b j) = if i = j then ε i else 0)
    (v : ℝ × Space) (i : Fin 4) : b.repr v i = ε i * D.metric p v (b i) := by
  have h : D.metric p v (b i) = b.repr v i * ε i := by
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum,sum_apply,Finset.sum_eq_single i]
    · rw [map_smul,smul_apply,hb,if_pos rfl,smul_eq_mul]
    · intro j _ hj
      rw [map_smul,smul_apply,hb,if_neg hj,smul_zero]
    · exact fun h => absurd (Finset.mem_univ i) h
  rw [h]
  linear_combination (-(b.repr v i)) * hε i

/-- The null divergence `div L = tr DL = τ + L(log b)` on the closed slab. -/
theorem null_divergence :
    LinearMap.trace ℝ (ℝ × Space) (D.cov p fun q => P.L q θ).toLinearMap =
      Optical.PhaseSlab.tau P p θ + diff J (fun q => Real.log (P.b q θ)) p (P.L p θ) := by
  obtain ⟨b,hb⟩ := exists_adapted hp P θ
  have hL := P.laws hp (mem_univ θ)
  have h₁ : D.metric p (D.T p) (b 1) = 0 := (P.mem_plane.mp (hb.pair.mem 0)).1
  have h₂ : D.metric p (D.T p) (b 2) = 0 := (P.mem_plane.mp (hb.pair.mem 1)).1
  have n₁ : D.metric p (P.N p θ) (b 1) = 0 := (P.mem_plane.mp (hb.pair.mem 0)).2
  have n₂ : D.metric p (P.N p θ) (b 2) = 0 := (P.mem_plane.mp (hb.pair.mem 1)).2
  have hTT : D.metric p (D.T p) (D.T p) = -1 := hL.TT
  have hNN : D.metric p (P.N p θ) (P.N p θ) = 1 := hL.NN
  have hTN : D.metric p (D.T p) (P.N p θ) = 0 := hL.TN
  have hs (X Y : ℝ × Space) : D.metric p X Y = D.metric p Y X := hL.symm X Y
  have e₁₁ : D.metric p (b 1) (b 1) = 1 := hb.pair.pair 0 0
  have e₁₂ : D.metric p (b 1) (b 2) = 0 := hb.pair.pair 0 1
  have e₂₂ : D.metric p (b 2) (b 2) = 1 := hb.pair.pair 1 1
  let ε : Fin 4 → ℝ := ![-1,1,1,1]
  have hB : ∀ i k, D.metric p (b i) (b k) = if i = k then ε i else 0 := by
    intro i k
    fin_cases i <;> fin_cases k <;>
      simp [ε,hb.time,hb.normal,hTT,hNN,hTN,h₁,h₂,n₁,n₂,e₁₁,e₁₂,e₂₂,hs _ (D.T p),
        hs _ (P.N p θ),hs (b 2) (b 1)]
  have hε : ∀ i, ε i * ε i = 1 := fun i => by fin_cases i <;> simp [ε]
  have hu : ContDiffOn ℝ ∞ (P.phase θ) (side J.carrier Space) :=
    function_contDiff (P.smooth_phase (mem_univ θ))
  let a : ℝ := (P.b p θ)⁻¹
  have ha : a ≠ 0 := inv_ne_zero (P.b_pos hp (mem_univ θ)).ne'
  let DL : ℝ × Space →L[ℝ] ℝ × Space := D.cov p fun q => P.L q θ
  have h3 : LinearMap.trace ℝ (ℝ × Space) DL.toLinearMap =
      ∑ i, ε i * D.metric p (DL (b i)) (b i) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b,Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
    exact orthonormal_coordinate hε hB _ i
  have h4 : ∑ i, ε i * (diff J (fun q => (P.b q θ)⁻¹) p (b i) * D.metric p (P.L p θ) (b i)) =
      diff J (fun q => (P.b q θ)⁻¹) p (P.L p θ) := by
    conv_rhs => rw [← b.sum_repr (P.L p θ),map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,orthonormal_coordinate hε hB,smul_eq_mul]
    ring
  have h5 : box D (P.phase θ) p = -(diff J (fun q => (P.b q θ)⁻¹) p (P.L p θ) +
      a * ∑ i, ε i * D.metric p (DL (b i)) (b i)) := by
    rw [box_basis hu hp b hε hB,← h4,Finset.mul_sum,← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hessian_phase P θ hp]
    change ε i * -(_ + a * D.metric p (DL (b i)) (b i)) = _
    ring
  have h6 : box D (P.phase θ) p = -(a * Optical.PhaseSlab.tau P p θ) := box_phase P θ hp
  have h7 := inverse_lapse_deriv P θ hp (P.L p θ)
  change LinearMap.trace ℝ (ℝ × Space) DL.toLinearMap = _
  rw [h3]
  refine mul_left_cancel₀ ha ?_
  change diff J (fun q => (P.b q θ)⁻¹) p (P.L p θ) = -(a * _) at h7
  linear_combination h5 - h6 - h7

/-- `□u = -La - a(τ + L(log b)) = -aτ` on the closed slab. -/
theorem wave_phase :
    box D (P.phase θ) p = -diff J (fun q => (P.b q θ)⁻¹) p (P.L p θ) -
      (P.b p θ)⁻¹ * LinearMap.trace ℝ (ℝ × Space) (D.cov p fun q => P.L q θ).toLinearMap ∧
    box D (P.phase θ) p = -((P.b p θ)⁻¹ * Optical.PhaseSlab.tau P p θ) := by
  have h : box D (P.phase θ) p = -((P.b p θ)⁻¹ * Optical.PhaseSlab.tau P p θ) := box_phase P θ hp
  refine ⟨?_,h⟩
  rw [h,null_divergence P θ hp,inverse_lapse_deriv P θ hp]
  ring

end Slab

namespace SignedPrefix

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η)
    {x : ℝ × Space}

/-- The scalar `c = □u` of the chosen phase. -/
def wave (x : ℝ × Space) (θ : Sphere) : ℝ := box X.datum.slab (X.phase.phase θ) x

/-- `c = -aτ` on the closed slab. -/
theorem wave_eq (hx : x.1 ∈ Icc 0 S) (θ : Sphere) :
    X.wave x θ = -((X.b x θ)⁻¹ * X.tau x θ) := (wave_phase X.phase θ hx).2

/-- `af = -χ₀cβ^r` in every spectral integral, including the time faces. -/
theorem amplitude_wave (hx : x.1 ∈ Icc 0 S) (r : ℕ) (θ : Sphere) :
    X.amplitude r x θ = -(C.χ₀ x.2 * X.wave x θ * (X.b x θ - 1) ^ r) := by
  rw [X.wave_eq hx,amplitude,f]
  ring

end SignedPrefix

end Curvature.Aggregation
