import Curvature.Optical.Buffer.Angular.NormalColumns
import Curvature.Optical.Buffer.Angular.ShearGradient
import Curvature.Optical.Buffer.TargetPhase
import Curvature.Optical.PhaseSlab.AngularLengths
import Curvature.Optical.PhaseSlab.MetricRule

/-!
# The spatial differential of the round Hessian of the phase

Step 2 of `st:fd115-1:normal-derivatives`, pointwise part. With `𝓗 = ∇^σd_ωu`, `p = d_ωb` and
`C = Π∇^σW` one has `d𝓗_ab = -b⁻¹g(C_ab,·)+b⁻²(p_a g(W_b,·)+p_b g(W_a,·))` on the screen, since the
second angular derivative of `b⁻¹` multiplies N. Hence `|C_ab|` and `|d_P𝓗_ab|` bound each other up
to `|p|`.
-/

open Filter IsManifold Module Set Manifold
open scoped ContDiff ENNReal Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form)
open Dispersive (angularD)
open Slab (side)

set_option synthInstance.maxSize 2048

namespace PhaseSlab

variable {J : Time.Domain} {D : NormalSlab J Space Space} (P : SpherePhase D) {p : ℝ × Space}
    {θ : Sphere}

/-- The differential of `(∇^σd_ωu)_ab` on vectors of the slice orthogonal to N. -/
theorem hessian_screen (hp : p.1 ∈ J.carrier) (a c : planeAt θ) {V : Space}
    (hV : D.slice p (normal P p θ) V = 0) : diff J (angularHess P θ a c) p ((0:ℝ),V) =
      -((P.b p θ)⁻¹ * D.slice p (normalC P p θ a c) V) + (P.b p θ ^ 2)⁻¹ *
        (angularD (fun ν => P.b p ν) θ a * D.slice p (normalD P p θ c) V +
          angularD (fun ν => P.b p ν) θ c * D.slice p (normalD P p θ a) V) := by
  have hb := lapse_smooth P hp (mem_univ θ)
  have hb₀ := (P.b_pos hp (mem_univ θ)).ne'
  have hN := normal_smooth P hp (mem_univ θ)
  have hi : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun ν => (P.b p ν)⁻¹) θ := hb.inv₀ hb₀
  have hd (e : planeAt θ) : angularD (fun ν => (P.b p ν)⁻¹) θ e =
      -((P.b p θ ^ 2)⁻¹ * angularD (fun ν => P.b p ν) θ e) :=
    angularD_inv (hb.mdifferentiableAt (by simp)) hb₀ e
  let L : Space →L[ℝ] ℝ := -((D.slice p).flip V)
  have hL (v : Space) : L v = -D.slice p v V := rfl
  have he : (fun ν => ContinuousLinearMap.apply ℝ ℝ ((0:ℝ),V) (diff (E := Space) J (P.phase ν) p)) =
      fun ν => L ((P.b p ν)⁻¹ • normal P p ν) := funext fun ν => by
    have hν := (P.b_pos hp (mem_univ ν)).ne'
    change diff J (P.phase ν) p ((0:ℝ),V) = -D.slice p ((P.b p ν)⁻¹ • normal P p ν) V
    rw [diff_slice (smooth_phase P (mem_univ ν)) hp D,map_smul,_root_.smul_apply,normal_pair P hp,
      smul_eq_mul,mul_neg,neg_neg,inv_mul_cancel_left₀ hν]
    rfl
  have hC : D.slice p (normalH P p θ a c) V = D.slice p (normalC P p θ a c) V := by
    change _ = D.slice p (normalH P p θ a c - D.slice p (normalH P p θ a c) (normal P p θ) •
      normal P p θ) V
    rw [map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,hV,smul_zero,sub_zero]
  refine (congrArg (fun A₀ : (ℝ × Space) →L[ℝ] ℝ => A₀ ((0:ℝ),V)) (diff_roundH P hp a c)).trans ?_
  refine (roundH_clm (ContinuousLinearMap.apply ℝ ℝ ((0:ℝ),V)) (diff_smooth_angle P hp θ)
    a c).symm.trans ?_
  have hs : roundH (fun ν => L ((P.b p ν)⁻¹ • normal P p ν)) θ a c =
      L (roundH (fun ν => (P.b p ν)⁻¹ • normal P p ν) θ a c) := roundH_clm L (hi.smul hN) a c
  rw [he]
  refine hs.trans ?_
  rw [roundH_smul hi hN,hd,hd]
  rw [hL]
  simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,hV,smul_eq_mul,mul_zero,add_zero]
  change -((P.b p θ)⁻¹ * D.slice p (normalH P p θ a c) V +
    (_ * D.slice p (normalD P p θ c) V + _ * D.slice p (normalD P p θ a) V)) = _
  rw [hC]
  ring

end PhaseSlab

namespace Buffer

open PhaseSlab (angularHess covE diff_slice normalC)

section Slice

variable {J : Time.Domain} {D : NormalSlab J Space Space} {p : ℝ × Space} (hp : p.1 ∈ J.carrier)
include hp

/-- `|df(V)| ≤ |∇f||V|` on slice vectors. -/
theorem diff_grad_le {f : ℝ × Space → ℝ} (hf : SmoothFunction J Space f) (V : Space) :
    |diff J f p ((0:ℝ),V)| ≤ D.length p (D.grad p f) * D.length p V := by
  rw [diff_slice hf hp D,← D.grad_pair hp f V]
  exact slice_abs_le hp _ _

/-- The Hilbert--Schmidt length bounds the operator norm. -/
theorem sliceLength_apply (A₀ : Space →L[ℝ] Space) (v : Space) :
    D.length p (A₀ v) ≤ sliceLength D p A₀ * D.length p v := by
  obtain ⟨b,hb⟩ := PhaseSlab.exists_slice_frame D hp
  have h₀ := PhaseSlab.slice_nonneg (D := D) hp
  have ho (i j : Fin 3) : D.slice p (b i) (b j) = if i = j then 1 else 0 := by
    have h := hb i j
    simpa [Matrix.one_apply] using h
  have hv : D.slice p v v = ∑ i, b.repr v i ^ 2 := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,ho]
    exact Finset.sum_congr rfl fun i _ => by simp [sq]
  have h₁ : D.length p (A₀ v) ≤ ∑ i, |b.repr v i| * D.length p (A₀ (b i)) := by
    conv_lhs => rw [← b.sum_repr v,map_sum]
    have hs : ∀ s : Finset (Fin 3), D.length p (∑ i ∈ s, A₀ (b.repr v i • b i)) ≤
        ∑ i ∈ s, |b.repr v i| * D.length p (A₀ (b i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty,Finset.sum_empty,length_eq_sqrt,map_zero,Real.sqrt_zero]
      | insert i s hi ih =>
        rw [Finset.sum_insert hi,Finset.sum_insert hi]
        refine (PhaseSlab.length_add_le hp _ _).trans (add_le_add ?_ ih)
        rw [map_smul,PhaseSlab.length_smul]
    exact hs _
  refine h₁.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_)
  rw [mul_comm]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine (Real.sqrt_eq_iff_eq_sq (Finset.sum_nonneg fun i _ => sq_nonneg _)
      (sliceLength_nonneg _)).mpr ?_
    rw [sliceLength_sq hp hb]
    exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (h₀ _)
  · rw [length_eq_sqrt,hv]
    simp only [sq_abs]

end Slice

namespace BufferSlab

variable {S Λ : ℝ} (B : BufferSlab S Λ) {θ : Sphere} {p : ℝ × Space}

local notation "Jt" => Time.Domain.closedInterval B.pos

variable (h₂ : B.Charts 2) (hp : p.1 ∈ Icc 0 S)
include h₂ hp

theorem lapse_half : 0 < B.b p θ ∧ (B.b p θ)⁻¹ ≤ 2 ∧ B.b p θ ≤ 2 := by
  have h := h₂.b_mem p.1 hp p.2 θ
  have h₀ : (0:ℝ) < 2⁻¹ := by norm_num
  exact ⟨h₀.trans_le h.1,inv_le_of_inv_le₀ two_pos h.1,h.2⟩

/-- `|W[e]| ≤ 2` for unit vectors. -/
theorem column_length_le {e : planeAt θ} (he : ‖e‖ = 1) : B.slab.length p (B.dN p θ e) ≤ 2 := by
  refine Real.sqrt_le_iff.mpr ⟨zero_le_two,?_⟩
  have h := h₂.G_upper p.1 hp p.2 θ e
  rw [he,one_pow,mul_one] at h
  exact h.trans (by norm_num)

variable {a c : planeAt θ} (ha : ‖a‖ = 1) (hc : ‖c‖ = 1)
include ha hc

/-- The part of `d𝓗_ab` with the angular derivative of the lapse. -/
theorem lapse_part_le (V : Space) :
    |B.db p θ a * B.slab.slice p (B.dN p θ c) V + B.db p θ c * B.slab.slice p (B.dN p θ a) V| ≤
      4 * ‖B.db p θ‖ * B.slab.length p V := by
  have hV : 0 ≤ B.slab.length p V := Real.sqrt_nonneg _
  have h (e f : planeAt θ) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) :
      |B.db p θ e * B.slab.slice p (B.dN p θ f) V| ≤ 2 * ‖B.db p θ‖ * B.slab.length p V := by
    rw [abs_mul]
    have h₁ : |B.db p θ e| ≤ ‖B.db p θ‖ := by
      have := (B.db p θ).le_opNorm e
      rwa [he,mul_one] at this
    have h₃ := (slice_abs_le (D := B.slab) hp (B.dN p θ f) V).trans
      (mul_le_mul_of_nonneg_right (B.column_length_le h₂ hp hf) hV)
    calc _ ≤ ‖B.db p θ‖ * (2 * B.slab.length p V) :=
          mul_le_mul h₁ h₃ (abs_nonneg _) (B.db p θ).opNorm_nonneg
      _ = _ := by ring
  exact (abs_add_le _ _).trans ((add_le_add (h a c ha hc) (h c a hc ha)).trans_eq (by ring))

/-- `|d𝓗_ab(V)| ≤ (2|C_ab|+16|p|)|V|` on the screen. -/
theorem hessian_upper {V : Space} (hV : B.slab.slice p (B.N p θ) V = 0) :
    |diff Jt (angularHess B.phase θ a c) p ((0:ℝ),V)| ≤
      (2 * B.slab.length p (normalC B.phase p θ a c) + 16 * ‖B.db p θ‖) * B.slab.length p V := by
  obtain ⟨hb,hi,-⟩ := B.lapse_half (θ := θ) h₂ hp
  have h₁ := B.lapse_part_le h₂ hp ha hc V
  have h₃ := slice_abs_le (D := B.slab) hp (normalC B.phase p θ a c) V
  have h₀ : 0 ≤ (B.b p θ)⁻¹ := (inv_pos.mpr hb).le
  have hq : (B.b p θ ^ 2)⁻¹ ≤ 4 := by
    rw [← inv_pow]
    exact (pow_le_pow_left₀ h₀ hi 2).trans_eq (by norm_num)
  rw [PhaseSlab.hessian_screen B.phase hp a c hV]
  refine (abs_add_le _ _).trans ?_
  have h₅ : 0 ≤ (B.b p θ ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  rw [abs_neg,abs_mul,abs_mul,abs_of_nonneg h₀,abs_of_nonneg h₅]
  refine (add_le_add (mul_le_mul hi h₃ (abs_nonneg _) zero_le_two)
    (mul_le_mul hq h₁ (abs_nonneg _) (by norm_num))).trans_eq ?_
  ring

/-- A bound of `d𝓗_ab` in the direction of `C_ab` bounds `C_ab`. -/
theorem hessian_lower {K : ℝ} (hK₀ : 0 ≤ K) (hK : |diff Jt (angularHess B.phase θ a c) p
      ((0:ℝ),normalC B.phase p θ a c)| ≤ K * B.slab.length p (normalC B.phase p θ a c)) :
    B.slab.length p (normalC B.phase p θ a c) ≤ 2 * K + 8 * ‖B.db p θ‖ := by
  obtain ⟨hb,hi,hb₂⟩ := B.lapse_half (θ := θ) h₂ hp
  set V := normalC B.phase p θ a c with hV
  have hs : B.slab.slice p (B.N p θ) V = 0 :=
    ((B.slab.riemannian p.1 hp).symm p.2 _ _).trans (PhaseSlab.normalC_normal B.phase hp a c)
  have h₁ := B.lapse_part_le h₂ hp ha hc V
  have hd := PhaseSlab.hessian_screen B.phase hp a c hs
  have hn : 0 ≤ B.slab.length p V := Real.sqrt_nonneg _
  have hq : B.slab.length p V ^ 2 = B.slab.slice p V V :=
    Real.sq_sqrt (PhaseSlab.slice_nonneg (D := B.slab) hp V)
  set F := diff Jt (angularHess B.phase θ a c) p ((0:ℝ),V) with hF
  set M := B.db p θ a * B.slab.slice p (B.dN p θ c) V + B.db p θ c *
    B.slab.slice p (B.dN p θ a) V with hM
  have he : B.slab.length p V ^ 2 = -(B.b p θ * F) + (B.b p θ)⁻¹ * M := by
    rw [hq]
    change F = -((B.b p θ)⁻¹ * B.slab.slice p V V) + (B.b p θ ^ 2)⁻¹ * M at hd
    rw [hd]
    have := hb.ne'
    field_simp
    ring
  have h₃ : -(B.b p θ * F) ≤ 2 * (K * B.slab.length p V) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul,abs_of_pos hb]
    exact mul_le_mul hb₂ hK (abs_nonneg _) zero_le_two
  have h₄ : (B.b p θ)⁻¹ * M ≤ 2 * (4 * ‖B.db p θ‖ * B.slab.length p V) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_of_pos (inv_pos.mpr hb)]
    exact mul_le_mul hi h₁ (abs_nonneg _) zero_le_two
  rcases hn.eq_or_lt with h₀ | h₀
  · rw [← h₀]
    positivity
  · refine le_of_mul_le_mul_right ?_ h₀
    nlinarith

end BufferSlab
end Buffer
end Curvature.Optical
