import Curvature.Optical.FixedFace.Broad.PointBounds
import Curvature.Optical.FixedFace.Broad.TurnFields

/-!
# The first angular derivatives in terms of face lengths

Steps 2 and 3 of `st:first-angular:broad-transfer:main` on the face. With `|W| ≤ √K`, `1/2 ≤ b ≤ 2`
and `|p| ≤ 8K` every magnitude is at most `20K` times the sum of the lengths of the seven ordinary
fields, `Bb`, C and Z. The derivatives `Lp` and `D_LW` are at most `10K(|χ|+|d|+|κ̄|+|ζ|)`.
-/

open Set
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.FixedFace.FaceDirection

open AngularGeometry (PositivePhase one two)
open AngularGeometry.NormalSlab (diff)
open Bel (ChartPoint)
open Bel.Null (Index)
open Cylinder (Base domain)
open PhaseSlab (vsize)
open Sharp.Frame (SlabField Smooth)

variable {K Λ s h η : ℝ} (I : FaceDirection K Λ s h η)

/-- The field `Bb` on the face. -/
def incoming : SlabField 0 0 := I.coords.onFace I.level I.coords.incomingLapse

/-- The size `|χ|+|d|+|κ̄|+|ζ|` on the face. -/
def rays (y : Base) : ℝ :=
  I.leaf.length (I.first 0) y + I.leaf.length (I.first 4) y + I.leaf.length (I.first 3) y +
    I.leaf.length (I.first 1) y

/-- The sum of the lengths of the seven ordinary fields, `Bb`, C and Z on the face. -/
def sizes (y : Base) : ℝ :=
  ∑ i, I.leaf.length (I.first i) y + I.leaf.length I.incoming y + I.leaf.length I.faceC y +
    I.leaf.length I.faceZ y

theorem rays_nonneg (y : Base) : 0 ≤ I.rays y := by
  have h {r : ℕ} (F : SlabField 0 r) := I.leaf.length_nonneg F y
  unfold rays
  linarith [h (I.first 0),h (I.first 4),h (I.first 3),h (I.first 1)]

theorem rays_le (y : Base) : I.rays y ≤ I.sizes y := by
  have h {r : ℕ} (F : SlabField 0 r) := I.leaf.length_nonneg F y
  unfold rays sizes
  rw [Fin.sum_univ_seven]
  linarith [h (I.first 2),h (I.first 5),h (I.first 6),h I.incoming,h I.faceC,h I.faceZ]

theorem sizes_nonneg (y : Base) : 0 ≤ I.sizes y := (I.rays_nonneg y).trans (I.rays_le y)

include I in
theorem sqrt_le : √K ≤ K :=
  Real.sqrt_le_iff.mpr ⟨zero_le_one.trans I.one_le,by nlinarith [I.one_le]⟩

/-- `|b-1| ≤ 128h` for the increasing phase. -/
theorem wave_near {q : ChartPoint} (hq : q ∈ Lapse.slab s) : |I.wave.b q I.θ - 1| ≤ 128*h := by
  have hb := (I.conclusions.charts I.σ).pointwise q hq I.θ
  rw [I.wave_b hq]
  have h₁ : 0 ≤ I.P.gramDefect (I.U I.σ) q I.θ := NormalizedPhase.Product.gramDefect_nonneg
  have h₂ := norm_nonneg (Dispersive.angularD (I.P.b (I.U I.σ) q) I.θ)
  change |I.P.b (I.U I.σ) q I.θ - 1| + _ + I.P.gramDefect (I.U I.σ) q I.θ ≤ _ at hb
  linarith

theorem wave_range {q : ChartPoint} (hq : q ∈ Lapse.slab s) :
    I.wave.b q I.θ ∈ Icc (4/5:ℝ) (6/5) := by
  have h₁ := abs_le.mp (I.wave_near hq)
  have h₂ := I.small.2
  exact ⟨by linarith [h₁.1],by linarith [h₁.2]⟩

section Point

variable {y : Base} (hy : y ∈ domain s)
include hy

theorem incoming_length : I.leaf.length I.incoming y = I.length .Bb (I.point y) :=
  (I.opposite.size_incoming I.level (full I.slab) hy).symm

/-- The normal derivatives of the lapses. -/
theorem lapse_sizes :
    I.length .aP (I.point y) ≤ I.leaf.length (I.first 2) y + I.leaf.length (I.first 3) y ∧
    I.length .aV (I.point y) ≤ I.leaf.length (I.first 4) y + I.leaf.length (I.first 5) y ∧
    |(I.wave.jet (I.point y) I.θ).delta| ≤
      I.leaf.length (I.first 4) y + I.leaf.length (I.first 5) y ∧
    I.length .Vb (I.point y) ≤ I.leaf.length (I.first 4) y + I.leaf.length I.incoming y := by
  have hq := I.point_maps hy
  have hb := I.wave_range hq
  have e₄ : I.leaf.length (I.first 4) y = |(I.wave.jet (I.point y) I.θ).d| := I.first_length hy 4
  have e₅ : I.leaf.length (I.first 5) y = |(I.wave.jet (I.point y) I.θ).nu| := I.first_length hy 5
  have hd : (I.wave.jet (I.point y) I.θ).d =
    (I.wave.jet (I.point y) I.θ).delta - (I.wave.jet (I.point y) I.θ).qn := rfl
  have hn : (I.wave.jet (I.point y) I.θ).nu =
    (I.wave.jet (I.point y) I.θ).delta + (I.wave.jet (I.point y) I.θ).qn := rfl
  refine ⟨?_,?_,?_,?_⟩
  · rw [I.first_length hy 2,I.first_length hy 3]
    have hv : one (I.wave.jet (I.point y) I.θ).v = one (I.wave.jet (I.point y) I.θ).kappa -
        one (I.wave.jet (I.point y) I.θ).U :=
      ContinuousMultilinearMap.ext fun m => (sub_sub_cancel _ _).symm
    change I.wave.size (I.point y) I.θ (one (I.wave.jet (I.point y) I.θ).v) ≤ _
    rw [hv]
    exact I.wave.size_sub _ _
  · rw [e₄,e₅,hd,hn]
    change |(I.wave.jet (I.point y) I.θ).qn| ≤ _
    refine abs_le.mpr ⟨?_,?_⟩ <;>
    linarith [neg_abs_le ((I.wave.jet (I.point y) I.θ).delta - (I.wave.jet (I.point y) I.θ).qn),
      le_abs_self ((I.wave.jet (I.point y) I.θ).delta - (I.wave.jet (I.point y) I.θ).qn),
      neg_abs_le ((I.wave.jet (I.point y) I.θ).delta + (I.wave.jet (I.point y) I.θ).qn),
      le_abs_self ((I.wave.jet (I.point y) I.θ).delta + (I.wave.jet (I.point y) I.θ).qn)]
  · rw [e₄,e₅,hd,hn]
    refine abs_le.mpr ⟨?_,?_⟩ <;>
    linarith [neg_abs_le ((I.wave.jet (I.point y) I.θ).delta - (I.wave.jet (I.point y) I.θ).qn),
      le_abs_self ((I.wave.jet (I.point y) I.θ).delta - (I.wave.jet (I.point y) I.θ).qn),
      neg_abs_le ((I.wave.jet (I.point y) I.θ).delta + (I.wave.jet (I.point y) I.θ).qn),
      le_abs_self ((I.wave.jet (I.point y) I.θ).delta + (I.wave.jet (I.point y) I.θ).qn)]
  · rw [e₄,I.incoming_length hy]
    have hN : (2:ℝ) • I.wave.N (I.point y) I.θ =
        I.wave.L (I.point y) I.θ - I.wave.B (I.point y) I.θ := by
      rw [PositivePhase.L,PositivePhase.B,two_smul]
      abel
    have h := congrArg (diff I.slab.times (fun q => I.wave.b q I.θ) (I.point y)) hN
    rw [map_smul,map_sub,I.outgoing_b hq,smul_eq_mul] at h
    change |diff I.slab.times (fun q => I.wave.b q I.θ) (I.point y) (I.wave.N (I.point y) I.θ)| ≤
      _ + |diff I.slab.times (fun q => I.wave.b q I.θ) (I.point y) (I.wave.B (I.point y) I.θ)|
    generalize diff I.slab.times (fun q => I.wave.b q I.θ) (I.point y)
      (I.wave.N (I.point y) I.θ) = a at h ⊢
    generalize diff I.slab.times (fun q => I.wave.b q I.θ) (I.point y)
      (I.wave.B (I.point y) I.θ) = c at h ⊢
    have h₁ : |2*a| ≤ 2*|(I.wave.jet (I.point y) I.θ).d| + |c| := by
      rw [h]
      refine (abs_sub _ _).trans (add_le_add_left ?_ _)
      rw [abs_neg,abs_mul,abs_of_pos (I.wave_pos hq)]
      exact mul_le_mul_of_nonneg_right (by linarith [hb.2]) (abs_nonneg _)
    rw [abs_mul,abs_two] at h₁
    linarith [abs_nonneg c]

theorem W_size : I.length .W (I.point y) ≤ K := (I.W_le (I.point_maps hy)).trans I.sqrt_le

omit hy in
/-- Every single length is at most the sum. -/
theorem single_sizes : (∀ i, I.leaf.length (I.first i) y ≤ I.sizes y) ∧
    I.leaf.length I.incoming y ≤ I.sizes y ∧ I.leaf.length I.faceC y ≤ I.sizes y ∧
      I.leaf.length I.faceZ y ≤ I.sizes y := by
  have n {r : ℕ} (F : SlabField 0 r) := I.leaf.length_nonneg F y
  have hs : 0 ≤ ∑ i, I.leaf.length (I.first i) y := Finset.sum_nonneg fun i _ => n (I.first i)
  have h₁ := n I.incoming
  have h₂ := n I.faceC
  have h₃ := n I.faceZ
  refine ⟨fun i => ?_,?_,?_,?_⟩ <;> rw [sizes]
  · have h := Finset.single_le_sum (f := fun i => I.leaf.length (I.first i) y)
      (fun i _ => n (I.first i)) (Finset.mem_univ i)
    linarith
  all_goals linarith

omit hy in
theorem single_rays : I.leaf.length (I.first 0) y ≤ I.rays y ∧
    I.leaf.length (I.first 4) y ≤ I.rays y ∧
      I.leaf.length (I.first 1) y + I.leaf.length (I.first 3) y ≤ I.rays y := by
  have n {r : ℕ} (F : SlabField 0 r) := I.leaf.length_nonneg F y
  have h₀ := n (I.first 0)
  have h₁ := n (I.first 1)
  have h₃ := n (I.first 3)
  have h₄ := n (I.first 4)
  unfold rays
  exact ⟨by linarith,by linarith,by linarith⟩

omit hy in
theorem sizes_le : I.sizes y ≤ K*I.sizes y := le_mul_of_one_le_left (I.sizes_nonneg y) I.one_le

/-- A product with `|W|` costs a factor K. -/
theorem W_mul {x T : ℝ} (hx : x ≤ T) (hT : 0 ≤ T) : I.length .W (I.point y) * x ≤ K*T :=
  (mul_le_mul_of_nonneg_left hx (I.length_nonneg _ _)).trans
    (mul_le_mul_of_nonneg_right (I.W_size hy) hT)

/-- The full angular derivatives of χ, ζ and d. -/
theorem full_sizes : I.length .chi (I.point y) ≤ 40*K*I.sizes y ∧
    I.length .zeta (I.point y) ≤ 40*K*I.sizes y ∧ I.length .d (I.point y) ≤ 40*K*I.sizes y := by
  have hq := I.point_maps hy
  have hθ := mem_univ (α := Angular.Sphere) I.θ
  have hT := I.sizes_nonneg y
  have hk := I.sizes_le (y := y)
  obtain ⟨n,-,c,z⟩ := I.single_sizes (y := y)
  have h₁ : I.length .chi (I.point y) ≤ I.leaf.length I.faceC y +
      2*I.length .W (I.point y)*I.leaf.length (I.first 0) y := by
    rw [I.faceC_length hy,I.first_length hy 0]
    exact turn_chi_le hq.1 hθ I.turn
  have h₂ : I.length .zeta (I.point y) ≤ I.leaf.length I.faceZ y +
      I.length .W (I.point y)*I.leaf.length (I.first 1) y := by
    rw [I.faceZ_length hy,I.first_length hy 1]
    exact turn_zeta_le hq.1 hθ I.turn
  have h₃ : I.length .d (I.point y) ≤ I.length .W (I.point y)*
      (I.leaf.length (I.first 2) y + I.leaf.length (I.first 3) y) := by
    rw [I.first_length hy 2,I.first_length hy 3]
    exact turn_d_le hq.1 hθ I.turn
  have m₀ := I.W_mul hy (n 0) hT
  have m₁ := I.W_mul hy (n 1) hT
  have m₂ := I.W_mul hy (n 2) hT
  have m₃ := I.W_mul hy (n 3) hT
  rw [mul_add] at h₃
  rw [mul_assoc] at h₁
  refine ⟨?_,?_,?_⟩ <;> linarith

/-- The derivative of the angular normal along the outgoing generator. -/
theorem outgoing_size : I.length .LW (I.point y) ≤ I.length .W (I.point y) *
    (I.leaf.length (I.first 0) y + I.leaf.length (I.first 4) y +
      √2*I.leaf.length (I.first 3) y) := by
  rw [I.first_length hy 0,I.first_length hy 4,I.first_length hy 3]
  exact outgoing_le (I.point_maps hy).1 (mem_univ I.θ) I.turn

theorem outgoing_rays : I.length .LW (I.point y) ≤ 10*K*I.rays y := by
  have hR := I.rays_nonneg y
  obtain ⟨r₀,r₄,r₃⟩ := I.single_rays (y := y)
  have n := I.leaf.length_nonneg (I.first 1) y
  have n₃ := I.leaf.length_nonneg (I.first 3) y
  have h₂ : √2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  have h := I.W_mul hy (x := I.leaf.length (I.first 0) y + I.leaf.length (I.first 4) y +
    √2*I.leaf.length (I.first 3) y) (T := 4*I.rays y) (by nlinarith) (by linarith)
  have hp : 0 ≤ K*I.rays y := mul_nonneg (zero_le_one.trans I.one_le) hR
  refine (I.outgoing_size hy).trans (h.trans ?_)
  linarith

/-- The spacetime derivative of the angular normal. -/
theorem gradient_size : I.length .DW (I.point y) ≤ 40*K*I.sizes y := by
  have hq := I.point_maps hy
  have hθ := mem_univ (α := Angular.Sphere) I.θ
  have hT := I.sizes_nonneg y
  have hk := I.sizes_le (y := y)
  have h₂ : √2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  have h₀ := Real.sqrt_nonneg 2
  obtain ⟨n,-,c,z⟩ := I.single_sizes (y := y)
  have n' {r : ℕ} (F : SlabField 0 r) := I.leaf.length_nonneg F y
  obtain ⟨b,-,-,hb,-⟩ := observer_frame (P := I.wave) hq.1 hθ
  have hL := I.W_mul hy (x := I.leaf.length (I.first 0) y + I.leaf.length (I.first 4) y +
    √2*I.leaf.length (I.first 3) y) (T := 4*I.sizes y)
      (by nlinarith [n 0,n 4,n 3,n' (I.first 3)]) (by linarith)
  have hB : vsize I.slab.product (I.point y) (I.DW (I.point y) (I.wave.B (I.point y) I.θ)) ≤
      2*I.leaf.length I.faceZ y + I.length .W (I.point y)*(I.leaf.length (I.first 0) y +
        I.leaf.length (I.first 5) y + √2*(I.leaf.length (I.first 2) y + I.length .aP (I.point y)) +
          2*I.leaf.length (I.first 1) y) := by
    rw [I.faceZ_length hy,I.first_length hy 0,I.first_length hy 5,I.first_length hy 2,
      I.first_length hy 1]
    exact incoming_le hq.1 hθ I.turn
  have hP := (I.lapse_sizes hy).1
  have hP₀ : 0 ≤ I.length .aP (I.point y) := I.length_nonneg _ _
  have hB' := I.W_mul hy (x := I.leaf.length (I.first 0) y + I.leaf.length (I.first 5) y +
    √2*(I.leaf.length (I.first 2) y + I.length .aP (I.point y)) + 2*I.leaf.length (I.first 1) y)
      (T := 10*I.sizes y) (by nlinarith [n 0,n 5,n 2,n 3,n 1,n' (I.first 2)]) (by linarith)
  have hS (i : Index) : vsize I.slab.product (I.point y)
      (I.DW (I.point y) (Bel.Null.axis b i)) ≤ I.leaf.length I.faceC y +
        I.length .W (I.point y)*(I.leaf.length (I.first 2) y + I.leaf.length (I.first 1) y +
          I.leaf.length (I.first 0) y + √2*I.leaf.length (I.first 6) y) := by
    have hX : I.wave.proj (I.point y) I.θ (Bel.Null.axis b i) = Bel.Null.axis b i :=
      (I.wave.plane_proj hq.1 hθ).mp (hb.mem i)
    have h := section_le (P := I.wave) hq.1 hθ I.turn hX
    rw [hb.pair i i,if_pos rfl,Real.sqrt_one,one_mul] at h
    rw [I.faceC_length hy,I.first_length hy 0,I.first_length hy 1,I.first_length hy 2,
      I.first_length hy 6]
    exact h
  have hS' := I.W_mul hy (x := I.leaf.length (I.first 2) y + I.leaf.length (I.first 1) y +
    I.leaf.length (I.first 0) y + √2*I.leaf.length (I.first 6) y) (T := 5*I.sizes y)
      (by nlinarith [n 0,n 1,n 2,n 6,n' (I.first 6)]) (by linarith)
  have hD : I.length .DW (I.point y) ≤ I.length .LW (I.point y) +
      vsize I.slab.product (I.point y) (I.DW (I.point y) (I.wave.B (I.point y) I.θ)) +
        ∑ i, vsize I.slab.product (I.point y) (I.DW (I.point y) (Bel.Null.axis b i)) :=
    turnSize_le hq.1 hθ hb _
  have hL' := I.outgoing_size hy
  have h1 := hS 0
  have h3 := hS 1
  rw [Fin.sum_univ_two] at hD
  linarith

/-- The derivatives of the angular lapse with a pointwise bound for p. -/
theorem angular_lapse_sizes (hp : I.length .p (I.point y) ≤ 8*K) :
    I.length .slope (I.point y) ≤ 40*K*I.sizes y ∧ I.length .rate (I.point y) ≤ 10*K*I.rays y := by
  have hq := I.point_maps hy
  have hθ := mem_univ (α := Angular.Sphere) I.θ
  have hT := I.sizes_nonneg y
  have hR := I.rays_nonneg y
  have hk := I.sizes_le (y := y)
  have hK := I.one_le
  have hb := I.wave_range hq
  have hb₀ := (I.wave_pos hq).le
  obtain ⟨n,i,c,z⟩ := I.single_sizes (y := y)
  obtain ⟨-,r₄,r₃⟩ := I.single_rays (y := y)
  have n' {r : ℕ} (F : SlabField 0 r) := I.leaf.length_nonneg F y
  obtain ⟨-,-,l₁,l₂⟩ := I.lapse_sizes hy
  have hp₀ : 0 ≤ I.length .p (I.point y) := I.length_nonneg _ _
  have h₁ : I.length .slope (I.point y) ≤ I.length .W (I.point y)*(I.length .Vb (I.point y) +
      I.wave.b (I.point y) I.θ*|(I.wave.jet (I.point y) I.θ).delta|) +
        I.length .p (I.point y)*(I.leaf.length (I.first 1) y + I.leaf.length (I.first 2) y) +
          I.wave.b (I.point y) I.θ*(I.leaf.length I.faceZ y +
            I.length .W (I.point y)*I.leaf.length (I.first 6) y) := by
    rw [I.faceZ_length hy,I.first_length hy 1,I.first_length hy 2,I.first_length hy 6]
    exact slope_le hq.1 hθ I.turn
  have h₂ : I.length .rate (I.point y) ≤ I.leaf.length (I.first 4) y*I.length .p (I.point y) +
      I.wave.b (I.point y) I.θ*(I.length .W (I.point y)*
        (I.leaf.length (I.first 1) y + I.leaf.length (I.first 3) y)) := by
    rw [I.first_length hy 1,I.first_length hy 3,I.first_length hy 4]
    exact rate_le hq.1 hθ I.turn
  have hδ := abs_nonneg (I.wave.jet (I.point y) I.θ).delta
  have a₁ := I.W_mul hy (x := I.length .Vb (I.point y) +
    I.wave.b (I.point y) I.θ*|(I.wave.jet (I.point y) I.θ).delta|) (T := 6*I.sizes y)
      (by nlinarith [n 4,n 5,hb.2]) (by linarith)
  have a₂ := mul_le_mul hp (add_le_add (n 1) (n 2)) (add_nonneg (n' _) (n' _)) (by linarith)
  have a₃ := I.W_mul hy (n 6) hT
  have a₄ : I.wave.b (I.point y) I.θ*(I.leaf.length I.faceZ y +
      I.length .W (I.point y)*I.leaf.length (I.first 6) y) ≤ 2*(I.sizes y + K*I.sizes y) :=
    mul_le_mul (by linarith [hb.2]) (add_le_add z a₃)
      (add_nonneg (n' _) (mul_nonneg (I.length_nonneg _ _) (n' _))) zero_le_two
  have a₅ := I.W_mul hy r₃ hR
  have a₆ : I.leaf.length (I.first 4) y*I.length .p (I.point y) ≤ I.rays y*(8*K) :=
    mul_le_mul r₄ hp hp₀ hR
  have a₇ : I.wave.b (I.point y) I.θ*(I.length .W (I.point y)*
      (I.leaf.length (I.first 1) y + I.leaf.length (I.first 3) y)) ≤ 2*(K*I.rays y) :=
    mul_le_mul (by linarith [hb.2]) a₅
      (mul_nonneg (I.length_nonneg _ _) (add_nonneg (n' _) (n' _))) zero_le_two
  exact ⟨by linarith,by linarith⟩

end Point

end Curvature.Optical.FixedFace.FaceDirection
