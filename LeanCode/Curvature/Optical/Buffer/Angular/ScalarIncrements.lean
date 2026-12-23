import Curvature.Optical.Buffer.Angular.SymbolArrays
import Curvature.Optical.Buffer.RayInput

/-!
# Algebra of the increments of the symbol fields

Step 3 of `st:a19-angular-symbol:global`. The scalar `d_ω = k(N_ω,N_ω) - N_ω(log n)` and the
projected metric are expressed by the fields of the slices and the normal, so that their increments
between two angles are bounded by `|N_ω - N_ν|`. The lengths of `k` and of a gradient are continuous
on the slab.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Manifold Real
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form)

section Slice

variable {J : Time.Domain} {D : NormalSlab J Space Space} (F : SliceFrame D) {p : ℝ × Space}
    (hp : p.1 ∈ J.carrier)
include F hp

/-- `|A(v,w)| ≤ |A||v||w|` on slice vectors. -/
theorem SliceFrame.form_le {A : Form (ℝ × Space)} (h₁ : A (D.T p) = 0)
    (h₂ : ∀ X, A X (D.T p) = 0) (v w : Space) : |A ((0:ℝ),v) ((0:ℝ),w)| ≤
      PhaseSlab.size D p (two A) * (D.length p v * D.length p w) := by
  let A₀ : Form Space := A.bilinearComp (.inr ℝ ℝ Space) (.inr ℝ ℝ Space)
  have h3 : A ((0:ℝ),v) ((0:ℝ),w) = ∑ i : Fin 3 × Fin 3, A ((0:ℝ),F.E i.1 p) ((0:ℝ),F.E i.2 p) *
      (D.slice p v (F.E i.1 p) * D.slice p w (F.E i.2 p)) := by
    change A₀ v w = _
    conv_lhs => rw [F.expand hp v,F.expand hp w]
    rw [Fintype.sum_prod_type,map_sum A₀,sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul]
    change _ * (_ * A₀ (F.E i p) (F.E j p)) = A₀ (F.E i p) (F.E j p) * _
    ring
  have h4 : ∑ i : Fin 3 × Fin 3, (D.slice p v (F.E i.1 p) * D.slice p w (F.E i.2 p)) ^ 2 =
      (D.length p v * D.length p w) ^ 2 := by
    rw [mul_pow,length_eq_sqrt,length_eq_sqrt,Real.sq_sqrt (PhaseSlab.slice_nonneg hp v),
      Real.sq_sqrt (PhaseSlab.slice_nonneg hp w),F.slice_square hp v,F.slice_square hp w,
      Finset.sum_mul_sum,Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_pow _ _ _
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (PhaseSlab.size_nonneg D _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  rw [h3,mul_pow,F.size_two_sq hp h₁ h₂,← h4]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

end Slice

namespace BufferSlab

variable {S Λ : ℝ} (B : BufferSlab S Λ)

set_option quotPrecheck false in
local notation "𝓜" => Icc (0:ℝ) S ×ˢ (univ : Set Space)

/-- The second form of the slices is smooth up to the caps. -/
theorem second_contDiff : ContDiffOn ℝ ∞ B.slab.k 𝓜 := by
  have hu : UniqueDiffOn ℝ 𝓜 := (uniqueDiffOn_Icc B.pos).prod uniqueDiffOn_univ
  have hg : ContDiffOn ℝ ∞ B.slab.slice 𝓜 := B.slice_smooth.smooth
  have hn : ContDiffOn ℝ ∞ B.slab.n 𝓜 := fun p hp => B.slab.lapse_smoothWithin hp.1
  have hd : ContDiffOn ℝ ∞ (fun p => fderivWithin ℝ B.slab.slice 𝓜 p (1,0)) 𝓜 :=
    (hg.fderivWithin hu (by simp)).clm_apply contDiffOn_const
  refine (((contDiffOn_const.mul hn).inv fun p hp =>
    (mul_pos two_pos (B.slab.positive p.1 hp.1 p.2)).ne').smul hd).neg.congr fun p hp => ?_
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  rw [B.slab.second_eq hp.1]
  have h₁ := ((hg.differentiableOn (by simp)) p hp).hasFDerivWithinAt
  have h₂ : HasDerivWithinAt (fun s : ℝ => (s,p.2)) ((1:ℝ),(0:Space)) (Icc 0 S) p.1 :=
    (hasDerivWithinAt_id _ _).prodMk (hasDerivWithinAt_const _ _ _)
  have h₃ : HasDerivWithinAt (fun s : ℝ => B.slab.slice (s,p.2))
      (fderivWithin ℝ B.slab.slice 𝓜 p (1,0)) (Icc 0 S) p.1 :=
    HasFDerivWithinAt.comp_hasDerivWithinAt (x := p.1) (l := B.slab.slice) h₁ h₂
      fun s hs => ⟨hs,mem_univ _⟩
  have h₄ := (h₃.clm_apply (hasDerivWithinAt_const _ _ u)).clm_apply
    (hasDerivWithinAt_const _ _ v)
  simp only [map_zero,add_zero] at h₄
  exact congrArg (fun a : ℝ => -((2 * B.slab.n p)⁻¹ * a))
    (h₄.derivWithin (uniqueDiffOn_Icc B.pos p.1 hp.1))

theorem second_time (p : ℝ × Space) : B.second p (B.slab.T p) = 0 ∧
    ∀ X, B.second p X (B.slab.T p) = 0 := by
  constructor
  · refine ContinuousLinearMap.ext fun Y => ?_
    change B.slab.k p 0 Y.2 = 0
    rw [map_zero,zero_apply]
  · intro X
    change B.slab.k p X.2 0 = 0
    rw [map_zero]

theorem second_length_continuous (F : SliceFrame B.slab) :
    ContinuousOn (fun p => B.formLength p (B.second p)) 𝓜 := by
  have h : ContinuousOn (fun p => √(∑ i : Fin 3 × Fin 3,
      B.slab.k p (F.E i.1 p) (F.E i.2 p) ^ 2)) 𝓜 :=
    (continuousOn_finsetSum _ fun i _ => ((B.second_contDiff.continuousOn.clm_apply
      (B.frame_contDiff F i.1).continuousOn).clm_apply
        (B.frame_contDiff F i.2).continuousOn).pow 2).sqrt
  refine h.congr fun p hp => ?_
  rw [formLength,← Real.sqrt_sq (PhaseSlab.size_nonneg B.slab _)]
  exact congrArg Real.sqrt (F.size_two_sq hp.1 (B.second_time p).1 (B.second_time p).2)

theorem chi_length_continuous (F : SliceFrame B.slab) (θ : Sphere) :
    ContinuousOn (fun p => B.formLength p (B.chi θ p)) 𝓜 := by
  have h : ContinuousOn (fun p => √(∑ i : Fin 3 × Fin 3, B.shearEntry F θ i.1 i.2 p ^ 2)) 𝓜 :=
    (continuousOn_finsetSum _ fun i _ =>
      (B.shearEntry_contDiff F θ i.1 i.2).continuousOn.pow 2).sqrt
  refine h.congr fun p hp => ?_
  have hc := chi_time (D := B.slab) hp.1 B.phase θ
  rw [formLength,← Real.sqrt_sq (PhaseSlab.size_nonneg B.slab _)]
  exact congrArg Real.sqrt (F.size_two_sq hp.1 hc.1 hc.2)

/-- The length of the slice gradient is continuous on the slab. -/
theorem gradLength_continuous {f : ℝ × Space → ℝ} (hf : ContDiffOn ℝ ∞ f 𝓜) :
    ContinuousOn (B.toOpticalSlab.gradLength f) 𝓜 :=
  (B.pair_smooth (B.grad_contDiff hf) (B.grad_contDiff hf)).continuousOn.sqrt

theorem log_contDiff : ContDiffOn ℝ ∞ (fun q => Real.log (B.slab.n q)) 𝓜 :=
  function_contDiff B.phase.smooth_logn

theorem lapse_smoothOn (θ : Sphere) : ContDiffOn ℝ ∞ (fun q => B.b q θ) 𝓜 :=
  lapse_contDiff B.phase θ

theorem tau_smoothOn (θ : Sphere) : ContDiffOn ℝ ∞ (fun q => PhaseSlab.tau B.phase q θ) 𝓜 :=
  tau_contDiff B.phase θ

variable {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S)
include hp

/-- `d_ω - d_ν = 2k(N_ν,ΔN) + k(ΔN,ΔN) - g(∇log n,ΔN)` for `ΔN = N_ω - N_ν`. -/
theorem dScalar_increment (θ ν : Sphere) : B.dScalar θ p - B.dScalar ν p =
    2 * B.slab.k p (B.N p ν) (B.N p θ - B.N p ν) +
      B.slab.k p (B.N p θ - B.N p ν) (B.N p θ - B.N p ν) -
        B.slab.slice p (B.slab.grad p fun q => Real.log (B.slab.n q)) (B.N p θ - B.N p ν) := by
  have h1 (α : Sphere) : B.dScalar α p = B.slab.k p (B.N p α) (B.N p α) -
      B.slab.slice p (B.slab.grad p fun q => Real.log (B.slab.n q)) (B.N p α) := by
    have h2 : (B.phase.jet p α).qn =
        B.slab.slice p (B.slab.grad p fun q => Real.log (B.slab.n q)) (B.N p α) := by
      refine (PhaseSlab.diff_slice B.phase.smooth_logn hp B.slab (B.N p α)).trans ?_
      exact (B.slab.grad_pair hp (fun q => Real.log (B.slab.n q)) (B.N p α)).symm
    rw [← h2]
    rfl
  have hT (v : Space) : B.slab.metric p (B.slab.T p) ((0:ℝ),v) = 0 := by
    rw [PhaseSlab.T_pair B.slab hp,mul_zero,neg_zero]
  have h3 : B.slab.k p (B.N p θ) (B.N p ν) = B.slab.k p (B.N p ν) (B.N p θ) :=
    (B.phase.laws (p := p) hp (mem_univ θ)).k_symm (hT _) (hT _)
  rw [h1,h1]
  simp only [map_sub,sub_apply]
  rw [h3]
  ring

/-- `|d_ω - d_ν| ≤ (4|k| + |∇log n|)|N_ω - N_ν|`. -/
theorem dScalar_increment_le (F : SliceFrame B.slab) (θ ν : Sphere) :
    |B.dScalar θ p - B.dScalar ν p| ≤ (4 * B.formLength p (B.second p) +
      B.toOpticalSlab.gradLength (fun q => Real.log (B.slab.n q)) p) *
        B.slab.length p (B.N p θ - B.N p ν) := by
  let w : Space := B.N p θ - B.N p ν
  let κ := B.formLength p (B.second p)
  have hκ : 0 ≤ κ := PhaseSlab.size_nonneg _ _
  have hw : 0 ≤ B.slab.length p w := Real.sqrt_nonneg _
  have h1 : B.slab.length p (B.N p θ) = 1 := normal_length_one (P := B.phase) (θ := θ) hp
  have h2 : B.slab.length p (B.N p ν) = 1 := normal_length_one (P := B.phase) (θ := ν) hp
  have h3 : B.slab.length p w ≤ 2 := by
    have h4 := PhaseSlab.length_add_le (D := B.slab) hp (B.N p θ) (-B.N p ν)
    rw [← sub_eq_add_neg,B.length_neg,h1,h2] at h4
    linarith
  have hk (x y : Space) : |B.slab.k p x y| ≤ κ * (B.slab.length p x * B.slab.length p y) :=
    F.form_le hp (B.second_time p).1 (B.second_time p).2 x y
  have h5 := hk (B.N p ν) w
  have h6 := hk w w
  have h7 := slice_abs_le (D := B.slab) hp
    (B.slab.grad p fun q => Real.log (B.slab.n q)) w
  rw [B.dScalar_increment hp θ ν]
  rw [h2,one_mul] at h5
  have h8 : κ * (B.slab.length p w * B.slab.length p w) ≤ κ * (2 * B.slab.length p w) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hw) hκ
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) h7).trans ?_)
  rw [abs_mul,abs_two]
  change 2 * |B.slab.k p (B.N p ν) w| + |B.slab.k p w w| +
    B.toOpticalSlab.gradLength (fun q => Real.log (B.slab.n q)) p * B.slab.length p w ≤
      (4 * κ + B.toOpticalSlab.gradLength (fun q => Real.log (B.slab.n q)) p) *
        B.slab.length p w
  nlinarith

/-- The projected metric on slice vectors and on T. -/
theorem gamma_slice (θ : Sphere) (v w : Space) : (B.phase.jet p θ).gamma ((0:ℝ),v) ((0:ℝ),w) =
    B.slab.slice p v w - B.slab.slice p v (B.N p θ) * B.slab.slice p (B.N p θ) w := by
  have hl := B.phase.laws (p := p) hp (mem_univ θ)
  rw [hl.gamma_eq,Jet.proj_apply]
  have h1 : (B.phase.jet p θ).g ((0:ℝ),v) (B.phase.jet p θ).T = 0 := by
    rw [hl.symm]
    change B.slab.metric p (B.slab.T p) _ = 0
    rw [PhaseSlab.T_pair B.slab hp,mul_zero,neg_zero]
  have h2 (x y : Space) : (B.phase.jet p θ).g ((0:ℝ),x) ((0:ℝ),y) = B.slab.slice p x y :=
    B.slab.space_space p x y
  rw [h1,zero_smul,add_zero,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,h2]
  change _ - (B.phase.jet p θ).g ((0:ℝ),v) ((0:ℝ),B.N p θ) *
    (B.phase.jet p θ).g ((0:ℝ),B.N p θ) ((0:ℝ),w) = _
  rw [h2,h2]

theorem gamma_time (θ : Sphere) : (B.phase.jet p θ).gamma (B.slab.T p) = 0 ∧
    ∀ X, (B.phase.jet p θ).gamma X (B.slab.T p) = 0 := by
  have hl := B.phase.laws (p := p) hp (mem_univ θ)
  have h : (B.phase.jet p θ).proj (B.slab.T p) = 0 := hl.proj_T
  refine ⟨ContinuousLinearMap.ext fun Y => ?_,fun X => ?_⟩
  · rw [Jet.gamma_apply,h,map_zero,zero_apply,zero_apply]
  · rw [Jet.gamma_apply,h,map_zero]

theorem gamma_size (F : SliceFrame B.slab) (θ : Sphere) :
    B.formLength p (B.phase.jet p θ).gamma ≤ 6 := by
  have h := F.size_two_le hp (B.gamma_time hp θ).1 (B.gamma_time hp θ).2 (K := 2)
    zero_le_two fun i j => ?_
  · exact h.trans (by norm_num)
  have hE (i : Fin 3) : B.slab.length p (F.E i p) = 1 := F.length_one hp i
  have hN : B.slab.length p (B.N p θ) = 1 := normal_length_one (P := B.phase) (θ := θ) hp
  have h1 := slice_abs_le (D := B.slab) hp (F.E i p) (F.E j p)
  have h2 := slice_abs_le (D := B.slab) hp (F.E i p) (B.N p θ)
  have h3 := slice_abs_le (D := B.slab) hp (B.N p θ) (F.E j p)
  rw [hE,hE,one_mul] at h1
  rw [hE,hN,one_mul] at h2
  rw [hN,hE,one_mul] at h3
  rw [B.gamma_slice hp]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  nlinarith [abs_nonneg (B.slab.slice p (F.E i p) (B.N p θ)),
    abs_nonneg (B.slab.slice p (B.N p θ) (F.E j p))]

theorem gamma_increment (F : SliceFrame B.slab) (θ ν : Sphere) :
    B.formLength p ((B.phase.jet p θ).gamma - (B.phase.jet p ν).gamma) ≤
      6 * B.slab.length p (B.N p θ - B.N p ν) := by
  let ℓ := B.slab.length p (B.N p θ - B.N p ν)
  have hℓ : 0 ≤ ℓ := Real.sqrt_nonneg _
  have hE (i : Fin 3) : B.slab.length p (F.E i p) = 1 := F.length_one hp i
  have hN (α : Sphere) : B.slab.length p (B.N p α) = 1 :=
    normal_length_one (P := B.phase) (θ := α) hp
  have h := F.size_two_le hp (A := (B.phase.jet p θ).gamma - (B.phase.jet p ν).gamma)
    (by rw [sub_apply,(B.gamma_time hp θ).1,(B.gamma_time hp ν).1,sub_zero])
    (fun X => by rw [sub_apply,sub_apply,(B.gamma_time hp θ).2,(B.gamma_time hp ν).2,sub_zero])
    (K := 2*ℓ) (by positivity) fun i j => ?_
  · refine h.trans (le_of_eq ?_)
    change 3 * (2*ℓ) = 6*ℓ
    ring
  have h1 := slice_abs_le (D := B.slab) hp (F.E i p) (B.N p θ - B.N p ν)
  have h2 := slice_abs_le (D := B.slab) hp (B.N p θ - B.N p ν) (F.E j p)
  have h3 := slice_abs_le (D := B.slab) hp (B.N p θ) (F.E j p)
  have h4 := slice_abs_le (D := B.slab) hp (F.E i p) (B.N p ν)
  rw [hE,one_mul] at h1
  rw [hE,mul_one] at h2
  rw [hN,hE,one_mul] at h3
  rw [hE,hN,one_mul] at h4
  rw [sub_apply,sub_apply,B.gamma_slice hp,B.gamma_slice hp]
  have h5 : B.slab.slice p (F.E i p) (F.E j p) -
      B.slab.slice p (F.E i p) (B.N p θ) * B.slab.slice p (B.N p θ) (F.E j p) -
      (B.slab.slice p (F.E i p) (F.E j p) -
        B.slab.slice p (F.E i p) (B.N p ν) * B.slab.slice p (B.N p ν) (F.E j p)) =
      -(B.slab.slice p (F.E i p) (B.N p θ - B.N p ν) * B.slab.slice p (B.N p θ) (F.E j p) +
        B.slab.slice p (F.E i p) (B.N p ν) * B.slab.slice p (B.N p θ - B.N p ν) (F.E j p)) := by
    simp only [map_sub,sub_apply]
    ring
  rw [h5,abs_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have h6 := mul_le_mul h1 h3 (abs_nonneg _) hℓ
  have h7 := mul_le_mul h4 h2 (abs_nonneg _) zero_le_one
  change _ ≤ 2 * ℓ
  linarith

/-- The increment of the projected metric times `τ`. -/
theorem tau_gamma_increment (F : SliceFrame B.slab) (θ ν : Sphere) (a a' : ℝ) :
    B.formLength p (a • (B.phase.jet p θ).gamma - a' • (B.phase.jet p ν).gamma) ≤
      6 * |a - a'| + 6 * |a| * B.slab.length p (B.N p θ - B.N p ν) := by
  have h1 : two (a • (B.phase.jet p θ).gamma - a' • (B.phase.jet p ν).gamma) =
      (a - a') • two (B.phase.jet p ν).gamma +
        a • two ((B.phase.jet p θ).gamma - (B.phase.jet p ν).gamma) := by
    refine ContinuousMultilinearMap.ext fun v => ?_
    change a * (B.phase.jet p θ).gamma (v 0) (v 1) - a' * (B.phase.jet p ν).gamma (v 0) (v 1) =
      (a - a') * (B.phase.jet p ν).gamma (v 0) (v 1) +
        a * ((B.phase.jet p θ).gamma (v 0) (v 1) - (B.phase.jet p ν).gamma (v 0) (v 1))
    ring
  rw [formLength,h1]
  refine (PhaseSlab.size_add B.slab _ _).trans ?_
  rw [PhaseSlab.size_smul,PhaseSlab.size_smul]
  have h2 := mul_le_mul_of_nonneg_left (B.gamma_size hp F ν) (abs_nonneg (a - a'))
  have h3 := mul_le_mul_of_nonneg_left (B.gamma_increment hp F θ ν) (abs_nonneg a)
  unfold formLength at h2 h3
  linarith

end BufferSlab
end Curvature.Optical.Buffer
