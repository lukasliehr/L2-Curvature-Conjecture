import Curvature.FIO.Face.Shear

/-!
# The square of the shear on a face

For `st:fd140-1:source-formula` and `st:p1-source:derivative`. In a smooth orthonormal slice frame
`J_χ = |χ̃|²` is the square sum of the components of `χ̃`. The metric rule makes the matrix of the
frame rotation antisymmetric, so that `vJ_χ = 2⟨χ̃,∇_vχ̃⟩` and `|∇J_χ| ≤ 2|χ||∇χ̃|`. The
Raychaudhuri equation in vacuum is `Lτ = -J_χ - dτ`. All statements hold up to the caps.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.FIO.Face

open Angular (Space Sphere)
open Bel.Null (axis)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (BufferSlab SliceFrame exists_adapted function_contDiff function_of_contDiff
  ordinaryLength)
open Optical.MassiveShear (chi_screen screen_tensor)
open Slab (side)

section Frame
variable {S K : ℝ} {B : BufferSlab S K} {θ : Sphere} {p : ℝ × Space} (F : SliceFrame B.slab)

local notation "Jt" => Time.Domain.closedInterval B.pos

variable (hp : p.1 ∈ Icc 0 S)
include hp

/-- The expansion of a slice vector in an orthonormal slice frame. -/
theorem frame_expand (w : Space) : w = ∑ k, B.slab.slice p w (F.E k p) • F.E k p := by
  obtain ⟨c,hc,-⟩ := F.exists_basis_at hp
  have h (k : Fin 3) : c.repr w k = B.slab.slice p w (F.E k p) := by
    conv_rhs => rw [← c.sum_repr w]
    simp only [map_sum,sum_apply,map_smul,smul_apply,hc,F.ortho p hp,smul_eq_mul,mul_ite,mul_one,
      mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  conv_lhs => rw [← c.sum_repr w]
  exact Finset.sum_congr rfl fun k _ => by rw [h,hc]

theorem frame_square (w : Space) : B.slab.slice p w w = ∑ k, B.slab.slice p w (F.E k p) ^ 2 := by
  have h := congrArg (B.slab.slice p w) (frame_expand F hp w)
  rw [map_sum] at h
  exact h.trans (Finset.sum_congr rfl fun k _ => by rw [map_smul,smul_eq_mul,sq])

/-- The rotation of an orthonormal slice frame is antisymmetric. -/
theorem frame_antisymm (v : Space) (a k : Fin 3) :
    B.slab.slice p (PhaseSlab.nabla B.slab hp (fun x => F.E a (p.1,x)) p.2 v) (F.E k p) =
      -B.slab.slice p (PhaseSlab.nabla B.slab hp (fun x => F.E k (p.1,x)) p.2 v) (F.E a p) := by
  have h := NormalSlab.metric_rule B.slab (Y := fun q => ((0:ℝ),F.E a q))
    (Z := fun q => ((0:ℝ),F.E k q)) (F.smooth a) (F.smooth k) hp ((0:ℝ),v)
  have h₁ : diff (E := Space) Jt (fun q : ℝ × Space =>
      B.slab.metric q ((0:ℝ),F.E a q) ((0:ℝ),F.E k q)) p = 0 :=
    NormalSlab.diff_constant (a := if a = k then 1 else 0) (fun q hq => by
      rw [PhaseSlab.metric_slice,← F.ortho q hq a k]
      ring) hp
  have h₂ (a : Fin 3) (w : Space) :
      B.slab.metric p (B.slab.cov p (fun q => ((0:ℝ),F.E a q)) ((0:ℝ),v)) ((0:ℝ),w) =
        B.slab.slice p (PhaseSlab.nabla B.slab hp (fun x => F.E a (p.1,x)) p.2 v) w := by
    rw [PhaseSlab.metric_slice]
    have h₃ := (Buffer.covE_snd hp (F.E a) ((0:ℝ),v)).symm.trans
      (PhaseSlab.covE_slice B.slab hp (F.smooth a) v)
    rw [h₃]
    ring
  have h₄ : B.slab.metric p ((0:ℝ),F.E a p)
      (B.slab.cov p (fun q => ((0:ℝ),F.E k q)) ((0:ℝ),v)) =
        B.slab.metric p (B.slab.cov p (fun q => ((0:ℝ),F.E k q)) ((0:ℝ),v)) ((0:ℝ),F.E a p) := by
    rw [PhaseSlab.metric_slice,PhaseSlab.metric_slice,PhaseSlab.slice_symm B.slab hp]
    ring
  rw [h₁,zero_apply,h₄,h₂,h₂] at h
  linarith

end Frame

/-! ### Two finite sums -/

private theorem rotation_zero {x R : Fin 3 → Fin 3 → ℝ} (h : ∀ a k, R a k = -R k a) :
    ∑ a, ∑ b, x a b * (∑ k, R a k * x k b + ∑ k, R b k * x a k) = 0 := by
  have h₀ (a : Fin 3) : R a a = 0 := by linarith [h a a]
  simp only [Fin.sum_univ_three,h₀,h 1 0,h 2 0,h 2 1]
  ring

private theorem triple_le {g : (Fin 3 → Fin 4) → ℝ} (hg : ∀ I, 0 ≤ g I) :
    ∑ c : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, g ![c.succ,a.succ,b.succ] ≤ ∑ I, g I := by
  classical
  let φ : Fin 3 × Fin 3 × Fin 3 → Fin 3 → Fin 4 := fun x => ![x.1.succ,x.2.1.succ,x.2.2.succ]
  have hφ : Function.Injective φ := fun x y h => by
    have h₀ : x.1.succ = y.1.succ := congrFun h 0
    have h₁ : x.2.1.succ = y.2.1.succ := congrFun h 1
    have h₂ : x.2.2.succ = y.2.2.succ := congrFun h 2
    exact Prod.ext (Fin.succ_injective _ h₀)
      (Prod.ext (Fin.succ_injective _ h₁) (Fin.succ_injective _ h₂))
  have h : ∑ c : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, g ![c.succ,a.succ,b.succ] =
      ∑ x : Fin 3 × Fin 3 × Fin 3, g (φ x) := by
    simp only [Fintype.sum_prod_type,φ]
  rw [h,← Finset.sum_image (f := g) (s := Finset.univ) (g := φ) fun x _ y _ h => hφ h]
  exact Finset.sum_le_univ_sum_of_nonneg hg

/-! ### The squared shear -/

section Square
variable {S K : ℝ} (B : BufferSlab S K) (θ : Sphere)

local notation "Jt" => Time.Domain.closedInterval B.pos

/-- `J_χ = |χ̃|²`, with the slice length of the extended shear. -/
def shearSquare (p : ℝ × Space) : ℝ := PhaseSlab.size B.slab p (two (B.phase.jet p θ).chi) ^ 2

variable {B θ} {p : ℝ × Space}

theorem shearSquare_eq (hp : p.1 ∈ Icc 0 S) :
    shearSquare B θ p = ordinaryLength B.phase θ .chi p ^ 2 :=
  congrArg (· ^ 2) (FixedFace.size_screen hp (mem_univ θ)
    ((chi_screen B.phase).screen p hp θ (mem_univ θ)))

/-- The components of the squared shear in a slice frame. -/
theorem shearSquare_frame (F : SliceFrame B.slab) (hp : p.1 ∈ Icc 0 S) :
    shearSquare B θ p = ∑ a, ∑ b, chiTilde B θ p (F.E a p) (F.E b p) ^ 2 := by
  have hT (X : ℝ × Space) : (B.phase.jet p θ).chi (B.slab.T p) X = 0 := by
    rw [TransportCap.chi_T B.phase hp (mem_univ θ),zero_apply]
  have hT' (X : ℝ × Space) : (B.phase.jet p θ).chi X (B.slab.T p) = 0 := by
    rw [TransportCap.chi_symmetric B.phase hp (mem_univ θ),hT]
  have h (I : Fin 2 → Fin 4) : two (B.phase.jet p θ).chi (fun i => F.vec (I i) p) =
      (B.phase.jet p θ).chi (F.vec (I 0) p) (F.vec (I 1) p) := rfl
  rw [shearSquare,size_vec F hp,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [h]
  rw [← (finTwoArrowEquiv (Fin 4)).symm.sum_comp,Fintype.sum_prod_type]
  change ∑ a : Fin 4, ∑ b : Fin 4, (B.phase.jet p θ).chi (F.vec a p) (F.vec b p) ^ 2 = _
  rw [Fin.sum_univ_succ]
  have h₀ : ∑ b : Fin 4, (B.phase.jet p θ).chi (F.vec 0 p) (F.vec b p) ^ 2 = 0 :=
    Finset.sum_eq_zero fun b _ => by rw [F.vec_zero,hT,sq,zero_mul]
  rw [h₀,zero_add]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fin.sum_univ_succ,F.vec_zero,hT',sq (0:ℝ),zero_mul,zero_add]
  rfl

/-- The components of the shear in a slice frame are smooth. -/
private theorem component_smooth (F : SliceFrame B.slab) (a b : Fin 3) :
    SmoothFunction Jt Space fun q => chiTilde B θ q (F.E a q) (F.E b q) := by
  let W : Fin 2 → ℝ × Space → Space := ![F.E a,F.E b]
  have hW (i : Fin 2) : SmoothVector Jt fun q => ((0:ℝ),W i q) := by
    fin_cases i
    · exact F.smooth a
    · exact F.smooth b
  have h := Buffer.spatial_value_smooth
    (screen_tensor (chi_screen B.phase) (mem_univ θ)).smooth hW
  have he : (fun q => two (B.phase.jet q θ).chi fun i => ((0:ℝ),W i q)) =
      fun q => chiTilde B θ q (F.E a q) (F.E b q) := rfl
  rw [he] at h
  exact h

/-- The squared shear is smooth on the closed slab. -/
theorem shearSquare_smooth : SmoothFunction Jt Space (shearSquare B θ) := by
  obtain ⟨F⟩ := exists_sliceFrame B.slab
  refine function_of_contDiff (ContDiffOn.congr (f := fun q : ℝ × Space =>
    ∑ a, ∑ b, chiTilde B θ q (F.E a q) (F.E b q) ^ 2) ?_ fun q hq => shearSquare_frame F hq.1)
  exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
    (function_contDiff (component_smooth F a b)).pow 2

/-- `vJ_χ = 2⟨χ̃,∇_vχ̃⟩` in every orthonormal slice frame. -/
theorem shearSquare_diff (F : SliceFrame B.slab) (hp : p.1 ∈ Icc 0 S) (v : Space) :
    diff Jt (shearSquare B θ) p ((0:ℝ),v) =
      2 * ∑ a, ∑ b, chiTilde B θ p (F.E a p) (F.E b p) *
        gradChi B θ p ![((0:ℝ),v),((0:ℝ),F.E a p),((0:ℝ),F.E b p)] := by
  have hu : UniqueDiffWithinAt ℝ (side (Jt).carrier Space) p :=
    Buffer.side_unique Jt p ⟨hp,mem_univ _⟩
  let x : Fin 3 → Fin 3 → ℝ := fun a b => chiTilde B θ p (F.E a p) (F.E b p)
  let R : Fin 3 → Fin 3 → ℝ := fun a k =>
    B.slab.slice p (PhaseSlab.nabla B.slab hp (fun x => F.E a (p.1,x)) p.2 v) (F.E k p)
  have h₁ (a b : Fin 3) : diff Jt (fun q => chiTilde B θ q (F.E a q) (F.E b q)) p ((0:ℝ),v) =
      gradChi B θ p ![((0:ℝ),v),((0:ℝ),F.E a p),((0:ℝ),F.E b p)] +
        (∑ k, R a k * x k b + ∑ k, R b k * x a k) := by
    have h := gradChi_rule (B := B) (θ := θ) hp (F.smooth a) (F.smooth b) v
    have h₂ : chiTilde B θ p (PhaseSlab.nabla B.slab hp (fun x => F.E a (p.1,x)) p.2 v)
        (F.E b p) = ∑ k, R a k * x k b := by
      conv_lhs => rw [frame_expand F hp (PhaseSlab.nabla B.slab hp (fun x => F.E a (p.1,x)) p.2 v)]
      rw [map_sum,sum_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul,smul_apply,smul_eq_mul]
    have h₃ : chiTilde B θ p (F.E a p) (PhaseSlab.nabla B.slab hp (fun x => F.E b (p.1,x)) p.2 v) =
        ∑ k, R b k * x a k := by
      conv_lhs => rw [frame_expand F hp (PhaseSlab.nabla B.slab hp (fun x => F.E b (p.1,x)) p.2 v)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul,smul_eq_mul]
    rw [h₂,h₃] at h
    linarith
  have h₂ : diff Jt (shearSquare B θ) p = diff Jt (fun q => ∑ a, ∑ b,
      chiTilde B θ q (F.E a q) (F.E b q) ^ 2) p :=
    Buffer.diff_same (E := Space) (fun q hq => shearSquare_frame F hq) hp
  have hd (a b : Fin 3) : HasFDerivWithinAt (fun q => chiTilde B θ q (F.E a q) (F.E b q))
      (diff Jt (fun q => chiTilde B θ q (F.E a q) (F.E b q)) p) (side (Jt).carrier Space) p :=
    ((function_contDiff (component_smooth F a b)).differentiableOn (by simp) p
      ⟨hp,mem_univ _⟩).hasFDerivWithinAt
  have h₃ := (HasFDerivWithinAt.fun_sum (u := Finset.univ) fun a _ =>
    HasFDerivWithinAt.fun_sum (u := Finset.univ) fun b _ => (hd a b).pow 2).fderivWithin hu
  rw [h₂,Buffer.diff_space,h₃]
  simp only [sum_apply,smul_apply,h₁,smul_eq_mul]
  have h₄ := rotation_zero (x := x) (R := R) fun a k => frame_antisymm F hp v a k
  calc
    _ = ∑ a, ∑ b, (2 * (x a b * gradChi B θ p ![((0:ℝ),v),((0:ℝ),F.E a p),((0:ℝ),F.E b p)]) +
        2 * (x a b * (∑ k, R a k * x k b + ∑ k, R b k * x a k))) :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        norm_num
        ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum]
      rw [h₄,mul_zero,add_zero]

/-- `|∇J_χ| ≤ 2|χ||∇χ̃|`. -/
theorem shearSquare_gradient (hp : p.1 ∈ Icc 0 S) :
    B.slab.length p (B.slab.grad p (shearSquare B θ)) ≤
      2 * ordinaryLength B.phase θ .chi p * gradChiLength B θ p := by
  obtain ⟨F⟩ := exists_sliceFrame B.slab
  let x : Fin 3 → Fin 3 → ℝ := fun a b => chiTilde B θ p (F.E a p) (F.E b p)
  let g : Fin 3 → Fin 3 → Fin 3 → ℝ := fun c a b =>
    gradChi B θ p ![((0:ℝ),F.E c p),((0:ℝ),F.E a p),((0:ℝ),F.E b p)]
  have h₁ (c : Fin 3) : B.slab.slice p (B.slab.grad p (shearSquare B θ)) (F.E c p) =
      2 * ∑ a, ∑ b, x a b * g c a b :=
    (B.slab.grad_pair hp _ _).trans
      ((PhaseSlab.diff_slice shearSquare_smooth hp B.slab _).symm.trans
        (shearSquare_diff F hp (F.E c p)))
  have h₂ (c : Fin 3) : (∑ a, ∑ b, x a b * g c a b) ^ 2 ≤
      shearSquare B θ p * ∑ a, ∑ b, g c a b ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3))
      (fun z => x z.1 z.2) fun z => g c z.1 z.2
    simp only [Fintype.sum_prod_type] at h
    exact h.trans_eq (congrArg (· * _) (shearSquare_frame F hp).symm)
  have h₃ : ∑ c, ∑ a, ∑ b, g c a b ^ 2 ≤ gradChiLength B θ p ^ 2 := by
    rw [gradChiLength,size_vec F hp,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_).trans_le
        (triple_le (g := fun I => gradChi B θ p (fun i => F.vec (I i) p) ^ 2) fun I => sq_nonneg _)
    refine congrArg (fun m => gradChi B θ p m ^ 2) (funext fun i => ?_)
    fin_cases i <;> rfl
  have hJ : 0 ≤ shearSquare B θ p := sq_nonneg _
  have hn : 0 ≤ ordinaryLength B.phase θ .chi p := Buffer.ordinaryLength_nonneg _ _ _ _
  have hg : 0 ≤ gradChiLength B θ p := PhaseSlab.size_nonneg B.slab _
  rw [Buffer.length_eq_sqrt]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [frame_square F hp]
  calc
    _ = ∑ c, 4 * (∑ a, ∑ b, x a b * g c a b) ^ 2 :=
      Finset.sum_congr rfl fun c _ => by rw [h₁,mul_pow]; norm_num
    _ ≤ ∑ c, 4 * (shearSquare B θ p * ∑ a, ∑ b, g c a b ^ 2) :=
      Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (h₂ c) (by norm_num)
    _ = 4 * shearSquare B θ p * ∑ c, ∑ a, ∑ b, g c a b ^ 2 := by
      rw [← Finset.mul_sum,← Finset.mul_sum,mul_assoc]
    _ ≤ 4 * shearSquare B θ p * gradChiLength B θ p ^ 2 :=
      mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ = _ := by
      rw [shearSquare_eq hp]
      ring

/-- The equation of Raychaudhuri `Lτ = -J_χ - dτ` in vacuum. -/
theorem expansion_square (hp : p.1 ∈ Icc 0 S) :
    diff Jt (fun q => PhaseSlab.tau B.phase q θ) p (B.phase.L p θ) =
      -shearSquare B θ p - (B.phase.jet p θ).d * PhaseSlab.tau B.phase p θ := by
  obtain ⟨b,hb⟩ := exists_adapted hp B.phase θ
  have he : PhaseSlab.ScreenFrame B.phase p θ (axis b) :=
    ⟨fun a => (PhaseSlab.mem_iff_proj B.phase hp (mem_univ θ)).mpr
      (hb.pair.fix hp (mem_univ θ) a),hb.pair.pair⟩
  have h : shearSquare B θ p = ∑ a, ∑ c, (B.phase.jet p θ).chi (axis b a) (axis b c) ^ 2 := by
    rw [shearSquare,FixedFace.size_screen hp (mem_univ θ)
      ((chi_screen B.phase).screen p hp θ (mem_univ θ)),hb.pair.size_two hp (mem_univ θ),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [TransportCap.tau_trace B.vacuum hp (mem_univ θ),TransportCap.trace_frame hp (mem_univ θ) he,h]

end Square
end Curvature.FIO.Face
