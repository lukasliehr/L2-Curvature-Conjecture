import Curvature.Optical.NormalRays.Symbol.First
import Curvature.Optical.PhaseLevels.Tangent

/-!
# The null direction of a phase

For `st:fd031-1:phase-levels`. The metric product with `n(T+σN)` is a nonzero multiple of the
differential of the phase, by the phase equation. Since the vector also lies in the kernel of the
differential, it spans the radical of the metric on this kernel.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.NormalData
open Angular (Sphere Space)

variable {B : NormalBounds} (D : NormalData B)

/-- The unit gradient `N = ∇_{g_t}u / |∇_{g_t}u|`. -/
def unitGradient (u : Family) (t : ℝ) (x : Space) (w : Sphere) : Space :=
  (D.length t x (D.grad u t x w))⁻¹ • D.grad u t x w

/-- The ray tangent `n(T + σN)`. -/
def rayTangent (σ : Sign) (u : Family) (w : Sphere) (z : Event) : Event :=
  D.n z • (D.T z + σ.val • ((0:ℝ),D.unitGradient u z.1 z.2 w))

theorem spacetime_add_left (z a b y : Event) :
    D.spacetime z (a + b) y = D.spacetime z a y + D.spacetime z b y := by
  simp only [spacetime,bilinear,Prod.fst_add,Prod.snd_add,inner_add_left]
  ring

theorem spacetime_smul_left (z : Event) (c : ℝ) (a y : Event) :
    D.spacetime z (c • a) y = c * D.spacetime z a y := by
  simp only [spacetime,bilinear,Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,smul_eq_mul]
  ring

theorem spacetime_add_right (z a y y' : Event) :
    D.spacetime z a (y + y') = D.spacetime z a y + D.spacetime z a y' := by
  simp only [spacetime,bilinear,Prod.fst_add,Prod.snd_add,map_add,inner_add_right]
  ring

theorem spacetime_smul_right (z a : Event) (c : ℝ) (y : Event) :
    D.spacetime z a (c • y) = c * D.spacetime z a y := by
  simp only [spacetime,bilinear,Prod.smul_fst,Prod.smul_snd,map_smul,real_inner_smul_right,
    smul_eq_mul]
  ring

/-- The spacetime metric is nondegenerate at each point of the slab. -/
theorem spacetime_nondegenerate {t : ℝ} (ht : t ∈ Icc 0 B.L) (x : Space) {v : Event}
    (h : ∀ y, D.spacetime (t,x) v y = 0) : v = 0 := by
  have h₁ : v.1 = 0 := by
    have hh := h (1,0)
    simp only [spacetime,bilinear,map_zero,inner_zero_right,add_zero,mul_one] at hh
    exact (mul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 (D.n_pos ht x).ne'))
  have h₂ : v.2 = 0 := by
    have hh := h (0,v.2)
    simp only [spacetime,mul_zero,zero_add] at hh
    have hm := (D.metric t ht x v.2).1
    rw [hh] at hm
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hm B.lower_pos) (sq_nonneg _)))
  exact Prod.ext h₁ h₂

/-- The radical of the spacetime metric on a subspace: its vectors orthogonal to all of it. -/
def radical (z : Event) (V : Submodule ℝ Event) : Submodule ℝ Event where
  carrier := {v | v ∈ V ∧ ∀ y ∈ V, D.spacetime z v y = 0}
  add_mem' ha hb := ⟨V.add_mem ha.1 hb.1,fun y hy => by
    rw [D.spacetime_add_left,ha.2 y hy,hb.2 y hy,add_zero]⟩
  zero_mem' := ⟨V.zero_mem,fun y _ => by simp [spacetime,bilinear]⟩
  smul_mem' c v hv := ⟨V.smul_mem c hv.1,fun y hy => by
    rw [D.spacetime_smul_left,hv.2 y hy,mul_zero]⟩

theorem mem_radical {z : Event} {V : Submodule ℝ Event} {v : Event} :
    v ∈ D.radical z V ↔ v ∈ V ∧ ∀ y ∈ V, D.spacetime z v y = 0 := Iff.rfl

section Point
variable {σ : Sign} {I : Set ℝ} {u : Family} {t : ℝ} {x : Space} {w : Sphere}

theorem sign_square (σ : Sign) : σ.val * σ.val = 1 := by
  rcases σ.property with h | h <;> rw [h] <;> norm_num

theorem momentum_ne (hd : Dx (slice u t) w x ≠ 0) : momentum u t x w ≠ 0 := fun h =>
  hd ((InnerProductSpace.toDual ℝ Space).symm.map_eq_zero_iff.mp h)

variable (ht : t ∈ Icc 0 B.L)
include ht

/-- The gradient has positive length where the differential does not vanish. -/
theorem grad_length_pos (hd : Dx (slice u t) w x ≠ 0) : 0 < D.length t x (D.grad u t x w) := by
  have h := D.rho_pos ht x (momentum_ne hd)
  rw [D.rho_eq ht] at h
  exact pos_of_mul_pos_right h (D.n_pos ht x).le

theorem grad_square : Dx (slice u t) w x (D.grad u t x w) = D.length t x (D.grad u t x w)^2 := by
  have h : bilinear (D.g (t,x)) (D.grad u t x w) (D.grad u t x w) =
      Dx (slice u t) w x (D.grad u t x w) := D.duality ht x _ _
  rw [length,Real.sq_sqrt ?_,h]
  exact (mul_nonneg B.lower_pos.le (sq_nonneg _)).trans (D.metric t ht x _).1

theorem rayTangent_eq : D.rayTangent σ u w (t,x) =
    (1,(σ.val * D.n (t,x) * (D.length t x (D.grad u t x w))⁻¹) • D.grad u t x w) := by
  have hn := (D.n_pos ht x).ne'
  refine Prod.ext ?_ ?_
  · simp [rayTangent,T,hn]
  · simp only [rayTangent,T,unitGradient,Prod.smul_snd,Prod.snd_add,zero_add,smul_smul]
    congr 1
    ring

/-- The ray tangent is `∂_t - H_p·∂_x`. -/
theorem rayTangent_hamilton (hd : Dx (slice u t) w x ≠ 0) :
    D.rayTangent σ u w (t,x) = (1,-D.Hp σ t x (momentum u t x w)) := by
  have hn := (D.n_pos ht x).ne'
  have hq : op (D.Q (t,x)) (momentum u t x w) = D.n (t,x)^2 • D.grad u t x w :=
    DFunLike.congr_fun (map_smul (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ))
      (D.n (t,x)^2) (D.G (t,x))) _
  rw [D.rayTangent_eq ht,D.Hp_formula σ ht x (momentum_ne hd),hq,smul_smul,← neg_smul,D.rho_eq ht]
  congr 2
  change _ = -(-σ.val / (D.n (t,x) * D.length t x (D.grad u t x w)) * D.n (t,x)^2)
  have hl := (D.grad_length_pos ht hd).ne'
  field_simp

end Point

section Phase
variable {D} {σ : Sign} {I : Set ℝ} {u : Family} {t : ℝ} {x : Space} {w : Sphere}
    (hu : D.Phase σ I u) (ht : t ∈ I)
include hu ht

/-- The phase equation in the differential. -/
theorem Phase.differential_eq (y : Event) : differential I u w (t,x) y =
    -(σ.val * D.n (t,x) * D.length t x (D.grad u t x w)) * y.1 + Dx (slice u t) w x y.2 := by
  rw [hu.differential_apply ht,H,D.rho_eq (hu.window.subset ht)]
  change y.1 * (-σ.val * (D.n (t,x) * D.length t x (D.grad u t x w))) + _ = _
  ring

theorem Phase.differential_ne (hd : Dx (slice u t) w x ≠ 0) :
    differential I u w (t,x) ≠ 0 := by
  obtain ⟨v,hv⟩ := DFunLike.ne_iff.mp hd
  refine DFunLike.ne_iff.mpr ⟨(0,v),?_⟩
  rw [hu.differential_eq ht,mul_zero,zero_add]
  exact hv

/-- The metric product with the ray tangent is a multiple of the differential of the phase. -/
theorem Phase.spacetime_ray (hd : Dx (slice u t) w x ≠ 0) (y : Event) :
    D.spacetime (t,x) (D.rayTangent σ u w (t,x)) y =
      σ.val * D.n (t,x) * (D.length t x (D.grad u t x w))⁻¹ * differential I u w (t,x) y := by
  have ht' := hu.window.subset ht
  have hl := (D.grad_length_pos ht' hd).ne'
  have hs := sign_square σ
  have hg : bilinear (D.g (t,x)) (D.grad u t x w) y.2 = Dx (slice u t) w x y.2 := by
    rw [bilinear_symm (D.symmetric t ht' x)]
    exact D.duality ht' x _ _
  rw [hu.differential_eq ht,D.rayTangent_eq ht',spacetime]
  simp only [bilinear,real_inner_smul_left] at hg ⊢
  rw [hg]
  field_simp
  linear_combination (D.n (t,x)^2 * D.length t x (D.grad u t x w) * y.1) * hs

/-- The ray tangent is tangent to the levels. -/
theorem Phase.differential_ray (hd : Dx (slice u t) w x ≠ 0) :
    differential I u w (t,x) (D.rayTangent σ u w (t,x)) = 0 := by
  have ht' := hu.window.subset ht
  have hl := (D.grad_length_pos ht' hd).ne'
  rw [hu.differential_eq ht,D.rayTangent_eq ht',map_smul,D.grad_square ht',smul_eq_mul]
  field_simp
  ring

/-- The radical of the metric on the kernel of the differential is the ray direction. -/
theorem Phase.radical_eq (hd : Dx (slice u t) w x ≠ 0) :
    D.radical (t,x) (LinearMap.ker (differential I u w (t,x)).toLinearMap) =
      Submodule.span ℝ {D.rayTangent σ u w (t,x)} := by
  have ht' := hu.window.subset ht
  have hl := D.grad_length_pos ht' hd
  have hn := D.n_pos ht' x
  have hs : σ.val ≠ 0 := left_ne_zero_of_mul_eq_one (sign_square σ)
  set k := σ.val * D.n (t,x) * (D.length t x (D.grad u t x w))⁻¹ with hk
  have hk₀ : k ≠ 0 := mul_ne_zero (mul_ne_zero hs hn.ne') (inv_ne_zero hl.ne')
  obtain ⟨p,hp⟩ := DFunLike.ne_iff.mp (hu.differential_ne ht hd)
  have hp' : differential I u w (t,x) p ≠ 0 := hp
  apply le_antisymm
  · rintro v ⟨-,hv⟩
    refine Submodule.mem_span_singleton.mpr
      ⟨D.spacetime (t,x) v p / (k * differential I u w (t,x) p),?_⟩
    refine (sub_eq_zero.mp (D.spacetime_nondegenerate ht' x fun y => ?_)).symm
    have hy := hv (y + (-(differential I u w (t,x) y / differential I u w (t,x) p)) • p) (by
      change differential I u w (t,x) _ = 0
      rw [map_add,map_smul,smul_eq_mul]
      field_simp
      ring)
    rw [D.spacetime_add_right,D.spacetime_smul_right] at hy
    rw [sub_eq_add_neg,← neg_smul,D.spacetime_add_left,D.spacetime_smul_left,
      hu.spacetime_ray ht hd,← hk]
    field_simp at hy ⊢
    linear_combination hy
  · rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨hu.differential_ray ht hd,fun y hy => ?_⟩
    rw [hu.spacetime_ray ht hd,show differential I u w (t,x) y = 0 from hy,mul_zero]

/-- The ray tangent is future-pointing. -/
theorem Phase.ray_future : 0 < (D.rayTangent σ u w (t,x)).1 ∧
    D.spacetime (t,x) (D.rayTangent σ u w (t,x)) (D.T (t,x)) = -D.n (t,x) ∧
    D.spacetime (t,x) (D.rayTangent σ u w (t,x)) (D.T (t,x)) < 0 := by
  have ht' := hu.window.subset ht
  have hn := D.n_pos ht' x
  have h : D.spacetime (t,x) (D.rayTangent σ u w (t,x)) (D.T (t,x)) = -D.n (t,x) := by
    rw [D.rayTangent_eq ht',spacetime]
    simp only [T,bilinear,map_zero,inner_zero_right,add_zero,one_mul]
    field_simp
  refine ⟨?_,h,?_⟩
  · rw [D.rayTangent_eq ht']
    exact one_pos
  · rw [h]
    exact neg_lt_zero.mpr hn

end Phase
end Curvature.Optical.NormalData
