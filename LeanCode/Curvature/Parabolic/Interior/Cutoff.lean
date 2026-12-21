import Curvature.Parabolic.Interior.Calculus

/-!
# A product cutoff on a closed parabolic cylinder

Lemma 21.22 (`st:fd023-2:buffer-hessian`). Choose a common
bound for all translations. Positivity excludes the lateral
and bottom faces while permitting a maximum at the top.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Parabolic.Interior
open Graph (Plane)
open Sobolev (axis directional)
open Cutoffs (spatial temporal)

structure Cutoff (z : Event) (r R B : ℝ) (ψ : Event → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  range : ∀ x, ψ x ∈ Icc (0:ℝ) 1
  one : ∀ x ∈ Q z r, ψ x = 1
  active : ∀ x ∈ Q z R, 0 < ψ x → z.1-R^2 < x.1 ∧ x.2 ∈ ball z.2 R
  first : ∀ x i, |D ψ x i| ≤ B
  second : ∀ x i j, |D (D ψ) x i j| ≤ B
  time : ∀ x, |dt ψ x| ≤ B

namespace Cutoff
variable (T : ℝ → ℝ) (S : Plane → ℝ)

def product (x : Event) := T x.1 * S x.2

theorem product_smooth (ht : ContDiff ℝ ∞ T) (hs : ContDiff ℝ ∞ S) :
    ContDiff ℝ ∞ (product T S) :=
  (ht.comp contDiff_fst).mul (hs.comp contDiff_snd)

theorem product_D (x : Event) (i : Fin 2) :
    D (product T S) x i = T x.1 * directional [axis i] S x.2 := by
  change fderiv ℝ (T x.1 • S) x.2 (axis i) = _
  rw [fderiv_const_smul_field]
  rfl

theorem product_DD (ht : ContDiff ℝ ∞ T) (hs : ContDiff ℝ ∞ S)
    (x : Event) (i j : Fin 2) :
    D (D (product T S)) x i j = T x.1 * directional [axis i,axis j] S x.2 := by
  have hd := D_smooth isOpen_univ (product_smooth T S ht hs).contDiffOn
  rw [← DD_column (((contDiffOn_univ.mp hd).differentiable (by simp)) x)]
  simp_rw [product_D]
  exact product_D T (directional [axis j] S) x i

theorem product_dt (ht : ContDiff ℝ ∞ T) (hs : ContDiff ℝ ∞ S) (x : Event) :
    dt (product T S) x = deriv T x.1 * S x.2 := by
  have h := ((product_smooth T S ht hs).differentiable (by simp) x).hasFDerivAt
  have h' := h.comp_hasDerivAt x.1 ((hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2))
  exact h'.unique (((ht.differentiable (by simp) x.1).hasDerivAt).mul_const (S x.2))

end Cutoff

theorem cutoff {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : Event, ∃ ψ : Event → ℝ, Cutoff z r R B ψ := by
  let b := (r+R)/2
  have h₁ : r < b := by unfold b; linarith
  have h₂ : b < R := by unfold b; linarith
  have hl : r^2 < b^2 := by nlinarith
  have hu : b^2 < R^2 := by nlinarith
  let a := fun n : ℕ => Cutoffs.constant n * ((b-r)⁻¹)^n
  let d := Cutoffs.constant 1 / (b^2-r^2)
  let B := max 0 (max d (max (a 1) (a 2)))
  refine ⟨B,le_max_left _ _,fun z => ?_⟩
  let T := temporal (z.1-b^2) (z.1-r^2)
  let S := spatial z.2 r b
  have hlt : z.1-b^2 < z.1-r^2 := by linarith
  obtain ⟨ht,hT,ht₀,ht₁,hdt⟩ := Cutoffs.temporal_cutoff hlt
  obtain ⟨hs,_,hS,hs₁,_,_⟩ := Cutoffs.spatial_cutoff z.2 hr h₁
  refine ⟨Cutoff.product T S,Cutoff.product_smooth T S ht hs,?_,?_,?_,?_,?_,?_⟩
  · intro x
    exact ⟨mul_nonneg (hT _).1 (hS _).1,mul_le_one₀ (hT _).2 (hS _).1 (hS _).2⟩
  · intro x hx
    exact (congrArg₂ (· * ·) (ht₁ _ hx.1.1) (hs₁ hx.2)).trans (one_mul _)
  · intro x _ h
    change 0 < temporal (z.1-b^2) (z.1-r^2) x.1 * spatial z.2 r b x.2 at h
    constructor
    · by_contra! hne
      rw [ht₀ _ (by linarith),zero_mul] at h
      exact lt_irrefl _ h
    · rw [mem_ball,dist_eq_norm]
      by_contra! hne
      rw [Cutoffs.spatial_zero hr h₁ (h₂.le.trans hne),mul_zero] at h
      exact lt_irrefl _ h
  · intro x i
    rw [Cutoff.product_D,abs_mul,abs_of_nonneg (hT _).1]
    have hi := Cutoffs.ordered z.2 hr h₁ [i] x.2
    exact (mul_le_of_le_one_left (abs_nonneg _) (hT _).2).trans
      ((le_trans (Real.norm_eq_abs _).ge hi).trans ((le_max_left (a 1) (a 2)).trans
        ((le_max_right d _).trans (le_max_right 0 _))))
  · intro x i j
    rw [Cutoff.product_DD _ _ ht hs,abs_mul,abs_of_nonneg (hT _).1]
    have hi := Cutoffs.ordered z.2 hr h₁ [i,j] x.2
    exact (mul_le_of_le_one_left (abs_nonneg _) (hT _).2).trans
      ((le_trans (Real.norm_eq_abs _).ge hi).trans ((le_max_right (a 1) (a 2)).trans
        ((le_max_right d _).trans (le_max_right 0 _))))
  · intro x
    rw [Cutoff.product_dt _ _ ht hs,abs_mul,abs_of_nonneg (hS _).1]
    have h := hdt x.1
    rw [Real.norm_eq_abs,show z.1-r^2-(z.1-b^2) = b^2-r^2 by ring] at h
    exact (mul_le_of_le_one_right (abs_nonneg _) (hS _).2).trans
      (h.trans ((le_max_left d _).trans (le_max_right 0 _)))

end Curvature.Parabolic.Interior
