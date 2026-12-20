import Curvature.Elliptic.QuotientEnergy.Transfer
import Curvature.Extension.Classical.Translation.Weak

/-!
# Translation of the global elliptic equation

The divergence of the H¹ forcing field lies in L². We absorb it
into the scalar source for the preliminary regularity estimate.
The sharper bound is obtained later from the original split equation.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius RealInnerProductSpace

noncomputable section

namespace Curvature.Elliptic.QuotientEnergy

open Sobolev DifferenceQuotient

variable {q : Field Mat} {a b M : ℝ} {k : Index} {u : Field ℝ} {G U V : Field Point}
    {r : L2Field ℝ} {F : H1 ℝ Point}

theorem scalar_rhs (he : Equation q G r F.value) :
    ∃ f : Field ℝ, MemLp f 2 volume ∧ ∀ φ : Test ⊤,
      (∫ x, ⟪act q G x, classicalGradient φ x⟫) = ∫ x, φ x * f x := by
  let g (i : Index) (x : Point) := F.gradient x i i
  have hm (i : Index) : MemLp (g i) 2 volume := (row_mem F i).eval_piLp i
  have hsum : MemLp (fun x => ∑ i, g i x) 2 volume :=
    memLp_finsetSum _ (fun i _ => hm i)
  refine ⟨_, (Lp.memLp r).add hsum, fun φ => ?_⟩
  have hp : MemLp φ 2 volume := φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  have h (i : Index) : (∫ x, testD [axis i] φ x * F.value x i) = -(∫ x, φ x * g i x) := by
    have hh := ((F.weak.2 i).postcomp (EuclideanSpace.proj i : Point →L[ℝ] ℝ)).equation φ
    simp only [List.length_singleton, pow_one, neg_smul, one_smul] at hh
    exact (congrArg Neg.neg hh).trans (neg_neg _) |>.symm
  rw [he, pair_test F.weak.1]
  simp only [h, Finset.sum_neg_distrib, sub_neg_eq_add, Pi.add_apply, mul_add, Finset.mul_sum]
  have hi : ∀ i ∈ (Finset.univ : Finset Index), Integrable (fun x => φ x * g i x) volume :=
    fun i _ => hp.integrable_mul (hm i)
  have hi₀ : Integrable (fun x => φ x * r x) volume := hp.integrable_mul (Lp.memLp r)
  rw [integral_add hi₀ (integrable_finsetSum _ hi), integral_finsetSum _ hi]
  exact congrArg (· + _) (integral_congr_ae (.of_forall fun _ => mul_comm _ _))

theorem translated_equation {f : Field ℝ}
    (he : ∀ φ : Test ⊤, (∫ x, ⟪U x, classicalGradient φ x⟫) = ∫ x, φ x * f x)
    (y : Point) (φ : Test ⊤) :
    (∫ x, ⟪shift y U x, classicalGradient φ x⟫) = testShift f φ y := by
  let ψ : Test ⊤ := ⟨fun x => φ (x-y), φ.contDiff.comp (contDiff_id.sub contDiff_const),
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight y), subset_univ _⟩
  have hg (x : Point) : classicalGradient ψ (x+y) = classicalGradient φ x := by
    ext i
    change fderiv ℝ (fun x => φ (x-y)) (x+y) (axis i) = _
    simp only [sub_eq_add_neg, fderiv_comp_add_right, add_neg_cancel_right]
    rfl
  have h := he ψ
  rw [← integral_add_right_eq_self (fun x => ⟪U x,classicalGradient ψ x⟫) y,
    ← integral_add_right_eq_self (fun x => ψ x * f x) y] at h
  have hx (x : Point) : ψ (x+y) = φ x := congrArg φ (add_sub_cancel_right x y)
  simp only [hg,hx] at h
  exact h

theorem weak_shift (hu : WeakGradient ⊤ u G) (y : Point) :
    WeakGradient ⊤ (shift y u) (shift y G) := by
  have h (i : Index) := Extension.Classical.translated_weak y (hu.2 i)
  exact ⟨(h 0).source, h⟩

theorem shift_energy (u : DotH1 ℝ ℝ) (y : Point) :
    ∃ v : DotH1 ℝ ℝ, ⇑v.gradient =ᵐ[volume] shift y u.gradient - ⇑u.gradient := by
  have he := WeakGradient.add (weak_shift u.weak y) (WeakGradient.smul u.weak (-1:ℝ))
  rw [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at he
  obtain ⟨v, _, hv⟩ := Homogeneous.exists_representative ℝ he
    ((shift_mem (Lp.memLp u.value) _).sub (Lp.memLp _))
    ((shift_mem (Lp.memLp u.gradient) _).sub (Lp.memLp _))
  exact ⟨v, hv⟩

theorem action_increment (h : Ellipticity q a b M) (k : Index) (t : ℝ) (x v : Point) :
    ‖act q (fun _ => v) (x + t • axis k) - act q (fun _ => v) x‖ ≤ M * ‖v‖ * |t| := by
  let L : Mat →L[ℝ] Point := (matrixAction 3).flip v
  have ha : ∀ y, ‖L (coord k q y)‖ ≤ M * ‖v‖ := by
    have hc : Continuous (fun y => min ‖L (coord k q y)‖ (M * ‖v‖)) :=
      (L.continuous.comp (coord_smooth h.smooth k).continuous).norm.min continuous_const
    have he : (fun y => min ‖L (coord k q y)‖ (M * ‖v‖)) =ᵐ[volume] fun y => ‖L (coord k q y)‖ :=
      (h.partial_bound k).mono fun y hy => min_eq_left ((euclideanOperator _).le_of_opNorm_le hy v)
    have hh := Measure.eq_of_ae_eq he hc (L.continuous.comp (coord_smooth h.smooth k).continuous).norm
    exact fun y => (min_eq_left_iff.mp (congrFun hh y))
  let p := fun s : ℝ => L (q (x+s • axis k))
  have hd (s : ℝ) : HasDerivAt p (L (coord k q (x+s • axis k))) s := by
    have hd' := ((hasDerivAt_id' s).smul_const (axis k)).const_add x
    rw [one_smul] at hd'
    exact L.hasFDerivAt.comp_hasDerivAt s
      ((h.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hd')
  have hh := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (hd s).differentiableAt) (fun s _ => (hd s).deriv.symm ▸ ha (x+s • axis k))
      (mem_univ 0) (mem_univ t)
  simpa only [p, zero_smul, add_zero, sub_zero, Real.norm_eq_abs] using! hh

end Curvature.Elliptic.QuotientEnergy
