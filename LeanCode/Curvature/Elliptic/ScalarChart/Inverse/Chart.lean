import Curvature.Elliptic.ScalarChart.Inverse.Euclidean

/-!
# Perturbation by a small chart metric and the product with a cutoff

Second part of Lemma `st:preliminaries:reference-initial:inverse`. The difference of the
two operators is absorbed on compact tests. The commutator with a cutoff has a first order
term with a square integrable coefficient and a second order term.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Elliptic.ScalarChart.Inverse

open Sobolev (classicalGradient axis S₃)
open Exterior.Interior.Cutoff (contract_le)

variable {g : Field Mat}

/-- The array of products of two vectors. -/
def outer (a c : Point) : Hessian ℝ := WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => a i * c j

theorem norm_outer (a c : Point) : ‖outer a c‖ = ‖a‖ * ‖c‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Sobolev.gradient_norm_sq,EuclideanSpace.norm_sq_eq a,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.norm_sq_eq (outer a c i),EuclideanSpace.norm_sq_eq c,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    change ‖a i * c j‖ ^ 2 = _
    rw [norm_mul,mul_pow]

theorem pair_le (A : Mat) (a c : Point) : ‖∑ i, ∑ j, A i j * (a i * c j)‖ ≤ ‖A‖ * (‖a‖ * ‖c‖) :=
  (contract_le A (outer a c)).trans_eq (by rw [norm_outer])

/-- The difference between the chart operator and the Laplacian. -/
theorem difference (g : Field Mat) (v : Field ℝ) (x : Point) :
    ‖classical g v x - lap v x‖ ≤
      ‖(g x)⁻¹ - 1‖ * ‖hess v x‖ + ‖b g x‖ * ‖classicalGradient v x‖ := by
  have he : classical g v x - lap v x =
      (∑ i, ∑ j, ((g x)⁻¹ - 1) i j * hess v x i j) + ⟪b g x,classicalGradient v x⟫ := by
    have h₁ : (∑ i, ∑ j, ((g x)⁻¹ - 1) i j * hess v x i j) =
        (∑ i, ∑ j, (g x)⁻¹ i j * hess v x i j) - lap v x := by
      simp only [Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib,Matrix.one_apply,ite_mul,one_mul,
        zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
      rfl
    have h₂ : ⟪b g x,classicalGradient v x⟫ = ∑ j, b g x j * classicalGradient v x j := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [h₁,h₂,classical,expression]
    ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (contract_le _ _) (norm_inner_le_norm _ _))

section Product

variable {a u : Field ℝ} (ha : ContDiff ℝ ∞ a) (hu : ContDiff ℝ ∞ u)
include ha hu

theorem gradient_mul (x : Point) (i : Index) : classicalGradient (fun x => a x * u x) x i =
    a x * classicalGradient u x i + classicalGradient a x i * u x :=
  congrFun (Flat.D_smul ha hu i) x

theorem hess_mul (x : Point) (i j : Index) : hess (fun x => a x * u x) x i j =
    a x * hess u x i j + classicalGradient a x i * classicalGradient u x j +
      (classicalGradient a x j * classicalGradient u x i + hess a x i j * u x) := by
  have hj : CZ.D j (fun x => a x * u x) = fun x => a x * CZ.D j u x + CZ.D j a x * u x :=
    Flat.D_smul ha hu j
  rw [hess_entry (ha.mul hu),hess_entry hu,hess_entry ha,hj,
    Flat.D_add (ha.mul (CZ.D_smooth j hu)) ((CZ.D_smooth j ha).mul hu)]
  exact congrArg₂ (· + ·) (congrFun (Flat.D_smul ha (CZ.D_smooth j hu) i) x)
    (congrFun (Flat.D_smul (CZ.D_smooth j ha) hu i) x)

/-- The error after multiplication with a cutoff. -/
theorem commutator (g : Field Mat) (x : Point) :
    ‖classical g (fun x => a x * u x) x - a x * classical g u x‖ ≤
      ‖classicalGradient a x‖ * (2 * ‖(g x)⁻¹‖ * ‖classicalGradient u x‖ + ‖u x‖ * ‖b g x‖) +
        ‖(g x)⁻¹‖ * (‖hess a x‖ * ‖u x‖) := by
  set A := (g x)⁻¹
  set α := classicalGradient a x
  set β := classicalGradient u x
  have he : classical g (fun x => a x * u x) x - a x * classical g u x =
      (∑ i, ∑ j, A i j * (α i * β j)) + (∑ i, ∑ j, A i j * (β i * α j)) +
        ((∑ i, ∑ j, A i j * hess a x i j) * u x + u x * ⟪b g x,α⟫) := by
    have h₂ : ⟪b g x,α⟫ = ∑ j, b g x j * α j := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [h₂,classical,classical,expression,expression]
    change (∑ i, ∑ j, A i j * hess (fun x => a x * u x) x i j) + ∑ j, b g x j * _ -
      a x * ((∑ i, ∑ j, A i j * hess u x i j) + ∑ j, b g x j * β j) = _
    simp only [hess_mul ha hu,gradient_mul ha hu,Fin.sum_univ_three]
    ring
  rw [he]
  have h₁ := pair_le A α β
  have h₂ := pair_le A β α
  have h₃ : ‖(∑ i, ∑ j, A i j * hess a x i j) * u x‖ ≤ ‖A‖ * ‖hess a x‖ * ‖u x‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (contract_le _ _) (norm_nonneg _)
  have h₄ : ‖u x * ⟪b g x,α⟫‖ ≤ ‖u x‖ * (‖b g x‖ * ‖α‖) := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
  linarith

end Product

section Perturbation

variable (hg : Metric g) {p p₁ : ℝ≥0∞} [ENNReal.HolderTriple 3 p₁ p] (hp : 1 ≤ p) {K : ℝ} (hK : 0 < K)
  (hs : eLpNorm (fun x => (g x)⁻¹ - 1) ⊤ volume + eLpNorm (b g) 3 volume ≤ ENNReal.ofReal (2*K)⁻¹)
  {v : Field ℝ} (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v)
  (h₁ : eLpNorm (hess v) p volume ≤ ENNReal.ofReal K * eLpNorm (lap v) p volume)
  (h₂ : eLpNorm (classicalGradient v) p₁ volume ≤ ENNReal.ofReal K * eLpNorm (lap v) p volume)
include hg hp hK hs hv hk h₁ h₂

/-- The Laplacian is controlled by the chart operator on compact tests. -/
theorem absorb : eLpNorm (lap v) p volume ≤ 2 * eLpNorm (classical g v) p volume := by
  have hi : Continuous fun x => (g x)⁻¹ - (1 : Mat) := hg.inverse_smooth.continuous.sub continuous_const
  have hH := (hess_smooth hv).continuous
  have hG := (gradient_smooth hv).continuous
  have hb := hg.b_smooth.continuous
  have hc : Continuous (classical g v) := by
    unfold classical expression
    refine (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_).add
      (continuous_finsetSum _ fun j _ => ?_)
    · exact ((RicciCoordinates.coord i j).continuous.comp hg.inverse_smooth.continuous).mul
        ((PiLp.continuous_apply 2 _ j).comp ((PiLp.continuous_apply 2 _ i).comp hH))
    · exact ((PiLp.continuous_apply 2 _ j).comp hb).mul ((PiLp.continuous_apply 2 _ j).comp hG)
  set l := eLpNorm (lap v) p volume with hl
  have ht : l ≠ ⊤ := ((lap_smooth hv).continuous.memLp_of_hasCompactSupport (lap_support hk)).2.ne
  have hd : eLpNorm (fun x => classical g v x - lap v x) p volume ≤ l / 2 := by
    have ha : eLpNorm (fun x => ‖(g x)⁻¹ - 1‖ • ‖hess v x‖) p volume ≤
        eLpNorm (fun x => (g x)⁻¹ - 1) ⊤ volume * eLpNorm (hess v) p volume := by
      have h := eLpNorm_smul_le_mul_eLpNorm (p := ⊤) (q := p) (r := p) (μ := volume)
        hH.norm.aestronglyMeasurable hi.norm.aestronglyMeasurable
      rwa [eLpNorm_norm,eLpNorm_norm] at h
    have hb' : eLpNorm (fun x => ‖b g x‖ • ‖classicalGradient v x‖) p volume ≤
        eLpNorm (b g) 3 volume * eLpNorm (classicalGradient v) p₁ volume := by
      have h := eLpNorm_smul_le_mul_eLpNorm (p := 3) (q := p₁) (r := p) (μ := volume)
        hG.norm.aestronglyMeasurable hb.norm.aestronglyMeasurable
      rwa [eLpNorm_norm,eLpNorm_norm] at h
    calc _ ≤ eLpNorm ((fun x => ‖(g x)⁻¹ - 1‖ • ‖hess v x‖) +
          fun x => ‖b g x‖ • ‖classicalGradient v x‖) p volume := by
          refine eLpNorm_mono fun x => (difference g v x).trans (le_abs_self _)
      _ ≤ _ := eLpNorm_add_le (hi.norm.smul hH.norm).aestronglyMeasurable
          (hb.norm.smul hG.norm).aestronglyMeasurable hp
      _ ≤ (eLpNorm (fun x => (g x)⁻¹ - 1) ⊤ volume + eLpNorm (b g) 3 volume) *
          (ENNReal.ofReal K * l) := by
          rw [add_mul]
          exact add_le_add (ha.trans (mul_le_mul_right h₁ _)) (hb'.trans (mul_le_mul_right h₂ _))
      _ ≤ ENNReal.ofReal (2*K)⁻¹ * (ENNReal.ofReal K * l) := mul_le_mul_left hs _
      _ = l / 2 := by
          rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),
            show (2*K)⁻¹ * K = 2⁻¹ by field_simp,ENNReal.ofReal_inv_of_pos two_pos,
            ENNReal.ofReal_ofNat,mul_comm,ENNReal.div_eq_inv_mul,mul_comm]
  have hm : l ≤ eLpNorm (classical g v) p volume + l / 2 := by
    have hz : lap v = classical g v - fun x => classical g v x - lap v x := by
      funext x
      simp
    calc l = eLpNorm (classical g v - fun x => classical g v x - lap v x) p volume := by rw [hl,← hz]
      _ ≤ _ := (eLpNorm_sub_le hc.aestronglyMeasurable
          (hc.sub (lap_smooth hv).continuous).aestronglyMeasurable hp).trans (add_le_add_right hd _)
  have hh : l / 2 ≠ ⊤ := ENNReal.div_ne_top ht two_ne_zero
  have hq : l / 2 ≤ eLpNorm (classical g v) p volume := by
    refine (ENNReal.add_le_add_iff_right hh).mp ?_
    rwa [ENNReal.add_halves]
  calc l = 2 * (l / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    _ ≤ _ := mul_le_mul_right hq _

theorem compact_estimate :
    eLpNorm (hess v) p volume ≤ ENNReal.ofReal (2*K) * eLpNorm (classical g v) p volume ∧
    eLpNorm (classicalGradient v) p₁ volume ≤
      ENNReal.ofReal (2*K) * eLpNorm (classical g v) p volume := by
  have h := absorb hg hp hK hs hv hk h₁ h₂
  have he : ENNReal.ofReal K * (2 * eLpNorm (classical g v) p volume) =
      ENNReal.ofReal (2*K) * eLpNorm (classical g v) p volume := by
    rw [ENNReal.ofReal_mul two_pos.le,ENNReal.ofReal_ofNat]
    ring
  exact ⟨h₁.trans ((mul_le_mul_right h _).trans_eq he),h₂.trans ((mul_le_mul_right h _).trans_eq he)⟩

end Perturbation

end Curvature.Elliptic.ScalarChart.Inverse
