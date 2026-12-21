import Curvature.DivCurl.Recovery.Current.Identity
import Curvature.Geometry.CurvatureTensor

/-!
# Pointwise estimates for intrinsic recovery

In Step 3 of `st:a21-intrinsic-recovery:bounds`, one common bound on
the components of the trace and alternating part suffices. All costs
below depend only on the number of uncontracted output slots.
-/

open Module Set
open scoped ContDiff Manifold

noncomputable section

namespace Curvature.DivCurl.Recovery.Current

open Tensor

def vectorCost (n : ℕ) : ℝ := 18 * 3^n
def errorCost (n : ℕ) : ℝ := 27 * (n+1 : ℝ) * 3^n
def traceCost (n : ℕ) : ℝ := (11/2) * 3^n

theorem vectorCost_nonneg (n : ℕ) : 0 ≤ vectorCost n := by unfold vectorCost; positivity
theorem errorCost_nonneg (n : ℕ) : 0 ≤ errorCost n := by unfold errorCost; positivity
theorem traceCost_nonneg (n : ℕ) : 0 ≤ traceCost n := by unfold traceCost; positivity

private theorem abs_product {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x*y| ≤ X*Y :=
  (abs_mul x y).trans_le (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx))

private theorem sum_bound {A : Type*} [Fintype A] {f : A → ℝ} {C : ℝ}
    (h : ∀ a, |f a| ≤ C) : |∑ a, f a| ≤ Fintype.card A * C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ => h a).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [Fintype ι] [DecidableEq ι]
    {g : BilinearField 𝓘(ℝ, E) M} {p : M} {n : ℕ}
    (hg : IsRiemannian 𝓘(ℝ, E) g) (b : Basis ι ℝ E) (s : Fin (n+1))
    (F : Field E M 0 (n+1))

local notation "dF" => covariantDerivative b hg.toSmoothMetric F

private theorem component_le {r : ℕ} (e : Frame hg p) (T : Field E M 0 r) (J : Fin r → Spatial) :
    |components e.val 0 r (T p) (Fin.elim0,J)| ≤ hg.tensorNorm (T p) := by
  rw [tensorNorm_components hg e T]
  apply le_of_sq_le_sq _ (arrayNorm_nonneg _)
  rw [sq_abs,arrayNorm_sq]
  exact Finset.single_le_sum (f := fun z => components e.val 0 r (T p) z ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

private theorem curvature_le (e : Frame hg p) (i j k l : Spatial) :
    |curvature hg e i j k l| ≤ hg.tensorNorm (hg.curvatureTensor p) := by
  have h := component_le hg e hg.curvatureTensor ![i,j,k,l]
  rw [components_eq_evaluate, SmoothMetric.curvatureTensor_apply] at h
  exact h

theorem error_bound (e : Frame hg p) :
    |error hg s e F| ≤ errorCost n * hg.tensorNorm (hg.curvatureTensor p) *
      hg.tensorNorm (F p)^2 := by
  have ha (i j : Spatial) (I : Fin n → Spatial) :
      |action hg s e F i j i I| ≤
        (Fintype.card (Fin (n+1)) : ℝ) *
          (Fintype.card Spatial * (hg.tensorNorm (hg.curvatureTensor p) * hg.tensorNorm (F p))) := by
    unfold action
    dsimp only
    rw [abs_neg]
    exact sum_bound fun _ => sum_bound fun _ =>
      abs_product (curvature_le hg e _ _ _ _) (component_le hg e F _)
  unfold error
  refine (sum_bound fun i => sum_bound fun j => sum_bound fun I =>
    abs_product (component_le hg e F _) (ha i j I)).trans_eq ?_
  simp only [Fintype.card_fun, Spatial, Fintype.card_fin, Nat.cast_add, Nat.cast_pow,
    Nat.cast_one, Nat.cast_ofNat, errorCost]
  ring

theorem vector_bound (e : Frame hg p) :
    Real.sqrt (g p (vector hg b s F p) (vector hg b s F p)) ≤
      vectorCost n * hg.tensorNorm (F p) * hg.tensorNorm (dF p) := by
  let V := vector hg b s F p
  let v := hg.tensorNorm (F p)
  let z := hg.tensorNorm (dF p)
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have he (i : Spatial) : |e.val.repr V i| ≤ 6 * 3^n * v * z := by
    unfold V
    rw [vector_component_eq]
    have h₁ (i I) : |entry s e.val (F p) i I| ≤ v := component_le hg e F _
    have h₂ (i j I) : |P s e.val (dF p) i j I| ≤ z := component_le hg e dF _
    refine (sum_bound fun j => sum_bound fun I =>
      (abs_sub _ _).trans (add_le_add (abs_product (h₁ j I) (h₂ j i I))
        (abs_product (h₁ i I) (h₂ j j I)))).trans_eq ?_
    simp only [Fintype.card_fun,Spatial,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
    ring
  change Real.sqrt ((g p).toBilinForm V V) ≤ vectorCost n * v * z
  rw [e.property.squared]
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (mul_nonneg (vectorCost_nonneg _) hv) hz,?_⟩
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    sq_le_sq.mpr ((he i).trans (le_abs_self _))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,show Fintype.card Spatial = 3 by rfl]
  norm_num [vectorCost]
  nlinarith only [sq_nonneg ((3:ℝ)^n * v * z)]

variable {b F}

/-- Local inequality to test by the square of a compact cutoff. -/
theorem divergence_lower (hF : RegularOn b ∞ F univ) (e : Frame hg p) {d : ℝ}
    (hD : ∀ I, |D s e.val (dF p) I| ≤ d)
    (hH : ∀ i j I, |H s e.val (dF p) i j I| ≤ d) :
    hg.tensorNorm (dF p)^2 ≤ hg.divergence (vector hg b s F) p +
      traceCost n * d^2 + errorCost n * hg.tensorNorm (hg.curvatureTensor p) *
        hg.tensorNorm (F p)^2 := by
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun I _ =>
    sq_le_sq.mpr ((hD I).trans (le_abs_self _))
  have h₂ := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      Finset.sum_le_sum (s := Finset.univ) fun I _ =>
        sq_le_sq.mpr ((hH i j I).trans (le_abs_self _))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,Spatial,
    Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at h₁ h₂
  rw [divergence_identity hg s hF e,traceCost]
  linarith only [h₁,h₂, neg_le_of_abs_le (error_bound hg s F e)]

end Curvature.DivCurl.Recovery.Current
