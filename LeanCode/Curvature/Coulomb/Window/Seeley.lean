import Curvature.Extension.Ball.Moments
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Extension of a smooth function across a time face

The analytic part of `st:fb042-1:smooth-cap`. A smooth function on `[0,∞) × B` with bounded
derivatives is extended by the series `∑ aₖ H(-2ᵏt,x)` with absolute moments `∑ aₖ (-2ᵏ)ᵐ = 1`.
All derivatives converge uniformly for `t ≤ 0`. By the moments their values at `t = 0` are those
of `H`, and continuity across the hyperplane `t = 0` gives the derivatives there.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Coulomb.Window.Cap

open Extension.Ball (a b b_eq summable_abs moment)

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Multiplication of the time variable by `r`. -/
def scale (r : ℝ) : (ℝ × E) →L[ℝ] (ℝ × E) :=
  (r • ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E)

theorem scale_apply (r : ℝ) (p : ℝ × E) : scale r p = (r * p.1,p.2) := rfl

theorem norm_scale (k : ℕ) : ‖scale (E := E) (b k)‖ ≤ 2 ^ k := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  have hb : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  rw [scale_apply,Prod.norm_def,Prod.norm_def,b_eq]
  simp only [norm_mul,norm_neg,Real.norm_of_nonneg (by positivity : 0 ≤ (2:ℝ)^k)]
  exact max_le (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
    ((le_max_right _ _).trans (le_mul_of_one_le_left (by positivity) hb))

private def component (p : ℝ × E) (s : Bool) : ℝ × E := if s then (p.1,0) else (0,p.2)

private theorem expand_scale {m : ℕ} (M : (ℝ × E) [×m]→L[ℝ] F) (v : Fin m → ℝ × E) (r : ℝ) :
    M (fun i => scale r (v i)) = ∑ σ : Fin m → Bool,
      r ^ (Finset.univ.filter fun i => σ i = true).card • M (fun i => component (v i) (σ i)) := by
  have h (i : Fin m) : scale r (v i) =
      ∑ s : Bool, (if s then r else 1) • component (v i) s := by
    simp [scale_apply,component,Prod.smul_mk,Prod.mk_add_mk]
  simp only [h]
  rw [M.map_sum (α := fun _ => Bool)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [M.map_smul_univ,← Finset.prod_filter,Finset.prod_const]

private theorem scale_moment {m : ℕ} (M : (ℝ × E) [×m]→L[ℝ] F) (v : Fin m → ℝ × E) :
    HasSum (fun k => a k • M (fun i => scale (b k) (v i))) (M v) := by
  let w (σ : Fin m → Bool) := M (fun i => component (v i) (σ i))
  let p (σ : Fin m → Bool) := (Finset.univ.filter fun i => σ i = true).card
  have he : M v = ∑ σ, w σ := by simpa [scale_apply,w] using expand_scale M v 1
  have hs (σ : Fin m → Bool) : HasSum (fun k => (a k * b k ^ p σ) • w σ) (w σ) := by
    simpa using (moment (p σ)).smul_const (w σ)
  rw [he]
  simp only [expand_scale,Finset.smul_sum,smul_smul]
  exact hasSum_sum (f := fun σ k => (a k * b k ^ p σ) • w σ) fun σ _ => hs σ

/-- The terms of the differentiated series. -/
def term (P : ℝ × E → FormalMultilinearSeries ℝ (ℝ × E) F) (k : ℕ) (q : ℝ × E) (m : ℕ) :
    (ℝ × E) [×m]→L[ℝ] F :=
  a k • (P (scale (b k) q) m).compContinuousLinearMap fun _ => scale (b k)

theorem norm_term (P : ℝ × E → FormalMultilinearSeries ℝ (ℝ × E) F) (k m : ℕ) (q : ℝ × E)
    {C : ℝ} (h : ‖P (scale (b k) q) m‖ ≤ C) :
    ‖term P k q m‖ ≤ |a k| * ((2:ℝ)^k)^m * C := by
  rw [term,norm_smul,Real.norm_eq_abs,mul_assoc,mul_comm _ C]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul h (pow_le_pow_left₀ (norm_nonneg _) (norm_scale k) m) (by positivity)
    ((norm_nonneg _).trans h)

/-- On the hyperplane `t = 0` the series has the original derivatives. -/
theorem term_sum [CompleteSpace F] (P : ℝ × E → FormalMultilinearSeries ℝ (ℝ × E) F) (m : ℕ)
    {q : ℝ × E} (hq : q.1 = 0) : ∑' k, term P k q m = P q m := by
  have h (k : ℕ) : scale (b k) q = q := by
    rw [scale_apply,hq,mul_zero,← hq]
  have hs : Summable fun k => term P k q m :=
    Summable.of_norm_bounded ((summable_abs m).mul_right ‖P q m‖) fun k =>
      norm_term P k m q (by rw [h])
  ext v
  rw [← ContinuousMultilinearMap.apply_apply,ContinuousLinearMap.map_tsum _ hs]
  simp only [ContinuousMultilinearMap.apply_apply,term,h,smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  exact (scale_moment _ v).tsum_eq

/-- A derivative off the hyperplane `t = 0` which is continuous across it is the derivative. -/
theorem seam_derivative {B : Set E} (hB : IsOpen B) {f : ℝ × E → G} {g : ℝ × E → (ℝ × E) →L[ℝ] G}
    (hf : ContinuousOn f (univ ×ˢ B)) (hg : ContinuousOn g (univ ×ˢ B))
    (hd : ∀ q ∈ univ ×ˢ B, q.1 ≠ 0 → HasFDerivAt f (g q) q) {q : ℝ × E}
    (hq : q ∈ univ ×ˢ B) : HasFDerivAt f (g q) q := by
  obtain ⟨r,hr,hBr⟩ := nhds_basis_closedBall.mem_iff.mp (hB.mem_nhds hq.2)
  by_cases h₀ : q.1 = 0
  · have key (S : Set ℝ) (ho : IsOpen S) (hc : Convex ℝ S) (hn : ∀ t ∈ S, t ≠ 0) :
        HasFDerivWithinAt f (g q) (closure S ×ˢ closedBall q.2 r) q := by
      let A := S ×ˢ ball q.2 r
      have he : closure A = closure S ×ˢ closedBall q.2 r := by
        rw [closure_prod_eq,closure_ball q.2 hr.ne']
      have hs : closure A ⊆ univ ×ˢ B := he.symm ▸ prod_mono (subset_univ _) hBr
      have hi : A ⊆ univ ×ˢ B := subset_closure.trans hs
      have hd' (y) (hy : y ∈ A) := hd y (hi hy) (hn _ hy.1)
      rw [← he]
      refine hasFDerivWithinAt_closure_of_tendsto_fderiv
        (fun y hy => (hd' y hy).differentiableAt.differentiableWithinAt)
        (hc.prod (convex_ball _ _)) (ho.prod isOpen_ball)
        (fun y hy => (hf y (hs hy)).mono hi) ?_
      exact (show Tendsto g (𝓝[A] q) (𝓝 (g q)) from (hg q hq).mono hi).congr' (by
        filter_upwards [self_mem_nhdsWithin] with y hy using (hd' y hy).fderiv.symm)
    have h₁ := key (Ioi 0) isOpen_Ioi (convex_Ioi 0) fun _ ht => ne_of_gt ht
    have h₂ := key (Iio 0) isOpen_Iio (convex_Iio 0) fun _ ht => ne_of_lt ht
    rw [closure_Ioi] at h₁
    rw [closure_Iio] at h₂
    refine (h₁.union h₂).hasFDerivAt ?_
    rw [← union_prod,Ici_union_Iic]
    exact prod_mem_nhds univ_mem (closedBall_mem_nhds _ hr)
  · exact hd q hq h₀

variable [CompleteSpace F]

theorem exists_extension {B : Set E} (hB : IsOpen B) {H : ℝ × E → F}
    {P : ℝ × E → FormalMultilinearSeries ℝ (ℝ × E) F}
    (hP : HasFTaylorSeriesUpToOn ∞ H P (Ici 0 ×ˢ B))
    (hb : ∀ m : ℕ, ∃ C, ∀ q ∈ Ici (0:ℝ) ×ˢ B, ‖P q m‖ ≤ C) :
    ∃ G : ℝ × E → F, ContDiffOn ℝ ∞ G (univ ×ˢ B) ∧ EqOn G H (Ici 0 ×ˢ B) := by
  choose C hC using hb
  have hm (k : ℕ) {q : ℝ × E} (hq : q ∈ Iic (0:ℝ) ×ˢ B) :
      scale (b k) q ∈ Ici (0:ℝ) ×ˢ B := by
    refine ⟨?_,hq.2⟩
    change 0 ≤ b k * q.1
    rw [b_eq,neg_mul]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hq.1)
  have hT (k m : ℕ) (q) (hq : q ∈ Iic (0:ℝ) ×ˢ B) :
      ‖term P k q m‖ ≤ |a k| * ((2:ℝ)^k)^m * C m := norm_term P k m q (hC m _ (hm k hq))
  have hS (m : ℕ) : Summable fun k => |a k| * ((2:ℝ)^k)^m * C m := (summable_abs m).mul_right _
  have hs (m : ℕ) (q) (hq : q ∈ Iic (0:ℝ) ×ˢ B) : Summable fun k => term P k q m :=
    Summable.of_norm_bounded (hS m) fun k => hT k m q hq
  have hK (k : ℕ) := (hP.compContinuousLinearMap (scale (b k))).mono fun q hq => hm k hq
  classical
  let p : ℝ × E → FormalMultilinearSeries ℝ (ℝ × E) F := fun q m =>
    if 0 ≤ q.1 then P q m else ∑' k, term P k q m
  have hc (m : ℕ) : ContinuousOn (fun q => p q m) (univ ×ˢ B) := by
    refine ContinuousOn.if (fun q hq => ?_) ?_ ?_
    · exact (term_sum P m (frontier_le_subset_eq continuous_const continuous_fst hq.2).symm).symm
    · refine (hP.cont m (mod_cast le_top)).mono fun q hq => ⟨?_,hq.1.2⟩
      exact (isClosed_le continuous_const continuous_fst).closure_subset hq.2
    · refine (continuousOn_tsum (fun k => ?_) (hS m) fun k q hq => hT k m q hq).mono
        fun q hq => ⟨?_,hq.1.2⟩
      · exact ((hK k).cont m (mod_cast le_top)).const_smul (a k)
      · have h : {q : ℝ × E | ¬ (0:ℝ) ≤ q.1} ⊆ {q | q.1 ≤ 0} := fun q h => (not_le.mp h).le
        exact (isClosed_le continuous_fst continuous_const).closure_subset (closure_mono h hq.2)
  let L (m : ℕ) : ((ℝ × E) [×(m+1)]→L[ℝ] F) →L[ℝ] ((ℝ × E) →L[ℝ] (ℝ × E) [×m]→L[ℝ] F) :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => ℝ × E)
      F).toContinuousLinearEquiv.toContinuousLinearMap
  have hd (m : ℕ) (q) (hq : q ∈ univ ×ˢ B) (h₀ : q.1 ≠ 0) :
      HasFDerivAt (fun q => p q m) (L m (p q (m+1))) q := by
    rcases h₀.lt_or_gt with h | h
    · obtain ⟨r,hr,hBr⟩ := nhds_basis_ball.mem_iff.mp (hB.mem_nhds hq.2)
      let A := Iio (0:ℝ) ×ˢ ball q.2 r
      have hA : A ⊆ Iic (0:ℝ) ×ˢ B := prod_mono Iio_subset_Iic_self hBr
      have hqA : q ∈ A := ⟨h,mem_ball_self hr⟩
      have ho : IsOpen A := isOpen_Iio.prod isOpen_ball
      have hh := hasFDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (f := fun k q => term P k q m)
        (f' := fun k q => L m (term P k q (m+1))) (hS (m+1)) ho
        ((convex_Iio (0:ℝ)).prod (convex_ball q.2 r)).isPreconnected (fun k y hy => ?_)
        (fun k y hy => ?_) hqA (hs m q (hA hqA)) hqA
      · rw [show p q (m+1) = ∑' k, term P k q (m+1) from if_neg h.not_ge,
          (L m).map_tsum (hs (m+1) q (hA hqA))]
        refine hh.congr_of_eventuallyEq ?_
        filter_upwards [ho.mem_nhds hqA] with y hy
        exact if_neg (show y.1 < 0 from hy.1).not_ge
      · have hh := ((hK k).fderivWithin m (mod_cast ENat.coe_lt_top m) y (hA hy)).const_smul (a k)
        exact hh.hasFDerivAt (mem_of_superset (ho.mem_nhds hy) hA)
      · exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => ℝ × E) F).norm_map
          _).le.trans (hT k (m+1) y (hA hy))
    · have hh := (hP.fderivWithin m (mod_cast ENat.coe_lt_top m) q ⟨h.le,hq.2⟩).hasFDerivAt
        (prod_mem_nhds (Ici_mem_nhds h) (hB.mem_nhds hq.2))
      rw [show p q (m+1) = P q (m+1) from if_pos h.le]
      refine hh.congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds h)] with y hy
      exact if_pos (show 0 < y.1 from hy).le
  have hT : HasFTaylorSeriesUpToOn ∞ (fun q => (p q 0).curry0) p (univ ×ˢ B) :=
    ⟨fun _ _ => rfl,fun m _ q hq => (seam_derivative hB (hc m)
      ((L m).continuous.comp_continuousOn (hc (m+1))) (hd m) hq).hasFDerivWithinAt,fun m _ => hc m⟩
  refine ⟨_,hT.contDiffOn,fun q hq => ?_⟩
  rw [show p q 0 = P q 0 from if_pos hq.1]
  exact hP.zero_eq q hq

end Curvature.Coulomb.Window.Cap
