import Curvature.Optical.Alignment.Transport.Cut
import Curvature.Optical.Bootstrap.Integrated
import Curvature.Optical.Bootstrap.Joint.Fixed.Rays
import Curvature.Optical.Bootstrap.Joint.Path

/-!
# Absorbing a matrix term on short times

For Lemma `st:a16-alignment:transport`. The equation is integrated from time zero. Both integrated
products estimate the primitives. The matrix term on the first `i+1` of `N` intervals only sees the
solution on these intervals. Its block norm in `L²_t` is split into the part on the first `i`
intervals and the part on the last one, which is absorbed because its length is at most `1/N`.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Optical.Alignment.PlanarTransport

open Bootstrap.Integrated (term derivativeCost coeffCost)
open Bootstrap.Joint (Estimate capPath cap_path fixed_rays output_path' bulk_of_times)
open Fourier.ProductL2 (slice)
open Heat.Parameter (Time)
open Hodge (WeakTime)
open Planar.Bands (realFourier fixedRealFourier realFourier_congr)
open Planar.Euclidean (Output mass_nonneg multiplierCost_pos)
open Sharp (Cutoff X slab time primitive majorant)
open Sharp.Euclidean (energy energy_finite_iff M M_eq SliceGradient)

variable {S : ℝ} (C : Cutoff) {E V W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-! ### Estimated sources -/

omit [FiniteDimensional ℝ E] in
theorem coeffCost_nonneg (B : V →L[ℝ] W →L[ℝ] E) : 0 ≤ coeffCost B :=
  mul_nonneg (mass_nonneg _ _ _) multiplierCost_pos.le

omit [FiniteDimensional ℝ E] in
theorem derivativeCost_nonneg (B : V →L[ℝ] W →L[ℝ] E) : 0 ≤ derivativeCost B :=
  mul_nonneg (mass_nonneg _ _ _) Sharp.IntegratedDerivative.cost_pos.le

variable {C}

/-- The first integrated product with a prescribed weak time derivative. -/
theorem derivative_estimate (B : V →L[ℝ] W →L[ℝ] E) (hS : 0 < S) {v : ℝ × X → V} {p g : ℝ × X → W}
    (hv : energy S v < ⊤) (hp : energy S p < ⊤) (hw : WeakTime S p g) :
    Estimate C S (term B v g)
      (ENNReal.ofReal (derivativeCost B) * energy S v * energy S p) := by
  letI := FiniteDimensional.complete ℝ W
  obtain ⟨d⟩ := (Massive.EnergySpace.components_iff hS).mp ((energy_finite_iff _).mp hv)
  obtain ⟨e⟩ := (Massive.EnergySpace.components_iff hS).mp ((energy_finite_iff _).mp hp)
  obtain ⟨_,ho,hb⟩ := Bootstrap.Integrated.derivative C B hS d e
  have he : e.derivative =ᵐ[slab S] g := by
    rw [Sharp.slab_open]
    exact Sobolev.HasWeakDeriv.unique e.weak hw
  exact Estimate.congr_ae ⟨ho,hb⟩ (he.mono fun z hz => congrArg (fun y => B (v z) y) hz)

/-- The second integrated product. -/
theorem coefficient_estimate (B : V →L[ℝ] W →L[ℝ] E) (hS : 0 < S) {v : ℝ × X → V} {w : ℝ × X → W}
    (hv : AEStronglyMeasurable v (slab S)) (hm : M S v < ⊤) (hw : MemLp w 2 (slab S))
    (hf : realFourier C 2 S w < ⊤) : Estimate C S (term B v w)
      (ENNReal.ofReal (coeffCost B) * M S v * realFourier C 2 S w) := by
  obtain ⟨_,ho,_,hb⟩ := Bootstrap.Integrated.coefficient C B hS hv hm hw
  rw [Massive.EnergyProduct.fourier_eq C hw] at hb
  exact ⟨ho,hb hf⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem primitive_zero [NormedSpace ℝ E] : primitive S (0 : ℝ × X → E) = 0 := by
  funext z
  unfold primitive
  split
  · exact integral_zero _ _
  · rfl

theorem estimate_zero : Estimate C S (0 : ℝ × X → E) 0 := by
  have hp : primitive S (0 : ℝ × X → E) = 0 := primitive_zero
  have hs (t : ℝ) : slice volume (0 : ℝ × X → E) t = 0 :=
    Fourier.ProductL2.slice_of_ae (Lp.coeFn_zero E 2 volume).symm
  refine ⟨⟨.of_forall fun _ => integrable_zero _ _ _,fun t _ => ?_,?_⟩,le_of_eq ?_⟩
  · rw [hp]
    exact MemLp.zero
  · rw [hp]
    exact continuousOn_const.congr fun t _ => hs t
  · rw [hp]
    refine ENNReal.tsum_eq_zero.mpr fun j => ?_
    simp only [hs,map_zero]
    exact eLpNorm_zero'

theorem estimate_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ × X → E} {B : ι → ℝ≥0∞}
    (h : ∀ i ∈ s, Estimate C S (f i) (B i)) :
    Estimate C S (∑ i ∈ s, f i) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact estimate_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-! ### The first times -/

variable (C)

theorem blocks_cap (u : ℝ × X → E) :
    realFourier C ⊤ S (capPath u) ≤ fixedRealFourier C (slice volume u 0) := by
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [eLpNorm_exponent_top]
  exact eLpNormEssSup_le_of_ae_enorm_bound (.of_forall fun _ => le_rfl)

set_option quotPrecheck false in
local notation "𝓧" => Icc (0:ℝ) S ×ˢ (univ : Set X)

variable {C} {u f : ℝ × X → E} {v : ℝ × X → W} {δ : W →L[ℝ] E →L[ℝ] E} {B : ℝ≥0∞}

/-- On the times up to `r` the matrix term only involves the solution at these times. -/
theorem step_blocks (hS : 0 < S) (hu : ContDiffOn ℝ ∞ u 𝓧) (hw : WeakTime S u (f + term δ v u))
    (hf : Estimate C S f B) (hv : AEStronglyMeasurable v (slab S)) (hm : M S v < ⊤)
    (h₀ : MemLp (fun y => u (0,y)) 2 volume) (h₂ : MemLp u 2 (slab S))
    (hb : realFourier C ⊤ S u < ⊤) (r : ℝ) :
    realFourier C ⊤ S (cut (Icc 0 r) u) ≤ fixedRealFourier C (slice volume u 0) + B +
      ENNReal.ofReal (coeffCost δ) * M S v * realFourier C 2 S (cut (Icc 0 r) u) := by
  have hq : Sharp.Q S v < ⊤ := by
    by_cases hh : ∃ g, SliceGradient S v g
    · obtain ⟨g,hg⟩ := hh
      letI := FiniteDimensional.complete ℝ W
      rw [M_eq hg] at hm
      exact le_add_self.trans_lt hm
    · rw [Sharp.Euclidean.M_outside hh] at hm
      exact absurd hm (lt_irrefl _)
  have hc : MemLp (cut (Icc 0 r) u) 2 (slab S) := cut_memLp measurableSet_Icc h₂
  have hl : realFourier C 2 S (cut (Icc 0 r) u) < ⊤ :=
    (blocks_cut_two C measurableSet_Icc).trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) measure_Icc_lt_top.ne)
      ((blocks_cut_le C).trans_lt hb))
  have he := coefficient_estimate δ hS hv hm hc hl
  have ho : Output S (term δ v u) := (Bootstrap.Integrated.absolute δ hv h₂ hq).1
  have ha : cut (Icc 0 r) u =ᵐ[slab S]
      cut (Icc 0 r) (capPath u + primitive S f + primitive S (term δ v (cut (Icc 0 r) u))) := by
    apply bulk_of_times
    filter_upwards [fixed_rays hS hu hw hf.output ho,ho.rays,he.output.rays] with x hx h₁ h₃ t
    by_cases ht : (t:ℝ) ∈ Icc 0 r
    · rw [cut_mem ht,cut_mem ht,hx t]
      refine congrArg₂ (· + ·) rfl ?_
      rw [Sharp.primitive_eq_volume t.property (hasFiniteIntegral_iff_enorm.mp h₁.2),
        Sharp.primitive_eq_volume t.property (hasFiniteIntegral_iff_enorm.mp h₃.2)]
      refine setIntegral_congr_fun measurableSet_Icc fun a ha => ?_
      have hz : ((a,x) : ℝ × X).1 ∈ Icc 0 r := ⟨ha.1,ha.2.trans ht.2⟩
      exact congrArg (δ (v (a,x))) (cut_mem hz).symm
    · rw [cut_notMem ht,cut_notMem ht]
  rw [realFourier_congr C ⊤ ha]
  refine (blocks_cut_le C).trans ?_
  have p₀ : Bootstrap.Joint.Path S (capPath u) := cap_path S h₀
  refine ((p₀.add hf.path).besov_add C he.path).trans (add_le_add ?_ he.bound)
  exact (p₀.besov_add C hf.path).trans (add_le_add (blocks_cap C u) hf.bound)

/-! ### Iteration over the pieces -/

/-- The constant after `i` pieces for a matrix coefficient of size `l`. -/
def pieceCost (l : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => 2 * (1 + l * pieceCost l i)

theorem pieceCost_nonneg {l : ℝ} (hl : 0 ≤ l) (i : ℕ) : 0 ≤ pieceCost l i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    unfold pieceCost
    positivity

theorem pieceCost_succ {l : ℝ} (hl : 0 ≤ l) (i : ℕ) : ENNReal.ofReal (pieceCost l (i+1)) =
    2 * (1 + ENNReal.ofReal l * ENNReal.ofReal (pieceCost l i)) := by
  change ENNReal.ofReal (2 * (1 + l * pieceCost l i)) = _
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_add zero_le_one
    (mul_nonneg hl (pieceCost_nonneg hl i)),ENNReal.ofReal_mul hl,ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat]

/-- The number of pieces. -/
def pieces (l : ℝ) : ℕ := ⌈4*l^2⌉₊ + 1

theorem absorb_half {x a : ℝ≥0∞} (hx : x < ⊤) (h : x ≤ a + 1/2 * x) : x ≤ 2 * a := by
  have hh : (1/2:ℝ≥0∞) * x ≠ ⊤ := ENNReal.mul_ne_top (by simp) hx.ne
  have he : (1/2:ℝ≥0∞) * x + 1/2 * x = x := by
    rw [← add_mul,ENNReal.add_halves,one_mul]
  have hy : (1/2:ℝ≥0∞) * x ≤ a := by
    refine ENNReal.le_of_add_le_add_right hh ?_
    rwa [he]
  calc x = 1/2 * x + 1/2 * x := he.symm
    _ ≤ a + a := add_le_add hy hy
    _ = 2 * a := (two_mul a).symm

theorem piece_small {l : ℝ} (hl : 0 ≤ l) :
    ENNReal.ofReal l * ENNReal.ofReal (1/(pieces l:ℝ)) ^ (1/2:ℝ) ≤ 1/2 := by
  have hN : (0:ℝ) < pieces l := by unfold pieces; positivity
  have hc : 4*l^2 ≤ (pieces l:ℝ) := by
    unfold pieces
    push_cast
    exact (Nat.le_ceil _).trans (by linarith)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),← ENNReal.ofReal_mul hl,
    show (1/2:ℝ≥0∞) = ENNReal.ofReal (1/2) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.sqrt_eq_rpow]
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_one_div,div_le_iff₀ hN]
  linarith

/-- The block bound for the equation with an estimated source and a matrix term. -/
theorem absorb_matrix (hS : S ∈ Ioc 0 1) (hu : ContDiffOn ℝ ∞ u 𝓧)
    (hw : WeakTime S u (f + term δ v u)) (hf : Estimate C S f B)
    (hv : AEStronglyMeasurable v (slab S)) {k : ℝ} (hk : 0 ≤ k) (hm : M S v ≤ ENNReal.ofReal k)
    (h₀ : MemLp (fun y => u (0,y)) 2 volume) (h₂ : MemLp u 2 (slab S))
    (hb : realFourier C ⊤ S u < ⊤) : realFourier C ⊤ S u ≤
      ENNReal.ofReal (pieceCost (coeffCost δ*k) (pieces (coeffCost δ*k))) *
        (fixedRealFourier C (slice volume u 0) + B) := by
  set l := coeffCost δ*k with hl
  have hl₀ : 0 ≤ l := mul_nonneg (coeffCost_nonneg δ) hk
  set N := pieces l with hN
  have hN₀ : (0:ℝ) < N := by rw [hN]; unfold pieces; positivity
  set A := fixedRealFourier C (slice volume u 0) + B
  let r : ℕ → ℝ := fun i => i*S/N
  let b : ℕ → ℝ≥0∞ := fun i => realFourier C ⊤ S (cut (Icc 0 (r i)) u)
  have hr₀ (i : ℕ) : 0 ≤ r i := div_nonneg (mul_nonneg (Nat.cast_nonneg i) hS.1.le) hN₀.le
  have hrs (i : ℕ) : r (i+1) = r i + S/N := by
    simp only [r]
    push_cast
    ring
  have hr {i : ℕ} (hi : i ≤ N) : r i ≤ S := by
    simp only [r]
    rw [div_le_iff₀ hN₀,mul_comm S]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hS.1.le
  have hfin (i : ℕ) : b i < ⊤ := (blocks_cut_le C).trans_lt hb
  have hmain (i : ℕ) (hi : i ≤ N) : b i ≤ ENNReal.ofReal (pieceCost l i) * A := by
    induction i with
    | zero =>
      have h0 : r 0 = 0 := by simp [r]
      have hz : b 0 = 0 := by
        simp only [b,h0]
        exact blocks_cut_null C measurableSet_Icc (by simp)
      rw [hz]
      exact zero_le
    | succ i ih =>
      have hi' : i ≤ N := (Nat.le_succ i).trans hi
      have hsub : Icc 0 (r i) ⊆ Icc 0 (r (i+1)) := by
        refine Icc_subset_Icc le_rfl ?_
        rw [hrs]
        exact le_add_of_nonneg_right (div_nonneg hS.1.le hN₀.le)
      have hvol : volume (Icc 0 (r (i+1)) \ Icc 0 (r i)) ≤ ENNReal.ofReal (1/(N:ℝ)) := by
        have hs : Icc 0 (r (i+1)) \ Icc 0 (r i) ⊆ Ioc (r i) (r (i+1)) := fun t ht =>
          ⟨not_le.mp fun h => ht.2 ⟨ht.1.1,h⟩,ht.1.2⟩
        refine (measure_mono hs).trans ?_
        rw [Real.volume_Ioc,hrs,add_sub_cancel_left]
        exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hS.2 hN₀.le)
      have h₁ : realFourier C 2 S (cut (Icc 0 (r i)) u) ≤ b i := by
        refine (blocks_cut_two C measurableSet_Icc).trans (mul_le_of_le_one_left' ?_)
        refine ENNReal.rpow_le_one ?_ (by norm_num)
        rw [Real.volume_Icc,sub_zero]
        exact ENNReal.ofReal_le_one.mpr ((hr hi').trans hS.2)
      have h₃ : realFourier C 2 S (cut (Icc 0 (r (i+1)) \ Icc 0 (r i)) u) ≤
          ENNReal.ofReal (1/(N:ℝ)) ^ (1/2:ℝ) * b (i+1) :=
        (blocks_cut_two C (measurableSet_Icc.diff measurableSet_Icc)).trans
          (mul_le_mul' (ENNReal.rpow_le_rpow hvol (by norm_num))
            (blocks_cut_mono C sdiff_subset))
      have h₄ := (blocks_cut_split C h₂.1 measurableSet_Icc measurableSet_Icc hsub).trans
        (add_le_add h₁ h₃)
      have h₅ : ENNReal.ofReal (coeffCost δ) * M S v ≤ ENNReal.ofReal l := by
        rw [hl,ENNReal.ofReal_mul (coeffCost_nonneg δ)]
        exact mul_le_mul_right hm _
      have h₆ : b (i+1) ≤ A + ENNReal.ofReal l * b i + 1/2 * b (i+1) := by
        refine (step_blocks hS.1 hu hw hf hv (hm.trans_lt ENNReal.ofReal_lt_top) h₀ h₂ hb
          _).trans ?_
        rw [add_assoc A]
        refine add_le_add le_rfl ((mul_le_mul' h₅ h₄).trans ?_)
        rw [mul_add,← mul_assoc]
        exact add_le_add le_rfl (mul_le_mul' (piece_small hl₀) le_rfl)
      refine (absorb_half (hfin _) h₆).trans ?_
      rw [pieceCost_succ hl₀,mul_assoc,add_mul,one_mul,mul_assoc]
      exact mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right (ih hi') _)) _
  have hlast := hmain N le_rfl
  have hrN : r N = S := by
    simp only [r]
    rw [mul_div_assoc,mul_div_cancel₀ S hN₀.ne']
  simp only [b,hrN] at hlast
  rwa [blocks_cut_full] at hlast

end Curvature.Optical.Alignment.PlanarTransport
