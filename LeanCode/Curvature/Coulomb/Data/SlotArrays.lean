import Curvature.Coulomb.Data.TimeFields
import Curvature.Coulomb.Window.PathProducts

/-!
# Coordinate arrays of tensor fields

For `st:fd042-1:connection-bounds`, `st:fd042-1:fixed-energy` and `st:fd043-1:window-spaces`. The
array of a tensor of rank i has one entry for every i-tuple of axes and the square-sum norm. For a
metric between `Q⁻¹` and `Q` times the Euclidean one, each slot costs the factor `√Q` in the
length, and the density of the volume is between `Q^{-3/2}` and `Q^{3/2}`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold Function
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Observer (OrthoFrame)
open Sobolev (axis)
open MetricWeights (Comparable)

local notation "I" => 𝓘(ℝ, X)

/-- The arrays with i indices and values in V, with the square-sum norm. -/
abbrev Slots (i : ℕ) (V : Type*) := PiLp 2 fun _ : Fin i → Fin 3 => V

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {i : ℕ}

/-- The coordinate array of a field. -/
def slotArray (U : Field X V i) (x : X) : Slots i V := WithLp.toLp 2 fun K => U x (tupleAxis K)

@[simp] theorem slotArray_apply (U : Field X V i) (x : X) (K : Fin i → Fin 3) :
    slotArray U x K = U x (tupleAxis K) := rfl

theorem norm_slotArray (U : Field X V i) (x : X) :
    ‖slotArray U x‖ = √(∑ K : Fin i → Fin 3, ‖U x (tupleAxis K)‖ ^ 2) := PiLp.norm_eq_of_L2 _

theorem Smooth.slotArray {U : Field X V i} (h : Smooth U) : ContDiff ℝ ∞ (slotArray U) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin i → Fin 3 => V).symm.contDiff.comp
    (contDiff_pi.mpr fun K => h.entry (tupleAxis K))

theorem slotArray_smooth {U : Field X V i} (h : ContDiff ℝ ∞ (slotArray U)) : Smooth U :=
  smooth_of_entries fun K =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin i → Fin 3 => V) K).contDiff.comp h

section Comparison

variable {T : Type*} [AddCommGroup T] [Module ℝ T] {Q : ℝ}

/-- A bound for functionals gives a bound for every tensor, with one factor for each slot. -/
theorem tuples_le [FiniteDimensional ℝ V] {a b : Fin 3 → T} (hQ : 0 ≤ Q)
    (h : ∀ f : T →ₗ[ℝ] ℝ, ∑ k, f (a k) ^ 2 ≤ Q * ∑ k, f (b k) ^ 2) :
    ∀ (i : ℕ) (U : MultilinearMap ℝ (fun _ : Fin i => T) V),
      ∑ K : Fin i → Fin 3, ‖U (a ∘ K)‖ ^ 2 ≤ Q ^ i * ∑ K : Fin i → Fin 3, ‖U (b ∘ K)‖ ^ 2
  | 0, U => by
    rw [pow_zero,one_mul]
    exact Finset.sum_le_sum fun K _ => le_of_eq (congrArg (fun w => ‖U w‖ ^ 2)
      (funext fun j => j.elim0))
  | i+1, U => by
    have hv (L : T →ₗ[ℝ] V) : ∑ k, ‖L (a k)‖ ^ 2 ≤ Q * ∑ k, ‖L (b k)‖ ^ 2 := by
      let e := stdOrthonormalBasis ℝ V
      have he (v : V) : ‖v‖ ^ 2 = ∑ c, ⟪e c,v⟫ ^ 2 := by
        rw [← e.sum_sq_norm_inner_right v]
        exact Finset.sum_congr rfl fun c _ => by rw [Real.norm_eq_abs,sq_abs]
      simp only [he]
      rw [Finset.sum_comm,Finset.sum_comm (γ := Fin 3),Finset.mul_sum]
      exact Finset.sum_le_sum fun c _ => h ((innerSL ℝ (e c)).toLinearMap.comp L)
    have hc (c d : Fin 3 → T) (k : Fin 3) (K : Fin i → Fin 3) :
        U (Fin.cons (c k) (d ∘ K)) = U.curryLeft (c k) (d ∘ K) := rfl
    have hr (K : Fin i → Fin 3) : ∑ k, ‖U (Fin.cons (a k) (b ∘ K))‖ ^ 2 ≤
        Q * ∑ k, ‖U (Fin.cons (b k) (b ∘ K))‖ ^ 2 :=
      hv { toFun := fun v => U (Fin.cons v (b ∘ K))
           map_add' := fun v w => U.cons_add _ v w
           map_smul' := fun c v => U.cons_smul _ c v }
    calc ∑ K : Fin (i+1) → Fin 3, ‖U (a ∘ K)‖ ^ 2
        = ∑ k, ∑ K : Fin i → Fin 3, ‖U.curryLeft (a k) (a ∘ K)‖ ^ 2 := by
          rw [DivCurl.sum_tuples_succ]
          simp only [← hc,Fin.comp_cons]
      _ ≤ ∑ k, Q ^ i * ∑ K : Fin i → Fin 3, ‖U.curryLeft (a k) (b ∘ K)‖ ^ 2 :=
          Finset.sum_le_sum fun k _ => tuples_le hQ h i (U.curryLeft (a k))
      _ = Q ^ i * ∑ K : Fin i → Fin 3, ∑ k, ‖U (Fin.cons (a k) (b ∘ K))‖ ^ 2 := by
          rw [← Finset.mul_sum,Finset.sum_comm]
          simp only [hc]
      _ ≤ Q ^ i * ∑ K : Fin i → Fin 3, Q * ∑ k, ‖U (Fin.cons (b k) (b ∘ K))‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun K _ => hr K) (pow_nonneg hQ i)
      _ = Q ^ (i+1) * ∑ K : Fin (i+1) → Fin 3, ‖U (b ∘ K)‖ ^ 2 := by
          rw [DivCurl.sum_tuples_succ,← Finset.mul_sum,Finset.sum_comm (γ := Fin 3),pow_succ,
            mul_assoc]
          simp only [Fin.comp_cons]

variable {g : BilinearField I X}

/-- The two square sums of a functional in an orthonormal basis and on the axes. -/
theorem functional_comparison (hQ : 1 ≤ Q) (h : Comparable g Q) {x : X}
    {b : Basis (Fin 3) ℝ (TangentSpace I x)} (hb : OrthoFrame (g x).toBilinForm b)
    (f : X →ₗ[ℝ] ℝ) :
    ∑ k, f (b k) ^ 2 ≤ Q * ∑ k, f (axis k) ^ 2 ∧ ∑ k, f (axis k) ^ 2 ≤ Q * ∑ k, f (b k) ^ 2 := by
  have hp := zero_lt_one.trans_le hQ
  have hs (v : X) : g x v v = ∑ k, g x v (b k) ^ 2 := square_frame hb v
  have hn (v : X) : ‖v‖ ^ 2 = ∑ k, v k ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  set A := ∑ k, f (b k) ^ 2 with hA
  set D := ∑ k, f (axis k) ^ 2 with hD
  have hA₀ : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD₀ : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have key {S R : ℝ} (hS : 0 ≤ S) (hR : 0 ≤ R) (h : S ^ 2 ≤ Q * R * S) : S ≤ Q * R := by
    rcases hS.eq_or_lt with he | he
    · rw [← he]
      positivity
    · exact le_of_mul_le_mul_right (by rwa [← sq]) he
  constructor
  · refine key hA₀ hD₀ ?_
    let w : X := ∑ k, f (b k) • (b k : X)
    have hw : f w = A := (map_sum f _ _).trans (Finset.sum_congr rfl fun k _ =>
      (map_smul f (f (b k)) (b k : X)).trans (sq (f (b k))).symm)
    have hg : g x w w = A := by
      rw [hs]
      refine Finset.sum_congr rfl fun k _ => congrArg (· ^ 2) ?_
      have hh : g x w (b k) = ∑ l, f (b l) * g x (b l) (b k) := by
        change g x (∑ l, f (b l) • (b l : X)) (b k) = _
        rw [map_sum,_root_.sum_apply]
        exact Finset.sum_congr rfl fun l _ => by
          rw [map_smul]
          rfl
      rw [hh,Finset.sum_eq_single k]
      · have h₁ : g x (b k) (b k) = 1 := (hb k k).trans (if_pos rfl)
        rw [h₁,mul_one]
      · intro l _ hl
        have h₁ : g x (b l) (b k) = 0 := (hb l k).trans (if_neg hl)
        rw [h₁,mul_zero]
      · exact fun hk => absurd (Finset.mem_univ k) hk
    have he : f w = ∑ k, w k * f (axis k) := by
      conv_lhs => rw [← sum_axis w,map_sum]
      exact Finset.sum_congr rfl fun k _ => map_smul f _ _
    have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => w k) fun k => f (axis k)
    rw [← he,hw,← hn] at hc
    refine hc.trans ?_
    have hq : ‖w‖ ^ 2 ≤ Q * A := by
      have := (h x w).1
      rw [hg,inv_mul_le_iff₀ hp] at this
      exact this
    calc ‖w‖ ^ 2 * D ≤ Q * A * D := mul_le_mul_of_nonneg_right hq hD₀
      _ = Q * D * A := by ring
  · refine key hD₀ hA₀ ?_
    let v : X := ∑ k, f (axis k) • (axis k : X)
    have hv (k : Fin 3) : v k = f (axis k) := by
      change (EuclideanSpace.proj k : X →L[ℝ] ℝ) (∑ l, f (axis l) • (axis l : X)) = _
      rw [map_sum]
      simp [axis]
    have hf : f v = D := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul,smul_eq_mul,sq]
    have he : f v = ∑ k, g x v (b k) * f (b k) := by
      have hh : v = ∑ k, g x v (b k) • (b k : X) := by
        conv_lhs => rw [← b.sum_repr v]
        exact Finset.sum_congr rfl fun k _ => congrArg (· • (b k : X)) (hb.coord v k).symm
      exact (congrArg f hh).trans ((map_sum f _ _).trans
        (Finset.sum_congr rfl fun k _ => map_smul f _ _))
    have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => g x v (b k)) fun k => f (b k)
    rw [← he,hf,← hs] at hc
    refine hc.trans ?_
    have hq : g x v v ≤ Q * D := by
      refine ((h x v).2).trans_eq ?_
      rw [hn]
      simp only [hv,hD]
    calc g x v v * A ≤ Q * D * A := mul_le_mul_of_nonneg_right hq hA₀
      _ = Q * A * D := by ring

variable [FiniteDimensional ℝ V] (hg : IsRiemannian I g)

/-- The length of a field and the square sum of its coordinate array. -/
theorem length_comparison (hQ : 1 ≤ Q) (h : Comparable g Q) (U : Field X V i) (x : X) :
    length hg U x ≤ √Q ^ i * ‖slotArray U x‖ ∧ ‖slotArray U x‖ ≤ √Q ^ i * length hg U x := by
  have hp := zero_lt_one.trans_le hQ
  obtain ⟨b,hb⟩ : ∃ b : Basis (Fin 3) ℝ (TangentSpace I x), OrthoFrame (g x).toBilinForm b := by
    let e : Fin (finrank ℝ X) ≃ Fin 3 := finCongr (by simp)
    refine ⟨(Sequence.Bundle.frame hg x).reindex e,fun j k => ?_⟩
    rw [Basis.reindex_apply,Basis.reindex_apply,Sequence.Bundle.frame_ortho hg x]
    simp only [e.symm.injective.eq_iff]
  have hl := length_nonneg hg U x
  have hq : (√Q ^ i) ^ 2 = Q ^ i := by rw [pow_right_comm,Real.sq_sqrt hp.le]
  have hs := Sequence.Bundle.length_sq hg hb U
  have hr : ‖slotArray U x‖ ^ 2 = ∑ K : Fin i → Fin 3, ‖U x ((axis : Fin 3 → X) ∘ K)‖ ^ 2 := by
    rw [norm_slotArray,Real.sq_sqrt (by positivity)]
    rfl
  constructor
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,hq,hr]
    exact hs.trans_le (tuples_le hp.le (fun f => (functional_comparison hQ h hb f).1) i (U x))
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,hq,hr]
    refine (tuples_le hp.le (fun f => (functional_comparison hQ h hb f).2) i (U x)).trans_eq ?_
    exact congrArg (Q ^ i * ·) hs.symm

/-- The two measures of a metric between `Q⁻¹` and `Q` times the Euclidean metric. -/
theorem volume_comparison (hQ : 1 ≤ Q) (h : Comparable g Q) :
    volumeMeasure hg ≤ ENNReal.ofReal (Q ^ (3/2:ℝ)) • volume ∧
      volume ≤ ENNReal.ofReal (Q ^ (3/2:ℝ)) • volumeMeasure hg := by
  have hp := zero_lt_one.trans_le hQ
  obtain ⟨-,-,-,-,hv,hd⟩ := ComparableCoordinates.metric_comparison.{0} hg hQ h
  have hv' : volumeMeasure hg = volume.withDensity fun x =>
      ENNReal.ofReal √(MetricWeights.matrix g x).det := hv
  constructor
  · rw [hv',← withDensity_const]
    exact withDensity_mono (.of_forall fun x => ENNReal.ofReal_le_ofReal (hd x).2)
  · have h₁ : ENNReal.ofReal (Q ^ (-(3:ℝ)/2)) • (volume : Measure X) ≤ volumeMeasure hg := by
      rw [hv',← withDensity_const]
      exact withDensity_mono (.of_forall fun x => ENNReal.ofReal_le_ofReal (hd x).1)
    have h₂ : ENNReal.ofReal (Q ^ (3/2:ℝ)) * ENNReal.ofReal (Q ^ (-(3:ℝ)/2)) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity),← Real.rpow_add hp]
      norm_num
    calc (volume : Measure X)
        = ENNReal.ofReal (Q ^ (3/2:ℝ)) • ENNReal.ofReal (Q ^ (-(3:ℝ)/2)) • volume := by
          rw [smul_smul,h₂,one_smul]
      _ ≤ _ := by gcongr

/-- The norms of a field in `Lᵖ` and of its coordinate array, with one constant for all p. -/
theorem norm_comparison (hQ : 1 ≤ Q) (h : Comparable g Q) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (U : Field X V i) :
    eLpNorm (length hg U) p (volumeMeasure hg) ≤
        ENNReal.ofReal (√Q ^ i * Q ^ (3/2:ℝ)) * eLpNorm (slotArray U) p volume ∧
      eLpNorm (slotArray U) p volume ≤
        ENNReal.ofReal (√Q ^ i * Q ^ (3/2:ℝ)) * eLpNorm (length hg U) p (volumeMeasure hg) := by
  have hq := zero_lt_one.trans_le hQ
  have h₁ : (1:ℝ≥0∞) ≤ ENNReal.ofReal (Q ^ (3/2:ℝ)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow hQ (by norm_num))
  have hc : ENNReal.ofReal (Q ^ (3/2:ℝ)) ^ (1/p).toReal ≤ ENNReal.ofReal (Q ^ (3/2:ℝ)) := by
    refine (ENNReal.rpow_le_rpow_of_exponent_le h₁ (?_ : (1/p).toReal ≤ 1)).trans_eq
      (ENNReal.rpow_one _)
    rw [one_div]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by rw [ENNReal.ofReal_one]; exact ENNReal.inv_le_one.mpr hp)
  have hm := volume_comparison hg hQ h
  have hl := length_comparison hg hQ h U
  have hs : (0:ℝ) ≤ √Q ^ i := by positivity
  rw [ENNReal.ofReal_mul hs]
  constructor
  · calc eLpNorm (length hg U) p (volumeMeasure hg)
        ≤ ENNReal.ofReal (√Q ^ i) * eLpNorm (slotArray U) p (volumeMeasure hg) :=
          eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => by
            rw [Real.norm_of_nonneg (length_nonneg hg U x)]
            exact (hl x).1) p
      _ ≤ ENNReal.ofReal (√Q ^ i) * (ENNReal.ofReal (Q ^ (3/2:ℝ)) ^ (1/p).toReal •
            eLpNorm (slotArray U) p volume) := by
          gcongr
          exact eLpNorm_le_of_measure_le_smul hm.1
      _ ≤ _ := by
          rw [smul_eq_mul,mul_assoc]
          gcongr
  · calc eLpNorm (slotArray U) p volume
        ≤ ENNReal.ofReal (√Q ^ i) * eLpNorm (length hg U) p volume :=
          eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => by
            rw [Real.norm_of_nonneg (length_nonneg hg U x)]
            exact (hl x).2) p
      _ ≤ ENNReal.ofReal (√Q ^ i) * (ENNReal.ofReal (Q ^ (3/2:ℝ)) ^ (1/p).toReal •
            eLpNorm (length hg U) p (volumeMeasure hg)) := by
          gcongr
          exact eLpNorm_le_of_measure_le_smul hm.2
      _ ≤ _ := by
          rw [smul_eq_mul,mul_assoc]
          gcongr

/-- A smooth field is in `Lᵖ` if its coordinate array is in `Lᵖ(dx)`. -/
theorem Smooth.mem_of_array {U : Field X V i} (hU : Smooth U) (hQ : 1 ≤ Q) (h : Comparable g Q)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : eLpNorm (Coulomb.slotArray U) p volume < ⊤) : Mem hg p U where
  borel χ hχ J := (hU.entries hχ J).continuousOn.aestronglyMeasurable χ.open_target.measurableSet
  finite := (norm_comparison hg hQ h hp U).1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)

end Comparison

end Curvature.Coulomb

namespace Curvature.Coulomb.Window

open Connection
open Connection.Buffer (Cb H)
open Weighted (X)

variable {κ : Type*} [Fintype κ] {a b : ℝ} {k : ℕ∞} {r : ℕ}

/-- The array of finitely many paths. -/
theorem SobolevPath.pi {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {f : ℝ → X → κ → V} (h : ∀ j, SobolevPath a b k r fun t x => f t x j) :
    SobolevPath a b k r fun t x => (WithLp.toLp 2 (f t x) : PiLp 2 fun _ : κ => V) := by
  classical
  let T (j : κ) : V →L[ℝ] PiLp 2 fun _ : κ => V :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : κ => V).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.single ℝ (fun _ : κ => V) j)
  have hh := SobolevPath.sum Finset.univ fun j _ => (h j).linear (T j)
  refine hh.congr fun t _ => funext fun x => PiLp.ext fun j => ?_
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  refine ((Finset.sum_eq_single j (fun i _ hi => ?_) fun h => absurd (Finset.mem_univ j) h).trans
    ?_).symm
  · exact Pi.single_eq_of_ne (M := fun _ : κ => V) hi.symm _
  · exact Pi.single_eq_same (M := fun _ : κ => V) j _

/-- The entries of a path of arrays. -/
theorem SobolevPath.entry {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {f : ℝ → X → PiLp 2 fun _ : κ => V} (h : SobolevPath a b k r f)
    (j : κ) : SobolevPath a b k r fun t x => f t x j :=
  h.linear (PiLp.proj 2 (fun _ : κ => V) j)

end Curvature.Coulomb.Window
