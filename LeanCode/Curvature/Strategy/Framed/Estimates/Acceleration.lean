import Curvature.Strategy.Framed.Estimates.Calculus

/-!
# Acceleration bounds from the lapse derivatives

Lemma `st:fd154-3:acceleration`. With `a = d log n` one has `∇a = n⁻¹∇²n - a ⊗ a`, and the
commutator of the lapse gives `T(a_i) = n⁻¹ e_i(Tn) + ∑ (k_ij + (A₀)_ji) a_j`. Hölder's inequality
bounds both arrays in `L²` and `L³` on every leaf.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_add arrayNorm_product)
open Green.LogLapse (K P)
open Harmonic (X volumeMeasure)

namespace Framed

variable {s : ℝ} (B : Framed s) {z : ChartPoint}

theorem log_smooth : ContDiffOn ℝ ∞ (fun z => Real.log (B.n z)) (slab s) :=
  B.lapse_smooth.log fun _ hz => (B.n_pos hz).ne'

section Pointwise
variable (hz : z ∈ slab s) (hn : 1/2 ≤ B.n z)
include hz hn

theorem inverse_lapse (y : ℝ) : |(B.n z)⁻¹ * y| ≤ 2 * |y| := by
  rw [abs_mul,abs_of_pos (inv_pos.mpr (B.n_pos hz))]
  exact mul_le_mul_of_nonneg_right (by simpa using inv_anti₀ (by norm_num) hn) (abs_nonneg _)

/-- The acceleration is at most twice the differential of the lapse. -/
theorem aa_le : len B.aa z ≤ 2 * len (B.ds B.n) z := by
  refine arrayNorm_le_factor fun i => ?_
  have h : B.aa i z = (B.n z)⁻¹ * B.ds B.n i z := by
    rw [B.ds_lapse hz,inv_mul_cancel_left₀ (B.n_pos hz).ne']
  exact h ▸ B.inverse_lapse hz hn _

omit hn in
/-- The entries of `∇a = n⁻¹∇²n - a ⊗ a`. -/
theorem log_hessian (i j : Fin 3) : B.entry (B.hess fun z => Real.log (B.n z)) i j z =
    (B.n z)⁻¹ * B.entry (B.hess B.n) i j z - B.aa i z * B.aa j z := by
  have hn₀ := (B.n_pos hz).ne'
  have h₁ : B.ds (B.ds B.n j) i z = B.n z * B.aa i z * B.aa j z + B.n z * B.ds (B.aa j) i z := by
    rw [B.ds_congr hz (fun y hy => B.ds_lapse hy j) i,B.ds_mul B.lapse_smooth (B.aa_smooth j) hz,
      B.ds_lapse hz]
  rw [B.hess_entry B.log_smooth hz,B.hess_entry B.lapse_smooth hz,h₁,
    B.ds_congr hz (fun y hy => B.log_lapse hy j) i]
  simp only [B.log_lapse hz,B.ds_lapse hz]
  have h₂ : ∑ m : Fin 3, B.A i.succ z m.succ j.succ * (B.n z * B.aa m z) =
      B.n z * ∑ m : Fin 3, B.A i.succ z m.succ j.succ * B.aa m z := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [h₂]
  field_simp
  ring

theorem log_hessian_le : len (B.hessArray fun z => Real.log (B.n z)) z ≤
    2 * len (B.hessArray B.n) z + 4 * (len (B.ds B.n) z * len (B.ds B.n) z) := by
  have ha := B.aa_le hz hn
  have h₀ := len_nonneg B.aa z
  have h₁ : arrayNorm (fun p : Fin 3 × Fin 3 => (B.n z)⁻¹ * B.hessArray B.n p z) ≤
      2 * len (B.hessArray B.n) z := arrayNorm_le_factor fun p => B.inverse_lapse hz hn _
  have h₂ : arrayNorm (fun p : Fin 3 × Fin 3 => B.aa p.1 z * B.aa p.2 z) =
      len B.aa z * len B.aa z := arrayNorm_product (fun i => B.aa i z) fun i => B.aa i z
  have h₃ : len (B.hessArray fun z => Real.log (B.n z)) z = arrayNorm fun p : Fin 3 × Fin 3 =>
      (B.n z)⁻¹ * B.hessArray B.n p z - B.aa p.1 z * B.aa p.2 z :=
    congrArg arrayNorm (funext fun p => B.log_hessian hz p.1 p.2)
  rw [h₃]
  refine (arrayNorm_two _ _).trans ((add_le_add h₁ (h₂.trans_le
    (mul_self_le_mul_self h₀ ha))).trans_eq ?_)
  ring

omit hn in
/-- The normal derivatives of the acceleration entries. -/
theorem rate_entry (i : Fin 3) : B.rateArray i z = (B.n z)⁻¹ * B.ds (B.dT B.n) i z +
    (∑ j : Fin 3, B.kk i j z * B.aa j z + ∑ j : Fin 3, B.A 0 z j.succ i.succ * B.aa j z) := by
  have hn₀ := (B.n_pos hz).ne'
  have h₁ : B.rateArray i z = B.dT (B.aa i) z := by
    have he : EqOn (B.ds (fun z => Real.log (B.n z)) i) (B.aa i) (slab s) :=
      fun y hy => B.log_lapse hy i
    rw [rateArray,dT,dT,fderivWithin_congr he (he hz)]
  have h₂ := B.lapse_mixed hz i
  rw [h₁,← Finset.sum_add_distrib,h₂,inv_mul_cancel_left₀ hn₀]
  refine (sub_add_cancel _ _).symm.trans (congrArg _ (Finset.sum_congr rfl fun j _ => ?_))
  exact add_mul _ _ _

theorem rate_le : len B.rateArray z ≤ 2 * len (B.ds (B.dT B.n)) z +
    (2 * (len B.secondArray z * len (B.ds B.n) z) +
      2 * √2 * (len B.pairs₀ z * len (B.ds B.n) z)) := by
  have ha := B.aa_le hz hn
  have h₁ : arrayNorm (fun i : Fin 3 => (B.n z)⁻¹ * B.ds (B.dT B.n) i z) ≤
      2 * len (B.ds (B.dT B.n)) z := arrayNorm_le_factor fun p => B.inverse_lapse hz hn _
  have h₂ : arrayNorm (fun i : Fin 3 => ∑ j : Fin 3, B.kk i j z * B.aa j z) ≤
      len B.secondArray z * len B.aa z :=
    arrayNorm_vector (fun p : Fin 3 × Fin 3 => B.kk p.1 p.2 z) fun j => B.aa j z
  have h₃ : arrayNorm (fun i : Fin 3 => ∑ j : Fin 3, B.A 0 z j.succ i.succ * B.aa j z) ≤
      √2 * len B.pairs₀ z * len B.aa z := by
    refine (arrayNorm_vector (fun p : Fin 3 × Fin 3 => B.A 0 z p.2.succ p.1.succ)
      fun j => B.aa j z).trans (mul_le_mul_of_nonneg_right ?_ (len_nonneg _ _))
    rw [← B.temporal_len hz]
    exact arrayNorm_injective (φ := fun p : Fin 3 × Fin 3 => ((p.2.succ,p.1.succ) : Fin 4 × Fin 4))
      (fun p q h => Prod.ext (Fin.succ_injective _ (congrArg Prod.snd h))
        (Fin.succ_injective _ (congrArg Prod.fst h))) fun a => B.temporal a z
  have h₄ : len B.rateArray z = arrayNorm fun i : Fin 3 => (B.n z)⁻¹ * B.ds (B.dT B.n) i z +
      (∑ j : Fin 3, B.kk i j z * B.aa j z + ∑ j : Fin 3, B.A 0 z j.succ i.succ * B.aa j z) :=
    congrArg arrayNorm (funext fun i => B.rate_entry hz i)
  rw [h₄]
  refine (arrayNorm_sum _ _).trans (add_le_add h₁ ((arrayNorm_sum _ _).trans
    (add_le_add (h₂.trans ?_) (h₃.trans ?_))))
  · exact (mul_le_mul_of_nonneg_left ha (len_nonneg _ _)).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_left ha (mul_nonneg (Real.sqrt_nonneg 2)
      (len_nonneg _ _))).trans_eq (by ring)

end Pointwise

/-- The sum assumed in `st:fd154-3:acceleration` on one leaf. -/
def accelerationInput {t : ℝ} (ht : t ∈ Icc 0 s) : ℝ≥0∞ :=
  let hg := B.leaf_riemannian ht
  let μ := volumeMeasure hg
  let n : X → ℝ := fun x => B.n (t,x)
  let Tn : X → ℝ := fun x => B.dT B.n (t,x)
  eLpNorm (hg.differentialNorm n) 4 μ + eLpNorm (hg.differentialNorm n) 6 μ +
    eLpNorm (hg.differentialNorm n) ⊤ μ + eLpNorm (P hg n) 2 μ + eLpNorm (P hg n) 3 μ +
    eLpNorm (hg.differentialNorm Tn) 2 μ + eLpNorm (hg.differentialNorm Tn) 3 μ +
    eLpNorm (K hg (B.leafK t)) 2 μ + eLpNorm (K hg (B.leafK t)) 3 μ +
    B.leafNorm t 4 B.pairs₀ + B.leafNorm t 6 B.pairs₀

/-- The norms of `∇a` and `Ta` in `L²` and `L³` on one leaf, where `a = d log n`. -/
def accelerationSum {t : ℝ} (ht : t ∈ Icc 0 s) : ℝ≥0∞ :=
  let hg := B.leaf_riemannian ht
  let μ := volumeMeasure hg
  let l : X → ℝ := fun x => Real.log (B.n (t,x))
  eLpNorm (P hg l) 2 μ + eLpNorm (P hg l) 3 μ + B.leafNorm t 2 B.rateArray +
    B.leafNorm t 3 B.rateArray

/-- The bounds of `∇a` and `Ta` at one exponent, with `r⁻¹ + r⁻¹ = p⁻¹`. -/
theorem acceleration_le {t : ℝ} (ht : t ∈ Icc 0 s) (hn : ∀ x, 1/2 ≤ B.n (t,x)) {p r : ℝ≥0∞}
    (hp : 1 ≤ p) (hr : r⁻¹ + r⁻¹ = p⁻¹) {a : ℝ} (ha : 0 ≤ a)
    (hd : eLpNorm ((B.leaf_riemannian ht).differentialNorm fun x => B.n (t,x)) r
      (volumeMeasure (B.leaf_riemannian ht)) ≤ ENNReal.ofReal a)
    (hs : eLpNorm ((B.leaf_riemannian ht).differentialNorm fun x => B.n (t,x)) ⊤
      (volumeMeasure (B.leaf_riemannian ht)) ≤ ENNReal.ofReal a)
    (hh : eLpNorm (P (B.leaf_riemannian ht) fun x => B.n (t,x)) p
      (volumeMeasure (B.leaf_riemannian ht)) ≤ ENNReal.ofReal a)
    (hT : eLpNorm ((B.leaf_riemannian ht).differentialNorm fun x => B.dT B.n (t,x)) p
      (volumeMeasure (B.leaf_riemannian ht)) ≤ ENNReal.ofReal a)
    (hk : eLpNorm (K (B.leaf_riemannian ht) (B.leafK t)) p
      (volumeMeasure (B.leaf_riemannian ht)) ≤ ENNReal.ofReal a)
    (hA : B.leafNorm t r B.pairs₀ ≤ ENNReal.ofReal a) :
    eLpNorm (P (B.leaf_riemannian ht) fun x => Real.log (B.n (t,x))) p
        (volumeMeasure (B.leaf_riemannian ht)) ≤ ENNReal.ofReal (2*a + 4*(a*a)) ∧
      B.leafNorm t p B.rateArray ≤ ENNReal.ofReal (2*a + (2*(a*a) + 2*√2*(a*a))) := by
  have hz (x : X) : ((t,x) : ChartPoint) ∈ slab s := ⟨ht,mem_univ _⟩
  have b₁ := B.differential_bound ht B.lapse_smooth ha hd
  have b₂ := B.differential_bound ht B.lapse_smooth ha hs
  have b₃ := B.hessian_bound ht B.lapse_smooth ha hh
  have b₄ := B.differential_bound ht (B.dT_smooth B.lapse_smooth) ha hT
  have b₅ := B.second_bound ht ha hk
  have b₆ := B.leafNorm_bound ht B.pairs₀_smooth ha hA
  constructor
  · refine ((b₃.scale zero_le_two).add ((b₁.mul b₁ hr).scale zero_le_four) hp).bound fun x => ?_
    have he : P (B.leaf_riemannian ht) (fun x => Real.log (B.n (t,x))) x =
        len (B.hessArray fun z => Real.log (B.n z)) (t,x) := B.hessian_len B.log_smooth ht x
    rw [he,abs_of_nonneg (len_nonneg _ _)]
    exact B.log_hessian_le (hz x) (hn x)
  · rw [B.leafNorm_eq ht]
    refine ((b₄.scale zero_le_two).add (((b₅.mul b₂ (holder_top p)).scale zero_le_two).add
      ((b₆.mul b₁ hr).scale (by positivity)) hp) hp).bound fun x => ?_
    rw [abs_of_nonneg (len_nonneg _ _)]
    exact B.rate_le (hz x) (hn x)

end Framed

/-- **Lemma** `st:fd154-3:acceleration`. For each `A ≥ 1` there is a constant depending only on A
which bounds `∇a` and `Ta` in `L²` and `L³` for `a = d log n` on every leaf with `1/2 ≤ n ≤ 1`. -/
theorem acceleration_bounds {A : ℝ} (hA : 1 ≤ A) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {s m : ℝ} (D : NormalData s m), m ≤ 1 → ∀ {t : ℝ} (ht : t ∈ Icc 0 s),
      (∀ x, 1/2 ≤ D.n (t,x) ∧ D.n (t,x) ≤ 1) → D.accelerationInput ht ≤ ENNReal.ofReal (A*m) →
        D.accelerationSum ht ≤ ENNReal.ofReal (C*m) := by
  refine ⟨8*A + 18*A^2,by nlinarith,fun {s m} D hm {t} ht hn h => ?_⟩
  have hm₀ := D.size.le
  have ha : 0 ≤ A*m := mul_nonneg (zero_le_one.trans hA) hm₀
  obtain ⟨h,q₆⟩ := split_le h
  obtain ⟨h,q₄⟩ := split_le h
  obtain ⟨h,k₃⟩ := split_le h
  obtain ⟨h,k₂⟩ := split_le h
  obtain ⟨h,T₃⟩ := split_le h
  obtain ⟨h,T₂⟩ := split_le h
  obtain ⟨h,h₃⟩ := split_le h
  obtain ⟨h,h₂⟩ := split_le h
  obtain ⟨h,d₀⟩ := split_le h
  obtain ⟨d₄,d₆⟩ := split_le h
  have r₂ := D.acceleration_le ht (fun x => (hn x).1) one_le_two holder_four_four ha d₄ d₀ h₂ T₂
    k₂ q₄
  have r₃ := D.acceleration_le ht (fun x => (hn x).1) (by norm_num) holder_six_six ha d₆ d₀ h₃ T₃
    k₃ q₆
  have hq₀ : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hq : √2 ≤ 3/2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have haa : 0 ≤ A*m*(A*m) := mul_nonneg ha ha
  have hs : A*m*(A*m) ≤ A^2*m := by
    have h₁ : A*m*(A*m) = A^2*(m*m) := by ring
    rw [h₁]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hm₀ hm) (sq_nonneg A)
  have hqs : √2 * (A*m*(A*m)) ≤ 3/2 * (A*m*(A*m)) := mul_le_mul_of_nonneg_right hq haa
  refine (add_le_ofReal (by positivity) (by positivity) (add_le_ofReal (by positivity)
    (by positivity) (add_le_ofReal (by positivity) (by positivity) r₂.1 r₃.1) r₂.2) r₃.2).trans
      (ENNReal.ofReal_le_ofReal ?_)
  linarith only [hs,hqs]

end Curvature.Optical.Lapse
