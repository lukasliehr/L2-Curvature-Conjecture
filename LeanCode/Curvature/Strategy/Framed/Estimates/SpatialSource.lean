import Curvature.Strategy.Framed.Estimates.LaplaceCommutator

/-!
# Source bounds for the differentiated spatial lapse

Lemma `st:fd154-3:spatial-lapse-source`. The derivatives `u_i = e_i n` of the lapse satisfy
`Δu_i = e_i(n|k|²) + [Δ,e_i]n`. Every term is a product of at least two lengths among `dn`, `d²n`,
`k`, `A` and `dA`, so Hölder's inequality bounds it by the square of the size.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open DivCurl (arrayNorm arrayNorm_nonneg)
open Green.LogLapse (K dK P)
open Harmonic (X laplacian volumeMeasure)

namespace Framed

variable {s : ℝ} (B : Framed s) {z : ChartPoint} {t : ℝ}

/-- The ordered second derivatives are the Hessian entries plus one product with a rotation. -/
theorem frameSecond_le {f : ChartPoint → ℝ} (hf : ContDiffOn ℝ ∞ f (slab s)) (hz : z ∈ slab s) :
    len (B.frameSecond f) z ≤ len (B.hessArray f) z + √2 * (len B.pairs z * len (B.ds f) z) := by
  have h₁ : (fun p => B.frameSecond f p z) = fun p : Fin 3 × Fin 3 => B.hessArray f p z +
      ∑ m : Fin 3, B.A p.1.succ z m.succ p.2.succ * B.ds f m z := funext fun p => by
    have h := B.hess_entry hf hz p.1 p.2
    change B.hessArray f p z = _ at h
    rw [h,sub_add_cancel]
    rfl
  have h₂ : arrayNorm (fun q : (Fin 3 × Fin 3) × Fin 3 => B.A q.1.1.succ z q.2.succ q.1.2.succ) ≤
      √2 * len B.pairs z := B.rotation_len.trans_eq (B.spatial_len hz)
  have h₃ := (arrayNorm_vector (fun q : (Fin 3 × Fin 3) × Fin 3 =>
    B.A q.1.1.succ z q.2.succ q.1.2.succ) fun m => B.ds f m z).trans
      (mul_le_mul_of_nonneg_right h₂ (arrayNorm_nonneg _))
  rw [len,h₁]
  refine (arrayNorm_sum _ _).trans (add_le_add le_rfl (h₃.trans_eq ?_))
  rw [mul_assoc]
  rfl

/-- The derivatives of the second form entries are entries of `dA`. -/
theorem d_secondArray_len (hz : z ∈ slab s) (i : Fin 3) :
    arrayNorm (fun p => B.ds (B.secondArray p) i z) ≤ √2 * len (B.d B.pairs) z := by
  have he : (fun p => B.ds (B.secondArray p) i z) =
      fun p : Fin 3 × Fin 3 => -B.d B.spatial (i,(p.1,0,p.2.succ)) z :=
    funext fun p => B.ds_kk hz i p.1 p.2
  rw [he,arrayNorm_neg,← B.d_spatial_len hz]
  refine arrayNorm_injective (φ := fun p : Fin 3 × Fin 3 =>
    ((i,p.1,0,p.2.succ) : Fin 3 × Fin 3 × Fin 4 × Fin 4)) (fun p q h => ?_)
      fun a => B.d B.spatial a z
  simp only [Prod.mk.injEq,Fin.succ_inj,true_and] at h
  exact Prod.ext h.1 h.2

/-- The maximal lapse equation in the frame. -/
theorem lapse_lap (hv : B.Vacuum) (hm : B.Maximal) (hz : z ∈ slab s) :
    B.lap B.n z = B.n z * ∑ p, B.secondArray p z * B.secondArray p z := by
  obtain ⟨t,x⟩ := z
  have ht : t ∈ Icc 0 s := hz.1
  have h := ReferenceLapse.NormalEquation.lapse_equation (D := B.product) ht x
    (B.product_vacuum hv) (B.product_maximal hm)
  have h₁ : laplacian (B.leaf_riemannian ht) (fun x => B.n (t,x)) x = B.lap B.n (t,x) :=
    B.laplacian_ds ht B.lapse_smooth x
  refine h₁.symm.trans (h.trans (congrArg (B.n (t,x) * ·) ?_))
  change K (B.leaf_riemannian ht) (B.leafK t) x ^ 2 = _
  rw [B.K_eq ht x,DivCurl.arrayNorm_sq]
  exact Finset.sum_congr rfl fun p _ => sq _

/-- The derivative of the source `n|k|²` of the lapse equation. -/
theorem ds_lapse_source (hv : B.Vacuum) (hm : B.Maximal) (hz : z ∈ slab s) (hn : B.n z ≤ 1)
    (i : Fin 3) : |B.ds (B.lap B.n) i z| ≤
      len (B.ds B.n) z * (len B.secondArray z * len B.secondArray z) +
        2 * √2 * (len B.secondArray z * len (B.d B.pairs) z) := by
  have hk (p : Fin 3 × Fin 3) := B.secondArray_smooth p
  have hV : ContDiffOn ℝ ∞ (fun y => ∑ p, B.secondArray p y * B.secondArray p y) (slab s) :=
    .sum fun p _ => (hk p).mul (hk p)
  have h₁ : B.ds (B.lap B.n) i z = B.ds B.n i z * (∑ p, B.secondArray p z * B.secondArray p z) +
      B.n z * (2 * ∑ p, B.secondArray p z * B.ds (B.secondArray p) i z) := by
    rw [B.ds_congr hz (fun y hy => B.lapse_lap hv hm hy) i,B.ds_mul B.lapse_smooth hV hz,
      B.ds_sum (F := fun p y => B.secondArray p y * B.secondArray p y)
        (fun p => (hk p).mul (hk p)) hz,Finset.mul_sum (a := (2:ℝ))]
    refine congrArg₂ (· + ·) rfl (congrArg (B.n z * ·) (Finset.sum_congr rfl fun p _ => ?_))
    rw [B.ds_mul (hk p) (hk p) hz]
    ring
  have h₂ : ∑ p, B.secondArray p z * B.secondArray p z =
      len B.secondArray z * len B.secondArray z := by
    rw [← sq,len,DivCurl.arrayNorm_sq]
    exact Finset.sum_congr rfl fun p _ => (sq _).symm
  have h₃ : |B.ds B.n i z| ≤ len (B.ds B.n) z := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => B.ds B.n i z ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have h₄ := (arrayNorm_pairing (fun p => B.secondArray p z)
    fun p => B.ds (B.secondArray p) i z).trans (mul_le_mul_of_nonneg_left (B.d_secondArray_len hz i)
      (arrayNorm_nonneg _))
  have h₅ : |B.n z * (2 * ∑ p, B.secondArray p z * B.ds (B.secondArray p) i z)| ≤
      2 * (len B.secondArray z * (√2 * len (B.d B.pairs) z)) := by
    rw [abs_mul,abs_mul,abs_two,abs_of_pos (B.n_pos hz)]
    exact (mul_le_of_le_one_left (by positivity) hn).trans
      (mul_le_mul_of_nonneg_left h₄ zero_le_two)
  rw [h₁,h₂]
  refine (abs_add_le _ _).trans (add_le_add ?_ (h₅.trans_eq (by ring)))
  rw [abs_mul,abs_of_nonneg (mul_nonneg (len_nonneg B.secondArray z) (len_nonneg _ _))]
  exact mul_le_mul_of_nonneg_right h₃ (mul_nonneg (len_nonneg _ _) (len_nonneg _ _))

/-- The Laplacian of `e_i n` at one point. -/
theorem source_le (hv : B.Vacuum) (hm : B.Maximal) (hz : z ∈ slab s) (hn : B.n z ≤ 1)
    (i : Fin 3) : |B.lap (B.ds B.n i) z| ≤
      len (B.ds B.n) z * (len B.secondArray z * len B.secondArray z) +
        (2 * √2 * (len B.secondArray z * len (B.d B.pairs) z) +
          (4 * √2 * (len B.pairs z * len (B.frameSecond B.n) z) +
            (6 * √2 * (len (B.d B.pairs) z * len (B.ds B.n) z) +
              8 * (len B.pairs z * len B.pairs z * len (B.ds B.n) z)))) := by
  have h₁ := B.ds_lapse_source hv hm hz hn i
  have h₂ := B.lap_commutator_le B.lapse_smooth hz i
  have hq₀ : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have r₀ := len_nonneg B.rotationArray z
  have r₁ := B.rotationArray_len hz
  have r₂ := B.d_rotationArray_len hz
  have hf := len_nonneg (B.ds B.n) z
  have hp := len_nonneg B.pairs z
  have c₁ := mul_le_mul_of_nonneg_right r₁ (len_nonneg (B.frameSecond B.n) z)
  have c₂ := mul_le_mul_of_nonneg_right r₂ hf
  have c₃ : len B.rotationArray z * len B.rotationArray z * len (B.ds B.n) z ≤
      2 * (len B.pairs z * len B.pairs z * len (B.ds B.n) z) := by
    refine (mul_le_mul_of_nonneg_right (mul_self_le_mul_self r₀ r₁) hf).trans_eq ?_
    linear_combination (len B.pairs z * len B.pairs z * len (B.ds B.n) z) * hq
  have h₃ := abs_add_le (B.lap (B.ds B.n i) z - B.ds (B.lap B.n) i z) (B.ds (B.lap B.n) i z)
  rw [sub_add_cancel] at h₃
  linarith only [h₁,h₂,h₃,c₁,c₂,c₃]

/-- The sum assumed in `st:fd154-3:spatial-lapse-source` on one leaf. -/
def sourceInput (ht : t ∈ Icc 0 s) : ℝ≥0∞ :=
  let hg := B.leaf_riemannian ht
  let μ := volumeMeasure hg
  let n : X → ℝ := fun x => B.n (t,x)
  eLpNorm (hg.differentialNorm n) 3 μ + eLpNorm (hg.differentialNorm n) 6 μ +
    eLpNorm (P hg n) 2 μ + eLpNorm (K hg (B.leafK t)) 6 μ + eLpNorm (dK hg (B.leafK t)) 2 μ +
    B.leafNorm t 6 B.pairs + B.leafNorm t 2 (B.d B.pairs)

/-- The conclusions of `st:fd154-3:spatial-lapse-source` with separate sizes. -/
structure SourceBounds (ht : t ∈ Icc 0 s) (a e : ℝ) : Prop where
  laplacian : eLpNorm (laplacian (B.leaf_riemannian ht) fun x => B.n (t,x)) 3
    (volumeMeasure (B.leaf_riemannian ht)) ≤ ENNReal.ofReal e
  source : ∀ i, eLpNorm (Harmonic.laplacian (B.leaf_riemannian ht) fun x => B.ds B.n i (t,x)) (3/2)
    (volumeMeasure (B.leaf_riemannian ht)) ≤ ENNReal.ofReal e
  second : B.leafNorm t 2 (B.frameSecond B.n) ≤ ENNReal.ofReal a
  six : ∀ i, eLpNorm (fun x => B.ds B.n i (t,x)) 6
    (volumeMeasure (B.leaf_riemannian ht)) ≤ ENNReal.ofReal a
  two : ∀ i, eLpNorm ((B.leaf_riemannian ht).differentialNorm fun x => B.ds B.n i (t,x)) 2
    (volumeMeasure (B.leaf_riemannian ht)) ≤ ENNReal.ofReal a

variable {B} in
theorem source_bounds (hv : B.Vacuum) (hm : B.Maximal) (ht : t ∈ Icc 0 s)
    (hn : ∀ x, B.n (t,x) ≤ 1) {a : ℝ} (ha : 0 ≤ a) (h : B.sourceInput ht ≤ ENNReal.ofReal a) :
    B.SourceBounds ht (a + 3/2*a^2) (18*a^2 + 17*a^3) := by
  have hz (x : X) : ((t,x) : ChartPoint) ∈ slab s := ⟨ht,mem_univ _⟩
  obtain ⟨h,i₇⟩ := split_le h
  obtain ⟨h,i₆⟩ := split_le h
  obtain ⟨h,-⟩ := split_le h
  obtain ⟨h,i₄⟩ := split_le h
  obtain ⟨h,i₃⟩ := split_le h
  obtain ⟨i₁,i₂⟩ := split_le h
  have hds := B.ds_smooth B.lapse_smooth
  have b₁ := B.differential_bound ht B.lapse_smooth ha i₁
  have b₂ := B.differential_bound ht B.lapse_smooth ha i₂
  have b₃ := B.hessian_bound ht B.lapse_smooth ha i₃
  have b₄ := B.second_bound ht ha i₄
  have b₅ := B.leafNorm_bound ht B.pairs_smooth ha i₆
  have b₆ := B.leafNorm_bound ht (B.d_smooth B.pairs_smooth) ha i₇
  have hq₀ : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hq : √2 ≤ 3/2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have b₇ : NormBound (volumeMeasure (B.leaf_riemannian ht)) 2
      (fun x => len (B.frameSecond B.n) (t,x)) (a + √2*(a*a)) :=
    (b₃.add ((b₅.mul b₁ holder_six_three).scale hq₀) one_le_two).mono
      (len_continuous (B.frameSecond_smooth B.lapse_smooth) ht).aestronglyMeasurable fun x => by
        rw [abs_of_nonneg (len_nonneg _ _)]
        exact B.frameSecond_le B.lapse_smooth (hz x)
  have b₈ := b₇.weaken (b := a + 3/2*a^2) (by
    have h := mul_le_mul_of_nonneg_right hq (mul_nonneg ha ha)
    linarith only [h])
  refine ⟨?_,fun i => ?_,?_,fun i => ?_,fun i => ?_⟩
  · refine ((b₄.mul b₄ holder_six_six).weaken (b := 18*a^2 + 17*a^3) (by
      nlinarith only [sq_nonneg a,pow_nonneg ha 3])).bound fun x => ?_
    rw [B.laplacian_ds ht B.lapse_smooth x]
    change |B.lap B.n (t,x)| ≤ _
    have h₂ : ∑ p, B.secondArray p (t,x) * B.secondArray p (t,x) =
        len B.secondArray (t,x) * len B.secondArray (t,x) := by
      rw [← sq,len,DivCurl.arrayNorm_sq]
      exact Finset.sum_congr rfl fun p _ => (sq _).symm
    have h₃ := mul_nonneg (len_nonneg B.secondArray (t,x)) (len_nonneg B.secondArray (t,x))
    rw [B.lapse_lap hv hm (hz x),h₂,abs_mul,abs_of_pos (B.n_pos (hz x)),abs_of_nonneg h₃]
    exact mul_le_of_le_one_left h₃ (hn x)
  · have h₁ : (1:ℝ≥0∞) ≤ 3/2 := one_le_three_halves
    refine (((b₁.mul (b₄.mul b₄ holder_six_six) holder_three_three).add
      (((b₄.mul b₆ holder_six_two).scale (c := 2*√2) (by positivity)).add
        (((b₅.mul b₇ holder_six_two).scale (c := 4*√2) (by positivity)).add
          (((b₆.mul b₂ holder_two_six).scale (c := 6*√2) (by positivity)).add
            (((b₅.mul b₅ holder_six_six).mul b₁ holder_three_three).scale (c := 8) (by norm_num))
              h₁) h₁) h₁) h₁).weaken ?_).bound fun x => ?_
    · have h₂ : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
      have h₃ := mul_le_mul_of_nonneg_right hq (sq_nonneg a)
      nlinarith only [h₂,h₃,congrArg (· * a^3) h₂]
    · rw [B.laplacian_ds ht (hds i) x]
      exact B.source_le hv hm (hz x) (hn x) i
  · rw [B.leafNorm_eq ht]
    exact b₈.le
  · refine (b₂.weaken (by nlinarith only [sq_nonneg a])).bound fun x => ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => B.ds B.n i (t,x) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  · refine b₈.bound fun x => ?_
    rw [B.differential_len (hds i) ht x,abs_of_nonneg (len_nonneg _ _)]
    exact arrayNorm_injective (φ := fun l : Fin 3 => (l,i)) (fun p q h => (Prod.ext_iff.mp h).1)
      fun p => B.frameSecond B.n p (t,x)

end Framed

/-- **Lemma** `st:fd154-3:spatial-lapse-source`. For each `A ≥ 1` there is a constant depending only
on A such that on every leaf with `n ≤ 1` the bound `Am` of the inputs gives the size `m²` for the
Laplacians of n and of `u_i = e_i n`, and the size m for `d²n`, `u_i` and `du_i`. The positivity of
the lapse and the equation `Δn = n|k|²` hold on every leaf of the data. -/
theorem spatial_lapse_source {A : ℝ} (hA : 1 ≤ A) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {s m : ℝ} (D : NormalData s m), m ≤ 1 → ∀ {t : ℝ} (ht : t ∈ Icc 0 s),
      (∀ x, D.n (t,x) ≤ 1) → D.sourceInput ht ≤ ENNReal.ofReal (A*m) →
        let hg := D.leaf_riemannian ht
        let μ := volumeMeasure hg
        let u : Fin 3 → X → ℝ := fun i x => D.ds D.n i (t,x)
        eLpNorm (laplacian hg fun x => D.n (t,x)) 3 μ ≤ ENNReal.ofReal (C*m^2) ∧
          ∑ i, eLpNorm (laplacian hg (u i)) (3/2) μ ≤ ENNReal.ofReal (C*m^2) ∧
          D.leafNorm t 2 (D.frameSecond D.n) +
            ∑ i, (eLpNorm (u i) 6 μ + eLpNorm (hg.differentialNorm (u i)) 2 μ) ≤
              ENNReal.ofReal (C*m) := by
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  refine ⟨7*A + 60*A^2 + 51*A^3,by nlinarith [sq_nonneg A,pow_nonneg hA₀ 3],
    fun {s m} D hm {t} ht hn h => ?_⟩
  have hm₀ := D.size.le
  have ha : 0 ≤ A*m := mul_nonneg hA₀ hm₀
  have H := Framed.source_bounds D.vacuum D.maximal ht hn ha h
  have hm₂ : m^2 ≤ m := pow_le_of_le_one hm₀ hm two_ne_zero
  have hm₃ : m^3 ≤ m^2 := pow_le_pow_of_le_one hm₀ hm (by norm_num)
  have c₂ : A^2*m^2 ≤ A^2*m := mul_le_mul_of_nonneg_left hm₂ (sq_nonneg A)
  have c₃ : A^3*m^3 ≤ A^3*m^2 := mul_le_mul_of_nonneg_left hm₃ (pow_nonneg hA₀ 3)
  have p₁ : 0 ≤ A*m^2 := by positivity
  have p₂ : 0 ≤ A^2*m^2 := by positivity
  have p₃ : 0 ≤ A^3*m^2 := by positivity
  have p₄ : 0 ≤ A^2*m := by positivity
  have p₅ : 0 ≤ A^3*m := by positivity
  have e₀ : 0 ≤ 18*(A*m)^2 + 17*(A*m)^3 := by positivity
  have a₀ : 0 ≤ A*m + 3/2*(A*m)^2 := by positivity
  refine ⟨H.laplacian.trans (ENNReal.ofReal_le_ofReal ?_),?_,?_⟩
  · linarith only [c₃,p₁,p₂,p₃]
  · rw [Fin.sum_univ_three]
    refine (add_le_ofReal (add_nonneg e₀ e₀) e₀ (add_le_ofReal e₀ e₀ (H.source 0) (H.source 1))
      (H.source 2)).trans (ENNReal.ofReal_le_ofReal ?_)
    linarith only [c₃,p₁,p₂,p₃]
  · rw [Fin.sum_univ_three]
    have b (i : Fin 3) := add_le_ofReal a₀ a₀ (H.six i) (H.two i)
    refine (add_le_ofReal a₀ (by positivity) H.second (add_le_ofReal (by positivity) (by positivity)
      (add_le_ofReal (by positivity) (by positivity) (b 0) (b 1)) (b 2))).trans
        (ENNReal.ofReal_le_ofReal ?_)
    linarith only [c₂,p₄,p₅]

end Curvature.Optical.Lapse
