import Curvature.LeafHessian.Result
import Curvature.Strategy.Framed.Estimates.SpatialSource

/-!
# Critical spatial lapse Hessians

Lemma `st:fd154-3:spatial-lapse-hessians`. The leaf Hessian theorem applies to the lapse in `L³` and
to each derivative `u_i = e_i n` in `L^(3/2)`, with the sources of the preceding lemma. The third
covariant derivatives of the lapse are the entries `e_l e_j u_i` plus products with the rotations.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open Framed (len len_continuous slice_smooth)
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_sq arrayNorm_contract arrayNorm_reindex)
open Green (covectorLength)
open Green.LogLapse (K dK P)
open Harmonic (X laplacian volumeMeasure)
open LeafHessian (HessianData Tolerances hessianCost hessianCost_ge_one second)

local notation "S" => 𝓘(ℝ,X)

namespace Framed

variable {s : ℝ} (B : Framed s) {z : ChartPoint} {t : ℝ} {f : ChartPoint → ℝ}

section Third
variable (hf : ContDiffOn ℝ ∞ f (slab s)) (hz : z ∈ slab s)
include hf hz

/-- The derivative of a Hessian entry in the frame. -/
theorem ds_hessArray (l i j : Fin 3) : B.ds (B.hessArray f (i,j)) l z =
    B.ds (B.ds (B.ds f j) i) l z -
      (∑ m : Fin 3, B.ds (B.rotationArray (i,m,j)) l z * B.ds f m z +
        ∑ m : Fin 3, B.rotationArray (i,m,j) z * B.ds (B.ds f m) l z) := by
  have h₁ (m : Fin 3) := B.ds_smooth hf m
  have h₂ (m : Fin 3) := (B.rotationArray_smooth (i,m,j)).mul (h₁ m)
  rw [B.ds_congr (f := B.hessArray f (i,j)) (h := fun y => B.ds (B.ds f j) i y -
      ∑ m : Fin 3, B.rotationArray (i,m,j) y * B.ds f m y) hz
      (fun y hy => B.hess_entry hf hy i j) l,
    B.ds_sub (B.ds_smooth (h₁ j) i) (.sum fun m _ => h₂ m) hz,
    B.ds_sum (F := fun m y => B.rotationArray (i,m,j) y * B.ds f m y) h₂ hz,
    ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun m _ =>
    B.ds_mul (B.rotationArray_smooth (i,m,j)) (h₁ m) hz l)

/-- The third covariant derivatives of a function are bounded by the second frame derivatives of
its first ones and by products with the rotation entries. -/
theorem third_le : arrayNorm (fun p : Fin 3 × Fin 3 × Fin 3 =>
      B.dentry (B.entry (B.hess f)) p.1 p.2.1 p.2.2 z) ≤
    ∑ j : Fin 3, len (B.frameSecond (B.ds f j)) z +
      (√2 * (len (B.d B.pairs) z * len (B.ds f) z) +
        (√2 * (len B.pairs z * len (B.frameSecond f) z) +
          2 * √2 * (len B.pairs z * len (B.hessArray f) z))) := by
  have hq₀ : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hr := B.rotationArray_len hz
  have hdr := B.d_rotationArray_len hz
  let T₁ (p : Fin 3 × Fin 3 × Fin 3) := B.frameSecond (B.ds f p.2.2) (p.1,p.2.1) z
  let T₂ (p : Fin 3 × Fin 3 × Fin 3) :=
    ∑ m : Fin 3, B.ds (B.rotationArray (p.2.1,m,p.2.2)) p.1 z * B.ds f m z
  let T₃ (p : Fin 3 × Fin 3 × Fin 3) :=
    ∑ m : Fin 3, B.rotationArray (p.2.1,m,p.2.2) z * B.ds (B.ds f m) p.1 z
  let T₄ (p : Fin 3 × Fin 3 × Fin 3) :=
    ∑ m : Fin 3, B.rotationArray (p.1,m,p.2.1) z * B.hessArray f (m,p.2.2) z
  let T₅ (p : Fin 3 × Fin 3 × Fin 3) :=
    ∑ m : Fin 3, B.rotationArray (p.1,m,p.2.2) z * B.hessArray f (p.2.1,m) z
  have he : (fun p : Fin 3 × Fin 3 × Fin 3 => B.dentry (B.entry (B.hess f)) p.1 p.2.1 p.2.2 z) =
      fun p => T₁ p - (T₂ p + T₃ p) - T₄ p - T₅ p := funext fun p => by
    change B.ds (B.hessArray f (p.2.1,p.2.2)) p.1 z - T₄ p - T₅ p = _
    rw [B.ds_hessArray hf hz p.1 p.2.1 p.2.2]
    rfl
  have rot : arrayNorm (fun q : (Fin 3 × Fin 3) × Fin 3 => B.rotationArray (q.1.1,q.2,q.1.2) z) ≤
      √2 * len B.pairs z := by
    refine le_trans (arrayNorm_injective (φ := fun q : (Fin 3 × Fin 3) × Fin 3 =>
      ((q.1.1,q.2,q.1.2) : Fin 3 × Fin 3 × Fin 3)) (fun p q h => ?_)
        fun a => B.rotationArray a z) hr
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext h.1 h.2.2) h.2.1
  have h₁ : arrayNorm T₁ ≤ ∑ j : Fin 3, len (B.frameSecond (B.ds f j)) z := by
    refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun j _ => len_nonneg _ _)
    have h : arrayNorm T₁ ^ 2 = ∑ j : Fin 3, len (B.frameSecond (B.ds f j)) z ^ 2 := by
      simp only [arrayNorm_sq,len,Fintype.sum_prod_type,T₁]
      simp only [Fin.sum_univ_three]
      ring
    rw [h]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => len_nonneg _ _
  have h₂ : arrayNorm T₂ ≤ √2 * (len (B.d B.pairs) z * len (B.ds f) z) := by
    refine (arrayNorm_vector (fun q : (Fin 3 × Fin 3 × Fin 3) × Fin 3 =>
      B.ds (B.rotationArray (q.1.2.1,q.2,q.1.2.2)) q.1.1 z) fun m => B.ds f m z).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hdr) (arrayNorm_nonneg _)
    refine arrayNorm_injective (φ := fun q : (Fin 3 × Fin 3 × Fin 3) × Fin 3 =>
      ((q.1.1,q.1.2.1,q.2,q.1.2.2) : Fin 3 × Fin 3 × Fin 3 × Fin 3)) (fun p q h => ?_)
        fun a => B.d B.rotationArray a z
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext h.1 (Prod.ext h.2.1 h.2.2.2)) h.2.2.1
  have h₃ : arrayNorm T₃ ≤ √2 * (len B.pairs z * len (B.frameSecond f) z) := by
    have h := arrayNorm_contract (fun q : (Fin 3 × Fin 3) × Fin 3 =>
      B.rotationArray (q.1.1,q.2,q.1.2) z) fun q : Fin 3 × Fin 3 => B.frameSecond f (q.2,q.1) z
    let e : Fin 3 × Fin 3 × Fin 3 ≃ (Fin 3 × Fin 3) × Fin 3 := Equiv.prodComm _ _
    rw [← arrayNorm_reindex e] at h
    refine h.trans ?_
    rw [← mul_assoc]
    refine mul_le_mul rot (le_of_eq ?_) (arrayNorm_nonneg _) (mul_nonneg hq₀ (len_nonneg _ _))
    exact arrayNorm_reindex (Equiv.prodComm (Fin 3) (Fin 3)) fun p => B.frameSecond f p z
  have h₄ : arrayNorm T₄ ≤ √2 * (len B.pairs z * len (B.hessArray f) z) := by
    have h := arrayNorm_contract (fun q : (Fin 3 × Fin 3) × Fin 3 =>
      B.rotationArray (q.1.1,q.2,q.1.2) z) fun q : Fin 3 × Fin 3 => B.hessArray f q z
    rw [← arrayNorm_reindex (Equiv.prodAssoc (Fin 3) (Fin 3) (Fin 3)).symm] at h
    refine h.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right rot (arrayNorm_nonneg _)
  have h₅ : arrayNorm T₅ ≤ √2 * (len B.pairs z * len (B.hessArray f) z) := by
    have h := arrayNorm_contract (fun q : (Fin 3 × Fin 3) × Fin 3 =>
      B.rotationArray (q.1.1,q.2,q.1.2) z) fun q : Fin 3 × Fin 3 => B.hessArray f (q.2,q.1) z
    let e : Fin 3 × Fin 3 × Fin 3 ≃ (Fin 3 × Fin 3) × Fin 3 :=
      ((Equiv.refl (Fin 3)).prodCongr (Equiv.prodComm (Fin 3) (Fin 3))).trans
        (Equiv.prodAssoc (Fin 3) (Fin 3) (Fin 3)).symm
    rw [← arrayNorm_reindex e] at h
    refine h.trans ?_
    rw [← mul_assoc]
    refine mul_le_mul rot (le_of_eq ?_) (arrayNorm_nonneg _) (mul_nonneg hq₀ (len_nonneg _ _))
    exact arrayNorm_reindex (Equiv.prodComm (Fin 3) (Fin 3)) fun p => B.hessArray f p z
  rw [he]
  have h₆ := arrayNorm_three (fun p => T₁ p - (T₂ p + T₃ p)) T₄ T₅
  have h₇ := arrayNorm_two T₁ fun p => T₂ p + T₃ p
  have h₈ := arrayNorm_sum T₂ T₃
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

end Third

/-- The hypotheses of the leaf Hessian theorem for a slab function. -/
theorem leaf_memLp (hf : ContDiffOn ℝ ∞ f (slab s)) (ht : t ∈ Icc 0 s) {p : ℝ≥0∞} {a : ℝ}
    (h : eLpNorm ((B.leaf_riemannian ht).differentialNorm fun x => f (t,x)) p
      (volumeMeasure (B.leaf_riemannian ht)) ≤ ENNReal.ofReal a) :
    MemLp (covectorLength (B.leafMetric t) (mvfderiv S fun x => f (t,x))) p
      (volumeMeasure (B.leaf_riemannian ht)) := by
  rw [LeafHessian.length_differential (B.leaf_riemannian ht)]
  exact ⟨((B.leaf_riemannian ht).continuous_differentialNorm ((contMDiff_iff_contDiff.mpr
    (slice_smooth hf ht)).of_le (by simp))).aestronglyMeasurable,h.trans_lt ENNReal.ofReal_lt_top⟩

end Framed

/-- **Lemma** `st:fd154-3:spatial-lapse-hessians`. The constant depends only on A, R and `K_ℓ`, and
is chosen before the admissible family, its tolerances and the data. The leaf carries the Hessian
data for the spatial frame of the data in any global chart. The positivity of the lapse and the
equation `Δn = n|k|²` hold on every leaf of the data. -/
theorem spatial_lapse_hessians {A R Kₗ : ℝ} (hA : 1 ≤ A) (_ : 1 ≤ R) (hK : 1 ≤ Kₗ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℝ → ℝ) (γ β : ℝ), Tolerances N γ β →
      ∀ {s m : ℝ} (D : NormalData s m), m ≤ 1 → ∀ {t : ℝ} (ht : t ∈ Icc 0 s)
        (z : Diffeomorph S S X X ∞),
        HessianData z (D.leafBasis ht) (D.leaf_riemannian ht) R Kₗ γ β →
        (∀ x, D.n (t,x) ≤ 1) → D.sourceInput ht ≤ ENNReal.ofReal (A*m) →
          let hg := D.leaf_riemannian ht
          let μ := volumeMeasure hg
          let n : X → ℝ := fun x => D.n (t,x)
          eLpNorm (P hg n) 3 μ +
            eLpNorm (dK hg (Tensor.hessian Initial.basis hg.toSmoothMetric n)) (3/2) μ ≤
              ENNReal.ofReal (C*m) := by
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hH := hessianCost_ge_one (zero_le_one.trans hK)
  have hH₀ : 0 ≤ hessianCost Kₗ := zero_le_one.trans hH
  refine ⟨4 * hessianCost Kₗ * (A + 20*A^2 + 17*A^3) + 6*A^2 + 3*A^3,?_,
    fun N γ β hT {s m} D hm {t} ht z hd hn h => ?_⟩
  · have h₁ : 1 ≤ A + 20*A^2 + 17*A^3 := by nlinarith [sq_nonneg A,pow_nonneg hA₀ 3]
    nlinarith [sq_nonneg A,pow_nonneg hA₀ 3,mul_le_mul hH h₁ zero_le_one hH₀]
  have hm₀ := D.size.le
  set a := A*m with ha'
  have ha : 0 ≤ a := mul_nonneg hA₀ hm₀
  have H := Framed.source_bounds D.vacuum D.maximal ht hn ha h
  obtain ⟨h,i₇⟩ := split_le h
  obtain ⟨h,i₆⟩ := split_le h
  obtain ⟨h,-⟩ := split_le h
  obtain ⟨h,-⟩ := split_le h
  obtain ⟨h,i₃⟩ := split_le h
  obtain ⟨i₁,i₂⟩ := split_le h
  have hq₀ : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hq : √2 ≤ 3/2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hf := D.lapse_smooth
  have hds := D.ds_smooth hf
  have hC {f : ChartPoint → ℝ} (hf : ContDiffOn ℝ ∞ f (slab s)) :
      ContMDiff S 𝓘(ℝ,ℝ) ∞ fun x : X => f (t,x) := contMDiff_iff_contDiff.mpr (slice_smooth hf ht)
  have e₀ : 0 ≤ 18*a^2 + 17*a^3 := by positivity
  have e₁ : 0 ≤ a + 3/2*a^2 := by positivity
  have r₁ : eLpNorm (P (D.leaf_riemannian ht) fun x => D.n (t,x)) 3
      (volumeMeasure (D.leaf_riemannian ht)) ≤
        ENNReal.ofReal (hessianCost Kₗ * (18*a^2 + 17*a^3 + a)) := by
    have E := (LeafHessian.hessian_estimates z (D.leafBasis ht) (D.leaf_riemannian ht) hT hd
      (hC hf)).2.2 (D.leaf_memLp hf ht i₁)
        ⟨LeafHessian.laplacian_measurable (D.leaf_riemannian ht) (hC hf),
          H.laplacian.trans_lt ENNReal.ofReal_lt_top⟩
    rw [LeafHessian.length_differential (D.leaf_riemannian ht)] at E
    refine (le_add_self.trans E).trans ?_
    rw [ENNReal.ofReal_mul hH₀]
    exact mul_le_mul_right (add_le_ofReal e₀ ha H.laplacian i₁) _
  have r₂ (j : Fin 3) : NormBound (volumeMeasure (D.leaf_riemannian ht)) (3/2)
      (fun x => len (D.frameSecond (D.ds D.n j)) (t,x))
        (hessianCost Kₗ * (18*a^2 + 17*a^3 + (a + 3/2*a^2))) := by
    have E := (LeafHessian.hessian_estimates z (D.leafBasis ht) (D.leaf_riemannian ht) hT hd
      (hC (hds j))).1 (D.leaf_memLp (hds j) ht (H.two j))
    rw [LeafHessian.length_differential (D.leaf_riemannian ht)] at E
    refine ⟨(len_continuous (D.frameSecond_smooth (hds j)) ht).aestronglyMeasurable,
      mul_nonneg hH₀ (add_nonneg e₀ e₁),?_⟩
    rw [ENNReal.ofReal_mul hH₀]
    refine le_trans (le_of_eq ?_) ((le_self_add.trans E).trans
      (mul_le_mul_right (add_le_ofReal e₀ e₁ (H.source j) (H.two j)) _))
    exact congrArg (fun F => eLpNorm F (3/2) (volumeMeasure (D.leaf_riemannian ht)))
      (funext fun x => (D.leafBasis_second ht (hds j) x).symm)
  have b₂ := D.differential_bound ht hf ha i₂
  have b₃ := D.hessian_bound ht hf ha i₃
  have b₅ := D.leafNorm_bound ht D.pairs_smooth ha i₆
  have b₆ := D.leafNorm_bound ht (D.d_smooth D.pairs_smooth) ha i₇
  have b₇ := D.leafNorm_bound ht (D.frameSecond_smooth hf) e₁ H.second
  have h₁ : (1:ℝ≥0∞) ≤ 3/2 := one_le_three_halves
  have r₃ := ((((r₂ 0).add (r₂ 1) h₁).add (r₂ 2) h₁).add
    (((b₆.mul b₂ holder_two_six).scale hq₀).add (((b₅.mul b₇ holder_six_two).scale hq₀).add
      ((b₅.mul b₃ holder_six_two).scale (c := 2*√2) (by positivity)) h₁) h₁) h₁).bound
        (F := dK (D.leaf_riemannian ht) (Tensor.hessian Initial.basis
          (D.leaf_riemannian ht).toSmoothMetric fun x => D.n (t,x))) fun x => by
      rw [D.third_len hf ht x,abs_of_nonneg (arrayNorm_nonneg _)]
      have h := D.third_le hf (z := (t,x)) ⟨ht,mem_univ _⟩
      rwa [Fin.sum_univ_three] at h
  refine (add_le_ofReal (by positivity) (by positivity) r₁ r₃).trans (ENNReal.ofReal_le_ofReal ?_)
  have hm₂ : m^2 ≤ m := pow_le_of_le_one hm₀ hm two_ne_zero
  have hm₃ : m^3 ≤ m := pow_le_of_le_one hm₀ hm three_ne_zero
  have c₂ : a^2 ≤ A^2*m := by
    rw [ha',mul_pow]
    exact mul_le_mul_of_nonneg_left hm₂ (sq_nonneg A)
  have c₃ : a^3 ≤ A^3*m := by
    rw [ha',mul_pow]
    exact mul_le_mul_of_nonneg_left hm₃ (pow_nonneg hA₀ 3)
  have c₄ : hessianCost Kₗ * (18*a^2 + 17*a^3 + a) +
      3 * (hessianCost Kₗ * (18*a^2 + 17*a^3 + (a + 3/2*a^2))) ≤
        4 * hessianCost Kₗ * (A + 20*A^2 + 17*A^3) * m := by
    have h₂ : 4 * hessianCost Kₗ * (A + 20*A^2 + 17*A^3) * m =
        hessianCost Kₗ * (4 * (a + 20*(A^2*m) + 17*(A^3*m))) := by
      rw [ha']
      ring
    have h₃ : hessianCost Kₗ * (18*a^2 + 17*a^3 + a) +
        3 * (hessianCost Kₗ * (18*a^2 + 17*a^3 + (a + 3/2*a^2))) =
          hessianCost Kₗ * (18*a^2 + 17*a^3 + a + 3 * (18*a^2 + 17*a^3 + (a + 3/2*a^2))) := by
      ring
    rw [h₂,h₃]
    refine mul_le_mul_of_nonneg_left ?_ hH₀
    linarith only [c₂,c₃,sq_nonneg a]
  have c₅ : √2 * (a*a) + (√2 * (a*(a + 3/2*a^2)) + 2*√2*(a*a)) ≤ 6*a^2 + 9/4*a^3 := by
    have h₂ : √2 * (a*a) + (√2 * (a*(a + 3/2*a^2)) + 2*√2*(a*a)) =
        √2 * (4*a^2 + 3/2*a^3) := by ring
    rw [h₂]
    refine (mul_le_mul_of_nonneg_right hq (by positivity)).trans_eq (by ring)
  linarith only [c₂,c₃,c₄,c₅,pow_nonneg ha 3]

end Curvature.Optical.Lapse
