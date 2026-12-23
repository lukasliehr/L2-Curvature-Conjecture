import Curvature.Strategy.Framed.Estimates.Rules
import Curvature.Strategy.Provisional.Inputs

/-!
# The full lapse arrays from the bootstrap

For `st:fd152-2:flux`. The sum in `st:fm109-2:lapse-data` contains the arrays of all connection
entries, and (B3) and (B4) contain the arrays of the lowered entries with `α < β`. The lowered
entries are skew, also after any entrywise derivative, so every square sum is twice the sum over
the pairs. After dropping the time derivatives in (B3) and `‖A₀‖_{L²L^∞}` in (B4), the full sum is
at most `(1 + 2√2)m`.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal NNReal
noncomputable section

namespace Curvature.Optical.Lapse.Framed

open Bel (ChartPoint)
open Connection (sign sign_mul)
open DivCurl (arrayNorm)
open Strategy (Pair)

variable {s : ℝ} (B : Framed s) {z : ChartPoint}

/-- The array `U` consists of the entries `F` with the first index raised, and `F` is skew. -/
structure Lowered (s : ℝ) (U : Fin 4 × Fin 4 → ChartPoint → ℝ)
    (F : Fin 4 → Fin 4 → ChartPoint → ℝ) : Prop where
  smooth : ∀ α β, ContDiffOn ℝ ∞ (F α β) (slab s)
  skew : ∀ z ∈ slab s, ∀ α β, F α β z = -F β α z
  eq : ∀ z ∈ slab s, ∀ a, U a z = sign a.1 * F a.1 a.2 z

namespace Lowered

variable {U : Fin 4 × Fin 4 → ChartPoint → ℝ} {F : Fin 4 → Fin 4 → ChartPoint → ℝ}
    (h : Lowered s U F)
include h

/-- Entrywise derivatives along a smooth field preserve the relation. -/
theorem deriv (B : Framed s) {Y : ChartPoint → ChartPoint} (hY : ContDiffOn ℝ ∞ Y (slab s)) :
    Lowered s (fun a z => fderivWithin ℝ (U a) (slab s) z (Y z))
      (fun α β z => fderivWithin ℝ (F α β) (slab s) z (Y z)) where
  smooth α β := ((h.smooth α β).fderivWithin B.unique (by simp)).clm_apply hY
  skew z hz α β := by
    have hd := ((h.smooth β α).differentiableOn (by simp) z hz).hasFDerivWithinAt
    have he : fderivWithin ℝ (F α β) (slab s) z = -fderivWithin ℝ (F β α) (slab s) z :=
      (fderivWithin_congr (fun y hy => h.skew y hy α β) (h.skew z hz α β)).trans
        (hd.neg.fderivWithin (B.unique z hz))
    exact DFunLike.congr_fun he (Y z)
  eq z hz a := by
    have hd := ((h.smooth a.1 a.2).differentiableOn (by simp) z hz).hasFDerivWithinAt
    have he : fderivWithin ℝ (U a) (slab s) z =
        sign a.1 • fderivWithin ℝ (F a.1 a.2) (slab s) z :=
      (fderivWithin_congr (fun y hy => h.eq y hy a) (h.eq z hz a)).trans
        ((hd.const_mul _).fderivWithin (B.unique z hz))
    exact DFunLike.congr_fun he (Y z)

/-- The square sum counts every independent pair twice. -/
theorem sum (hz : z ∈ slab s) :
    ∑ a, U a z ^ 2 = 2 * ∑ a : Pair, F a.val.1 a.val.2 z ^ 2 := by
  refine Eq.trans ?_ (sum_pairs (fun α β => F α β z) (h.skew z hz))
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h.eq z hz,mul_pow,sq (sign a.1),sign_mul,one_mul]

end Lowered

private theorem sqrt_two {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    (h : ∑ i, a i ^ 2 = 2 * ∑ i, b i ^ 2) : arrayNorm a = √2 * arrayNorm b := by
  rw [arrayNorm,h,Real.sqrt_mul zero_le_two]
  rfl

/-- The temporal connection and its lowered entries. -/
theorem lowered_temporal : Lowered s B.temporal (B.conn 0) where
  smooth := B.conn_smooth 0
  skew _ hz := B.conn_skew hz 0
  eq z _ a := by
    change _ = sign a.1 * (sign a.1 * B.A 0 z a.1 a.2)
    rw [← mul_assoc,sign_mul,one_mul]
    rfl

/-- The ordered second frame derivatives of the full temporal connection. -/
theorem second_temporal_len (hz : z ∈ slab s) :
    len (B.d (B.d B.temporal)) z = √2 * len (B.d (B.d B.pairs₀)) z := by
  refine sqrt_two ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact ((B.lowered_temporal.deriv B (B.e_smooth i.succ)).deriv B (B.e_smooth l.succ)).sum hz

/-- The normal derivative of the full temporal connection. -/
theorem time_temporal_len (hz : z ∈ slab s) :
    len (B.dt B.temporal) z = √2 * len (B.dt B.pairs₀) z :=
  sqrt_two ((B.lowered_temporal.deriv B B.T_smooth).sum hz)

/-- The frame derivatives of the normal derivative of the full temporal connection. -/
theorem d_time_temporal_len (hz : z ∈ slab s) :
    len (B.d (B.dt B.temporal)) z = √2 * len (B.d (B.dt B.pairs₀)) z := by
  refine sqrt_two ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact ((B.lowered_temporal.deriv B B.T_smooth).deriv B (B.e_smooth l.succ)).sum hz

/-- A pointwise factor on the slab is a factor between mixed norms. -/
theorem mixed_factor {ι κ : Type*} [Fintype ι] [Fintype κ] {U : ι → ChartPoint → ℝ}
    {W : κ → ChartPoint → ℝ} {c : ℝ} (hc : 0 ≤ c) {q p : ℝ≥0∞}
    (h : ∀ z ∈ slab s, len U z = c * len W z) :
    B.mixed q p U ≤ ENNReal.ofReal c * B.mixed q p W := by
  refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := c.toNNReal) ?_ q
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (B.leafNorm_factor hc ht h).le

/-- The size of the full arrays in terms of the arrays of the lowered pairs. -/
theorem size_pairs : B.size ≤ B.mixed ⊤ 2 B.R +
    ENNReal.ofReal √2 * (B.mixed ⊤ 2 B.pairs + B.mixed ⊤ 2 (B.d B.pairs)) +
    ENNReal.ofReal √2 * (B.mixed ⊤ 4 B.pairs₀ + B.mixed ⊤ 2 (B.d B.pairs₀) +
      B.mixed ⊤ 3 (B.d B.pairs₀) + B.mixed ⊤ (3/2) (B.d (B.d B.pairs₀)) +
      B.mixed 2 (42/13) (B.dt B.pairs₀) + B.mixed 2 (14/9) (B.d (B.dt B.pairs₀))) := by
  have h0 := Real.sqrt_nonneg 2
  have h₁ := B.mixed_factor (q := ⊤) (p := 2) h0 fun z hz => B.spatial_len hz
  have h₂ := B.mixed_factor (q := ⊤) (p := 2) h0 fun z hz => B.d_spatial_len hz
  have h₃ := B.mixed_factor (q := ⊤) (p := 4) h0 fun z hz => B.temporal_len hz
  have h₄ := B.mixed_factor (q := ⊤) (p := 2) h0 fun z hz => B.d_temporal_len hz
  have h₅ := B.mixed_factor (q := ⊤) (p := 3) h0 fun z hz => B.d_temporal_len hz
  have h₆ := B.mixed_factor (q := ⊤) (p := 3/2) h0 fun z hz => B.second_temporal_len hz
  have h₇ := B.mixed_factor (q := 2) (p := 42/13) h0 fun z hz => B.time_temporal_len hz
  have h₈ := B.mixed_factor (q := 2) (p := 14/9) h0 fun z hz => B.d_time_temporal_len hz
  rw [Fields.size]
  simp only [mul_add,← add_assoc]
  gcongr

end Curvature.Optical.Lapse.Framed

namespace Curvature.Strategy.Provisional

open Initial.Annulus (CutoffInput Parameters)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {S d m : ℝ}

/-- The full lapse arrays under the bootstrap bounds. -/
theorem Geometry.Bounds.size {G : Geometry S d} (h : G.Bounds m) (hm : 0 ≤ m) :
    G.toFramed.size ≤ ENNReal.ofReal ((1 + 2 * √2) * m) := by
  have h0 := Real.sqrt_nonneg 2
  have hd : G.mixed ⊤ 2 (G.d G.pairs) ≤ G.mixed ⊤ 2 (G.full G.pairs) := by
    refine eLpNorm_mono_enorm fun t => eLpNorm_mono_real fun x => ?_
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fin.sum_univ_succ (n := 3)]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h₃ := (add_le_add_right hd (G.mixed ⊤ 2 G.pairs)).trans h.b3
  have h₄ : G.mixed ⊤ 4 G.pairs₀ + G.mixed ⊤ 2 (G.d G.pairs₀) + G.mixed ⊤ 3 (G.d G.pairs₀) +
      G.mixed ⊤ (3/2) (G.d (G.d G.pairs₀)) + G.mixed 2 (42/13) (G.dt G.pairs₀) +
      G.mixed 2 (14/9) (G.d (G.dt G.pairs₀)) ≤ ENNReal.ofReal m := by
    refine le_trans ?_ h.b4
    exact add_le_add (add_le_add (add_le_add (add_le_add le_self_add le_rfl) le_rfl) le_rfl) le_rfl
  calc G.toFramed.size
      ≤ ENNReal.ofReal m + ENNReal.ofReal √2 * ENNReal.ofReal m +
          ENNReal.ofReal √2 * ENNReal.ofReal m :=
        G.toFramed.size_pairs.trans (by gcongr; exact h.b1)
    _ = ENNReal.ofReal ((1 + 2 * √2) * m) := by
        rw [← ENNReal.ofReal_mul h0,← ENNReal.ofReal_add hm (mul_nonneg h0 hm),
          ← ENNReal.ofReal_add (add_nonneg hm (mul_nonneg h0 hm)) (mul_nonneg h0 hm)]
        congr 1
        ring

variable {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {z : Sizes}

/-- **Lemma** `st:fd152-2:flux`, second part. The sum in `st:fm109-2:lapse-data` for the full frame
arrays of prefix inputs is at most `(1 + 2√2)m`. -/
theorem Inputs.lapse_arrays (I : Inputs P D hs S d z) :
    I.toFramed.size ≤ ENNReal.ofReal ((1 + 2 * √2) * z.m) := I.bounds.size z.m_mem.1.le

end Curvature.Strategy.Provisional
