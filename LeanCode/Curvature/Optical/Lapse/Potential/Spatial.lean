import Curvature.LeafInverse.Sobolev
import Curvature.Optical.Lapse.Potential.Arrays
import Curvature.Strategy.NormalGraph.CollarArrays

/-!
# Spatial Hessians of the normalized potential

Lemma `st:fd154-4:spatial`. Each lowered entry of the potential is a smooth weak solution on the
closed leaf, hence a pointwise one, up to both caps. The second leaf Hessian estimate applies to
each of the eighteen entries with the source `curl A`, whose square sum is at most `2 |dA|²`.
The operator `Δ_g + a·d` adds one product, which Hölder's inequality bounds in `L³ × L⁶`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Matrix Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_reindex)
open Framed (len len_continuous len_nonneg slice_smooth)
open Green (covectorLength)
open Harmonic (X laplacian volumeMeasure)
open LeafHessian (hessianCost hessianCost_ge_one)
open LeafInverse (coords coords_differential coords_norms length_measurable mem_chart_iff
  pair_coords)
open LowReference (LeafPoisson inversePairing)
open MetricWeights (Comparable)
open Sobolev (classicalGradient)
open Strategy (Pair)
open Strategy.NormalGraph (metricArray_matrix)

local notation "S₃" => 𝓘(ℝ,X)

/-- A smooth solution in the homogeneous class solves the equation of the leaf pointwise. Its two
memberships hold for the volume of the leaf. -/
theorem leafPoisson_smooth {s t Λ : ℝ} {G : Framed s} {f u : X → ℝ} (ht : t ∈ Icc 0 s)
    (hΛ : 1 ≤ Λ) (hc : Comparable (G.leafMetric t) Λ) (hu : ContDiff ℝ ∞ u) (hf : Continuous f)
    (h : LeafPoisson G t f u) :
    (∀ x, -laplacian (G.leaf_riemannian ht) u x = f x) ∧
      MemLp u 6 (volumeMeasure (G.leaf_riemannian ht)) ∧
        MemLp (covectorLength (G.leafMetric t) (mvfderiv S₃ u)) 2
          (volumeMeasure (G.leaf_riemannian ht)) := by
  have hc' : Comparable (GlobalChart.metric (G.leafMetric t) cartesian) Λ := by
    rwa [cartesian_metric]
  have hs : ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ u := hu.contMDiff
  obtain ⟨h₆, W, hW, hm, hw⟩ := h
  have hd {φ : X → ℝ} (hφ : ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ φ) :
      coords cartesian (mvfderiv S₃ φ) = classicalGradient φ := coords_differential cartesian hφ
  have ha : W =ᵐ[volume] classicalGradient u := by
    have := hW.unique (LowReference.classical_gradient (hu.of_le (by simp)))
    rwa [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at this
  have hm' : MemLp (coords cartesian (mvfderiv S₃ u)) 2 volume := hd hs ▸ hm.ae_eq ha
  refine ⟨(LeafHessian.poisson_iff (G.leaf_riemannian ht) hs hf).mp fun φ hφ hk => ?_,
    (mem_chart_iff cartesian hΛ hc' (by norm_num)).mpr h₆,
    length_measurable cartesian (G.leaf_riemannian ht) hΛ hc' hm'.1,
    (coords_norms cartesian (G.leaf_riemannian ht) hΛ hc' _ one_le_two).2.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm'.2)⟩
  have h₁ := hw φ (contMDiff_iff_contDiff.mp hφ) hk
  rw [G.leaf_volume ht] at h₁
  refine Eq.trans ?_ h₁
  have hv : W =ᵐ[volumeMeasure (G.leaf_riemannian ht)] classicalGradient u := by
    rw [← G.leaf_volume ht]
    exact (withDensity_absolutelyContinuous _ _).ae_eq ha
  refine integral_congr_ae (hv.mono fun x hx => ?_)
  dsimp only
  rw [hx, ← hd hs, ← hd hφ]
  refine (pair_coords cartesian (G.leaf_riemannian ht) _ _ x).trans ?_
  rw [cartesian_metric, ← metricArray_matrix]
  simp only [inversePairing, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring

namespace PotentialData

variable {P : PotentialParameters} {S m : ℝ} (D : PotentialData P S m) {t : ℝ} (ht : t ∈ Icc 0 S)
include ht

/-- The equation `-Δ_g B = curl A` for all lowered entries, up to both caps. -/
theorem pointwise (x : X) (i : Fin 3) (α β : Fin 4) :
    -laplacian (D.leaf_riemannian ht) (fun y => D.B i (t,y) α β) x = D.loweredCurl i (t,x) α β :=
  (leafPoisson_smooth ht one_le_two (D.flux ht).1 (slice_smooth (D.smooth_B i α β) ht)
    (D.curl_continuous ht i α β) (D.poisson ht i α β)).1 x

/-- The second leaf Hessian estimate for one smooth solution. -/
theorem entry_bound {u f : ChartPoint → ℝ} (hu : ContDiffOn ℝ ∞ u (slab S))
    (hf : Continuous fun x : X => f (t,x))
    (hp : LeafPoisson D.toFramed t (fun x => f (t,x)) fun x => u (t,x))
    (hm : eLpNorm (fun x => f (t,x)) 2 (volumeMeasure (D.leaf_riemannian ht)) < ⊤) :
    D.leafNorm t 6 (D.ds u) + D.leafNorm t 2 (D.frameSecond u) + D.leafNorm t 2 (D.hessArray u) ≤
      ENNReal.ofReal (hessianCost P.K) *
        eLpNorm (fun x => f (t,x)) 2 (volumeMeasure (D.leaf_riemannian ht)) := by
  have hs : ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ fun x : X => u (t,x) := (slice_smooth hu ht).contMDiff
  obtain ⟨h₁, -, h₂⟩ := leafPoisson_smooth ht one_le_two (D.flux ht).1 (slice_smooth hu ht) hf hp
  have h₃ : eLpNorm (laplacian (D.leaf_riemannian ht) fun x => u (t,x)) 2
      (volumeMeasure (D.leaf_riemannian ht)) =
        eLpNorm (fun x => f (t,x)) 2 (volumeMeasure (D.leaf_riemannian ht)) := by
    rw [← eLpNorm_neg]
    exact congrArg (eLpNorm · 2 _) (funext h₁)
  have h := (LeafHessian.hessian_estimates cartesian (D.leafBasis ht) (D.leaf_riemannian ht)
    P.tolerances (D.charts ht) hs).2.1 h₂
      ⟨LeafHessian.laplacian_measurable (D.leaf_riemannian ht) hs, h₃.trans_lt hm⟩
  rw [h₃, LeafHessian.length_differential (D.leaf_riemannian ht)] at h
  rw [D.leafNorm_eq ht, D.leafNorm_eq ht, D.leafNorm_eq ht, add_assoc, add_comm]
  refine le_trans (le_of_eq ?_) h
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact congrArg (eLpNorm · 2 _) (funext fun x => (D.leafBasis_second ht hu x).symm)
  · exact congrArg (eLpNorm · 2 _) (funext fun x => (D.hessian_len hu ht x).symm)
  · exact congrArg (eLpNorm · 6 _) (funext fun x => (D.differential_len hu ht x).symm)

/-- The `L²` norm of the curl is at most `√2 ‖dA‖₂`. -/
theorem curl_norm {p : ℝ≥0∞} : D.leafNorm t p (curlArray (D.d D.pairs)) ≤
    ENNReal.ofReal √2 * D.leafNorm t p (D.d D.pairs) :=
  D.leafNorm_mono_len ht fun z _ => curlArray_len _ z

/-- The spatial norms of the potential in terms of `‖dA‖₂`. -/
theorem spatial_norms (hd : D.leafNorm t 2 (D.d D.pairs) < ⊤) :
    D.leafNorm t 6 (D.d D.potentials) + D.leafNorm t 2 (D.d (D.d D.potentials)) +
        D.leafNorm t 2 (D.hessians D.potentials) ≤
      ENNReal.ofReal (Fintype.card (Fin 3 × Pair) * (hessianCost P.K * √2)) *
        D.leafNorm t 2 (D.d D.pairs) := by
  have hU := D.potentials_smooth
  have hK : 0 ≤ hessianCost P.K :=
    zero_le_one.trans (hessianCost_ge_one (zero_le_one.trans P.one_le_K))
  have h (a : Fin 3 × Pair) : D.leafNorm t 6 (D.ds (D.potentials a)) +
      D.leafNorm t 2 (D.frameSecond (D.potentials a)) +
        D.leafNorm t 2 (D.hessArray (D.potentials a)) ≤
          ENNReal.ofReal (hessianCost P.K * √2) * D.leafNorm t 2 (D.d D.pairs) := by
    have hf : eLpNorm (fun x => curlArray (D.d D.pairs) a (t,x)) 2
        (volumeMeasure (D.leaf_riemannian ht)) ≤
          ENNReal.ofReal √2 * D.leafNorm t 2 (D.d D.pairs) := by
      refine le_trans ?_ (D.curl_norm ht)
      rw [D.leafNorm_eq ht]
      refine eLpNorm_mono fun x => ?_
      rw [Real.norm_of_nonneg (len_nonneg _ _)]
      exact Strategy.entry_le_norm (fun a => curlArray (D.d D.pairs) a (t,x)) a
    refine (D.entry_bound ht (hU a) (D.curl_continuous ht a.1 _ _) (D.poisson ht a.1 _ _)
      (hf.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hd))).trans ?_
    rw [ENNReal.ofReal_mul hK, mul_assoc]
    exact mul_le_mul_right hf _
  have h₁ : D.leafNorm t 6 (D.d D.potentials) ≤ ∑ a, D.leafNorm t 6 (D.ds (D.potentials a)) :=
    D.leafNorm_partial_le (D.d_smooth hU) ht (by norm_num)
  have h₂ : D.leafNorm t 2 (D.d (D.d D.potentials)) ≤
      ∑ a, D.leafNorm t 2 (D.frameSecond (D.potentials a)) := by
    refine le_trans (le_of_eq ?_) (D.leafNorm_partial_le (κ := Fin 3 × Pair)
      (V := fun q : (Fin 3 × Fin 3) × Fin 3 × Pair => D.frameSecond (D.potentials q.2) q.1)
        (fun q => D.frameSecond_smooth (hU q.2) q.1) ht one_le_two)
    rw [D.leafNorm_eq ht, D.leafNorm_eq ht]
    exact congrArg (eLpNorm · 2 _) (funext fun x => (arrayNorm_reindex
      (Equiv.prodAssoc (Fin 3) (Fin 3) (Fin 3 × Pair))
        fun q => D.d (D.d D.potentials) q (t,x)).symm)
  have h₃ : D.leafNorm t 2 (D.hessians D.potentials) ≤
      ∑ a, D.leafNorm t 2 (D.hessArray (D.potentials a)) :=
    D.leafNorm_partial_le (D.hessians_smooth hU) ht one_le_two
  refine (add_le_add (add_le_add h₁ h₂) h₃).trans ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum fun a _ => h a).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, mul_assoc]

omit ht in
/-- The operator `Δ_g + a·d` on the potential is the negative curl with one product. -/
theorem spatialWave_potentials {z : ChartPoint} (hz : z ∈ slab S) (a : Fin 3 × Pair) :
    D.spatialWave (D.potentials a) z = -curlArray (D.d D.pairs) a z +
      ∑ j, D.d D.potentials (j,a) z * D.aa j z := by
  have h := D.pointwise hz.1 z.2 a.1 a.2.val.1 a.2.val.2
  rw [Framed.spatialWave, ← D.lap_leaf (D.potentials_smooth a) hz.1, curlArray_pairs, ← h, neg_neg]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [show D.a j z = D.aa j z from D.log_lapse hz j, mul_comm]
  rfl

omit ht in
theorem spatialWave_len {z : ChartPoint} (hz : z ∈ slab S) :
    len (fun a => D.spatialWave (D.potentials a)) z ≤ len (curlArray (D.d D.pairs)) z +
      len (D.d D.potentials) z * (2 * len (D.ds D.n) z) := by
  have h₁ : len (fun a => D.spatialWave (D.potentials a)) z ≤
      arrayNorm (fun a => -curlArray (D.d D.pairs) a z) +
        arrayNorm fun a => ∑ j, D.d D.potentials (j,a) z * D.aa j z := by
    refine le_trans (le_of_eq ?_) (DivCurl.arrayNorm_add _ _)
    exact congrArg arrayNorm (funext fun a => D.spatialWave_potentials hz a)
  have h₂ := arrayNorm_vector (fun q : (Fin 3 × Pair) × Fin 3 => D.d D.potentials (q.2,q.1) z)
    fun j => D.aa j z
  have h₃ : arrayNorm (fun q : (Fin 3 × Pair) × Fin 3 => D.d D.potentials (q.2,q.1) z) =
      len (D.d D.potentials) z :=
    arrayNorm_reindex (Equiv.prodComm (Fin 3 × Pair) (Fin 3)) fun q => D.d D.potentials q z
  rw [arrayNorm_neg] at h₁
  rw [h₃] at h₂
  exact h₁.trans (add_le_add le_rfl (h₂.trans (mul_le_mul_of_nonneg_left
    (D.aa_le hz (D.lapse z hz).1) (len_nonneg _ _))))

end PotentialData

/-- **Lemma** `st:fd154-4:spatial`. The potential of a datum of size `m ≤ 1` satisfies
`-Δ_g B = curl A` pointwise up to both caps. On every leaf its spatial norms are at most
`C ‖dA‖₂`, and `Δ_g B + ∑ a_j e_j B` with `a = d log n` has `L²` norm at most `C m`. The constant
depends only on the fixed parameters of the datum. -/
theorem spatial_hessian (P : PotentialParameters) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {S m : ℝ} (D : PotentialData P S m), m ≤ 1 →
      (∀ (t : ℝ) (ht : t ∈ Icc 0 S) (x : X) (i : Fin 3) (α β : Fin 4),
        -laplacian (D.leaf_riemannian ht) (fun y => D.B i (t,y) α β) x =
          D.loweredCurl i (t,x) α β) ∧
      ∀ t ∈ Icc 0 S,
        D.leafNorm t 6 (D.d D.potentials) + D.leafNorm t 2 (D.d (D.d D.potentials)) +
            D.leafNorm t 2 (D.hessians D.potentials) ≤
          ENNReal.ofReal C * D.leafNorm t 2 (D.d D.pairs) ∧
        D.leafNorm t 2 (fun a => D.spatialWave (D.potentials a)) ≤ ENNReal.ofReal (C*m) := by
  obtain ⟨C₀, h₀, hC⟩ := coefficient_bounds P
  have hH := hessianCost_ge_one (zero_le_one.trans P.one_le_K)
  set C₁ : ℝ := Fintype.card (Fin 3 × Pair) * (hessianCost P.K * √2) with hC₁
  have hq : 1 ≤ √2 := Real.one_le_sqrt.mpr one_le_two
  haveI : Nonempty (Fin 3 × Pair) := ⟨(0,⟨(0,1),by decide⟩)⟩
  have h₁ : 1 ≤ C₁ := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr Fintype.card_pos)
    (one_le_mul_of_one_le_of_one_le hH hq)
  have hc₀ : 0 ≤ C₀ := zero_le_one.trans h₀
  have hc₁ : 0 ≤ C₁ := zero_le_one.trans h₁
  refine ⟨C₁ + (√2*C₀ + 2*C₁*C₀^2), le_add_of_le_of_nonneg h₁ (by positivity),
    fun {S m} D hm => ⟨fun t ht x i α β => D.pointwise ht x i α β, fun t ht => ?_⟩⟩
  have hm₀ := D.size.le
  have ha : 0 ≤ C₀*m := mul_nonneg hc₀ hm₀
  have h := hC D hm t ht 2 ⟨le_rfl, by norm_num⟩
  obtain ⟨h, k₅⟩ := split_le h
  obtain ⟨h, -⟩ := split_le h
  obtain ⟨h, -⟩ := split_le h
  obtain ⟨h, -⟩ := split_le h
  obtain ⟨-, k₁⟩ := split_le h
  have hn := D.spatial_norms ht (k₁.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hn.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (le_add_of_nonneg_right (by positivity))) _), ?_⟩
  have hU := D.potentials_smooth
  have hd := D.d_smooth D.pairs_smooth
  have b₁ := D.leafNorm_bound ht (curlArray_smooth hd) (a := √2*(C₀*m)) (by positivity)
    ((D.curl_norm ht).trans (by
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      exact mul_le_mul_right k₁ _))
  have b₂ := (D.leafNorm_bound ht (D.ds_smooth D.lapse_smooth) ha k₅).scale zero_le_two
  have b₃ := D.leafNorm_bound ht (D.d_smooth hU) (p := 6) (a := C₁*(C₀*m)) (by positivity)
    (((le_self_add.trans le_self_add).trans hn).trans (by
      rw [ENNReal.ofReal_mul hc₁]
      exact mul_le_mul_right k₁ _))
  rw [D.leafNorm_eq ht]
  refine ((b₁.add (b₃.mul b₂ holder_six_three) one_le_two).bound fun x => ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · rw [abs_of_nonneg (len_nonneg _ _)]
    exact D.spatialWave_len ⟨ht, mem_univ x⟩
  · have hm₂ : m^2 ≤ m := pow_le_of_le_one hm₀ hm two_ne_zero
    have e₁ : 2*C₁*C₀^2*m^2 ≤ 2*C₁*C₀^2*m := mul_le_mul_of_nonneg_left hm₂ (by positivity)
    have e₂ : 0 ≤ C₁*m := mul_nonneg hc₁ hm₀
    nlinarith only [e₁, e₂]

end Curvature.Optical.Lapse
