import Curvature.Optical.Lapse.Bounds.Lengths
import Curvature.Optical.Lapse.Leaf.Estimates
import Curvature.Strategy.Framed.Basic

/-!
# Derivative rules and lengths on a framed normal product

For `st:fd154-3:vacuum-budget` and the lapse estimates which follow it. The lengths of the
differential, the Hessian and the third derivatives of a slab function on a leaf are the array
norms of their entries in the adapted frame. The full connection arrays count every independent
lowered pair twice, so their lengths are `√2` times the lengths of the arrays of pairs.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse.Framed

open AngularGeometry.NormalSlab (slice_deriv)
open Bel (ChartPoint)
open Connection (lower sign sign_mul)
open DivCurl (arrayNorm arrayNorm_nonneg)
open Green.LogLapse (P dK)
open Harmonic (X)
open Strategy (Pair)

local notation "S" => 𝓘(ℝ,X)

variable {s : ℝ} (B : Framed s) {z : ChartPoint} {t : ℝ} {f h : ChartPoint → ℝ}

section Rules

variable (hf : ContDiffOn ℝ ∞ f (slab s)) (hh : ContDiffOn ℝ ∞ h (slab s)) (hz : z ∈ slab s)
include hz

theorem ds_congr (he : EqOn f h (slab s)) (i : Fin 3) : B.ds f i z = B.ds h i z := by
  rw [ds,ds,fderivWithin_congr he (he hz)]

include hf

theorem ds_const_mul (c : ℝ) (i : Fin 3) : B.ds (fun y => c * f y) i z = c * B.ds f i z :=
  DFunLike.congr_fun ((((hf.differentiableOn (by simp) z hz).hasFDerivWithinAt).const_mul
    c).fderivWithin (B.unique z hz)) _

theorem ds_neg (i : Fin 3) : B.ds (fun y => -f y) i z = -B.ds f i z :=
  DFunLike.congr_fun ((((hf.differentiableOn (by simp) z hz).hasFDerivWithinAt).neg
    ).fderivWithin (B.unique z hz)) _

include hh

theorem ds_add (i : Fin 3) : B.ds (fun y => f y + h y) i z = B.ds f i z + B.ds h i z :=
  DFunLike.congr_fun ((((hf.differentiableOn (by simp) z hz).hasFDerivWithinAt).add
    (hh.differentiableOn (by simp) z hz).hasFDerivWithinAt).fderivWithin (B.unique z hz)) _

theorem ds_sub (i : Fin 3) : B.ds (fun y => f y - h y) i z = B.ds f i z - B.ds h i z :=
  DFunLike.congr_fun ((((hf.differentiableOn (by simp) z hz).hasFDerivWithinAt).sub
    (hh.differentiableOn (by simp) z hz).hasFDerivWithinAt).fderivWithin (B.unique z hz)) _

theorem ds_mul (i : Fin 3) :
    B.ds (fun y => f y * h y) i z = B.ds f i z * h z + f z * B.ds h i z := by
  have h₁ := (((hf.differentiableOn (by simp) z hz).hasFDerivWithinAt).mul
    (hh.differentiableOn (by simp) z hz).hasFDerivWithinAt).fderivWithin (B.unique z hz)
  refine (DFunLike.congr_fun h₁ (B.e i.succ z)).trans ?_
  change f z * B.ds h i z + h z * B.ds f i z = _
  ring

end Rules

theorem ds_sum {ι : Type*} [Fintype ι] {F : ι → ChartPoint → ℝ}
    (hF : ∀ j, ContDiffOn ℝ ∞ (F j) (slab s)) (hz : z ∈ slab s) (i : Fin 3) :
    B.ds (fun y => ∑ j, F j y) i z = ∑ j, B.ds (F j) i z := by
  have h := (HasFDerivWithinAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
    ((hF j).differentiableOn (by simp) z hz).hasFDerivWithinAt).fderivWithin (B.unique z hz)
  refine (DFunLike.congr_fun h (B.e i.succ z)).trans ?_
  rw [sum_apply]
  rfl

section Lengths
variable (hf : ContDiffOn ℝ ∞ f (slab s)) (ht : t ∈ Icc 0 s) (x : X)

include hf in
/-- The length of the differential on a leaf. -/
theorem differential_len : (B.leaf_riemannian ht).differentialNorm (fun y => f (t,y)) x =
    len (B.ds f) (t,x) := by
  have hz : (t,x) ∈ slab s := ⟨ht,mem_univ _⟩
  have hd := slice_deriv (J := B.times) (E := X) (z := (t,x)) ht
    (hf.differentiableOn (by simp) _ hz)
  have h₀ := (B.leaf_riemannian ht).differentialNorm_nonneg (fun y => f (t,y)) x
  have h₁ := DivCurl.differentialNorm_sq (B.leaf_riemannian ht) (fun y => f (t,y)) (B.frameAt ht x)
  rw [← Real.sqrt_sq h₀,h₁,len,arrayNorm]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_)
  have h₂ : mfderiv S 𝓘(ℝ) (fun y : X => f (t,y)) x = fderiv ℝ (fun y : X => f (t,y)) x :=
    mfderiv_eq_fderiv
  refine (DFunLike.congr_fun h₂ _).trans ?_
  rw [hd.fderiv]
  exact congrArg (fderivWithin ℝ f (slab s) (t,x)) (B.product_time ht x i)

include hf in
/-- The length of the leaf Hessian. -/
theorem hessian_len : P (B.leaf_riemannian ht) (fun y => f (t,y)) x =
    arrayNorm fun p : Fin 3 × Fin 3 => B.entry (B.hess f) p.1 p.2 (t,x) := by
  letI := tangent_finite S x
  have h := DivCurl.tensorNorm_block (L := (B.leaf_riemannian ht).flat x)
    (fun i j => (B.frameAt ht x).property i j) (Tensor.hessian Initial.basis
      (B.leaf_riemannian ht).toSmoothMetric (fun y => f (t,y)) x)
  refine h.trans ((DivCurl.blockNorm_eq _).trans (congrArg arrayNorm (funext fun p => ?_)))
  exact (B.hessian_entries hf ht x p.1 p.2).trans (B.hess_entry hf ⟨ht,mem_univ _⟩ p.1 p.2).symm

include hf in
/-- The length of the covariant derivative of the leaf Hessian. -/
theorem third_len : dK (B.leaf_riemannian ht) (Tensor.hessian Initial.basis
      (B.leaf_riemannian ht).toSmoothMetric fun y => f (t,y)) x =
    arrayNorm fun p : Fin 3 × Fin 3 × Fin 3 =>
      B.dentry (B.entry (B.hess f)) p.1 p.2.1 p.2.2 (t,x) := by
  have h := DivCurl.tensorNorm_three (L := (B.leaf_riemannian ht).flat x)
    (fun i j => (B.frameAt ht x).property i j) (Tensor.covariantDerivative Initial.basis
      (B.leaf_riemannian ht).toSmoothMetric (Tensor.hessian Initial.basis
        (B.leaf_riemannian ht).toSmoothMetric fun y => f (t,y)) x)
  refine h.trans ?_
  rw [DivCurl.threeNorm,arrayNorm]
  simp only [Fintype.sum_prod_type]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) ?_)
  exact B.hessian_derivative hf ht x l i j

include ht in
/-- The metric of a leaf as a metric on the coordinate space. -/
theorem leaf_metric_on : Chart.IsMetricOn (B.leafMetric t) univ := by
  have h := (B.leaf_riemannian ht).toSmoothMetric.chart_metric
    (chart_mem_maximalAtlas («I» := S) (n := ∞) (0:X))
  have hc : Atlas.coefficients (chartAt X (0:X)) (B.leafMetric t) = B.leafMetric t :=
    funext fun y => AngularGeometry.NormalSlab.coefficients_self (B.leafMetric t) 0 y
  rw [hc] at h
  exact h

include hf in
/-- The entries of the leaf Hessian are symmetric. -/
theorem hess_symm (hz : z ∈ slab s) (l i : Fin 3) :
    B.entry (B.hess f) l i z = B.entry (B.hess f) i l z := by
  obtain ⟨t,x⟩ := z
  have ht : t ∈ Icc 0 s := hz.1
  have hs : ContDiffOn ℝ ∞ (fun y : X => f (t,y)) univ := (slice_smooth hf ht).contDiffOn
  have he (u v : X) : B.hess f (t,x) u v =
      Chart.scalarHessian (B.leafMetric t) (fun y => f (t,y)) x u v := by
    rw [Chart.scalarHessian,Chart.oneFormD_apply,B.slice_dx hf ht,
      (slice_deriv (J := B.times) (E := X) (z := (t,x)) ht
        ((B.dx_smooth hf).differentiableOn (by simp) _ hz)).fderiv]
    exact B.hess_apply f (t,x) u v
  rw [entry,entry,he,he]
  exact (B.leaf_metric_on ht).scalarHessian_symm hs (mem_univ x) _ _

/-- The length of `a = ∇log n`. -/
theorem log_len : (B.leaf_riemannian ht).differentialNorm (fun y => Real.log (B.n (t,y))) x =
    len B.aa (t,x) := by
  have hl : ContDiffOn ℝ ∞ (fun z => Real.log (B.n z)) (slab s) :=
    B.lapse_smooth.log fun z hz => (B.n_pos hz).ne'
  rw [B.differential_len hl ht x]
  exact congrArg arrayNorm (funext fun i => B.log_lapse ⟨ht,mem_univ _⟩ i)

include ht in
/-- The derivative along the unit normal in the normal coordinates. -/
theorem dT_lapse : B.dT B.n (t,x) =
    ReferenceLapse.NormalEquation.lapseRate B.product t x / B.n (t,x) := by
  have hz : (t,x) ∈ slab s := ⟨ht,mem_univ _⟩
  have hd := (B.lapse_smooth.differentiableOn (by simp) (t,x) hz).hasFDerivWithinAt
  have hc : HasDerivWithinAt (fun r : ℝ => (r,x)) ((1:ℝ),(0:X)) (Icc 0 s) t :=
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)).hasDerivWithinAt
  have hm : MapsTo (fun r : ℝ => (r,x)) (Icc 0 s) (slab s) := fun _ hr => ⟨hr,mem_univ _⟩
  have h := (hd.comp_hasDerivWithinAt t hc hm).derivWithin (uniqueDiffOn_Icc B.length t ht)
  have hT : B.T (t,x) = (B.n (t,x))⁻¹ • ((1:ℝ),(0:X)) := by
    rw [Prod.smul_mk,smul_eq_mul,mul_one,smul_zero]
    rfl
  rw [dT,hT,map_smul,smul_eq_mul,div_eq_inv_mul]
  exact congrArg ((B.n (t,x))⁻¹ * ·) h.symm

end Lengths

section Pairs

/-- The square sum of a skew array counts every independent pair twice. -/
theorem sum_pairs (F : Fin 4 → Fin 4 → ℝ) (hF : ∀ i j, F i j = -F j i) :
    ∑ p : Fin 4 × Fin 4, F p.1 p.2 ^ 2 = 2 * ∑ a : Pair, F a.val.1 a.val.2 ^ 2 := by
  have h₁ : ∑ a : Pair, F a.val.1 a.val.2 ^ 2 =
      ∑ p : Fin 4 × Fin 4, if p.1 < p.2 then F p.1 p.2 ^ 2 else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2)
      (fun p => by simp) fun p : Fin 4 × Fin 4 => F p.1 p.2 ^ 2).symm
  have h₀ (i : Fin 4) : F i i = 0 := by linarith only [hF i i]
  rw [h₁,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four,h₀]
  rw [hF 1 0,hF 2 0,hF 2 1,hF 3 0,hF 3 1,hF 3 2]
  simp only [Fin.isValue,neg_sq,Fin.reduceLT,lt_self_iff_false,if_true,if_false]
  ring

private theorem sqrt_double {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    (h : ∑ i, a i ^ 2 = 2 * ∑ i, b i ^ 2) : arrayNorm a = √2 * arrayNorm b := by
  rw [arrayNorm,h,Real.sqrt_mul zero_le_two]
  rfl

private theorem conn_square (μ α β : Fin 4) : B.conn μ α β z ^ 2 = B.A μ z α β ^ 2 := by
  change (sign α * B.A μ z α β) ^ 2 = _
  rw [mul_pow,sq (sign α),sign_mul,one_mul]

variable (hz : z ∈ slab s)
include hz

private theorem ds_conn (i : Fin 3) (μ α β : Fin 4) :
    B.ds (B.conn μ α β) i z = sign α * B.ds (fun y => B.A μ y α β) i z :=
  B.ds_const_mul (B.A_smooth μ α β) hz _ i

private theorem ds_conn_square (i : Fin 3) (μ α β : Fin 4) :
    B.ds (B.conn μ α β) i z ^ 2 = B.ds (fun y => B.A μ y α β) i z ^ 2 := by
  rw [B.ds_conn hz,mul_pow,sq (sign α),sign_mul,one_mul]

private theorem ds_conn_skew (i : Fin 3) (μ α β : Fin 4) :
    B.ds (B.conn μ α β) i z = -B.ds (B.conn μ β α) i z := by
  rw [← B.ds_neg (B.conn_smooth μ β α) hz]
  exact B.ds_congr hz (fun y hy => B.conn_skew hy μ α β) i

/-- The full spatial connection array has `√2` times the length of the array of pairs. -/
theorem spatial_len : len B.spatial z = √2 * len B.pairs z := by
  refine sqrt_double ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (sum_pairs (fun α β => B.conn i.succ α β z) (B.conn_skew hz i.succ))
  exact Finset.sum_congr rfl fun p _ => (B.conn_square i.succ p.1 p.2).symm

/-- The same relation for the temporal connection. -/
theorem temporal_len : len B.temporal z = √2 * len B.pairs₀ z := by
  refine sqrt_double ?_
  refine Eq.trans ?_ (sum_pairs (fun α β => B.conn 0 α β z) (B.conn_skew hz 0))
  exact Finset.sum_congr rfl fun p _ => (B.conn_square 0 p.1 p.2).symm

/-- The same relation for the frame derivatives of the spatial connection. -/
theorem d_spatial_len : len (B.d B.spatial) z = √2 * len (B.d B.pairs) z := by
  refine sqrt_double ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (sum_pairs (fun α β => B.ds (B.conn i.succ α β) l z)
    (B.ds_conn_skew hz l i.succ))
  exact Finset.sum_congr rfl fun p _ => (B.ds_conn_square hz l i.succ p.1 p.2).symm

/-- The same relation for the frame derivatives of the temporal connection. -/
theorem d_temporal_len : len (B.d B.temporal) z = √2 * len (B.d B.pairs₀) z := by
  refine sqrt_double ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine Eq.trans ?_ (sum_pairs (fun α β => B.ds (B.conn 0 α β) l z) (B.ds_conn_skew hz l 0))
  exact Finset.sum_congr rfl fun p _ => (B.ds_conn_square hz l 0 p.1 p.2).symm

omit hz in
/-- A pointwise factor between two arrays is a factor between their leaf norms. -/
theorem leafNorm_factor {ι κ : Type*} [Fintype ι] [Fintype κ] {U : ι → ChartPoint → ℝ}
    {V : κ → ChartPoint → ℝ} {c : ℝ} (hc : 0 ≤ c) (ht : t ∈ Icc 0 s) {p : ℝ≥0∞}
    (h : ∀ z ∈ slab s, len U z = c * len V z) :
    B.leafNorm t p U = ENNReal.ofReal c * B.leafNorm t p V := by
  have he : (fun x : X => len U (t,x)) = c • fun x : X => len V (t,x) :=
    funext fun x => h (t,x) ⟨ht,mem_univ _⟩
  rw [B.leafNorm_eq ht,B.leafNorm_eq ht,he,eLpNorm_const_smul,Real.enorm_eq_ofReal hc]

end Pairs

end Curvature.Optical.Lapse.Framed
