import Curvature.Measure.Divergence.Parts
import Curvature.ProductSlab.Atoms.Data

/-!
# Commutators and divergences of the slice frame

For `st:fd163-1:null-divergence`. The slices are boundaryless, their connection is symmetric, and
the frame is orthonormal. Hence `[e_i,e_j] = ∑_r ((A_i)_{rj} - (A_j)_{ri}) e_r` and
`div e_i = ∑_r (A_r)_{ri}`. The integral of `e_iF + F div e_i` over a slice vanishes for functions F
of class `C¹` with compact support, since the density times this term is a Euclidean divergence.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space)
open Chart (Form christoffel traceL traceL_eq_sum trace_smul_deriv)
open Restart.Completed (density leafVolume)
open Wave (Point)
open Wave.Normal

/-- The divergence formula for the leaf volume of a metric on ℝ³, for one field Y with divergence δ
and real functions with compact support. -/
theorem integral_leaf_divergence {G : Space → Form Space} (hG : Chart.IsMetricOn G univ)
    {Y : Space → Space} (hY : ContDiff ℝ ∞ Y) {δ : Space → ℝ}
    (hδ : ∀ x, traceL (fderiv ℝ Y x + christoffel G x (Y x)) = δ x) {f : Space → ℝ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∫ x, (fderiv ℝ f x (Y x) + δ x • f x) ∂leafVolume G = 0 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let m : Space → ℝ := fun x => metricDensity b (G x)
  have hρ : ContDiff ℝ ∞ m := contDiffOn_univ.mp (hG.density_smooth b)
  have h₀ (x : Space) : 0 < m x := metricDensity_pos b (hG.invertible x (mem_univ x))
  have hY₁ : ContDiff ℝ 1 Y := hY.of_le (by simp)
  have hZ : ContDiff ℝ 1 fun x => m x • f x • Y x := (hρ.of_le (by simp)).smul (hf.smul hY₁)
  have hz : ∫ x, traceL (fderiv ℝ (fun x => m x • f x • Y x) x) = 0 := by
    have h := integral_trace_compact b isOpen_univ hc (subset_univ _) hZ.contDiffOn fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx.2,zero_smul,smul_zero]
    rwa [Measure.restrict_univ] at h
  have h (x : Space) : (ENNReal.ofReal (m x)).toReal • (fderiv ℝ f x (Y x) + δ x • f x) =
      traceL (fderiv ℝ (fun x => m x • f x • Y x) x) := by
    have hd : DifferentiableAt ℝ f x := hf.differentiable one_ne_zero x
    have he : DifferentiableAt ℝ Y x := hY₁.differentiable one_ne_zero x
    refine Eq.trans ?_ (hG.divergence_density (mem_univ x) b (hd.smul he))
    have h₃ : traceL (fderiv ℝ (fun y => f y • Y y) x + christoffel G x (f x • Y x)) =
        fderiv ℝ f x (Y x) + δ x * f x := by
      rw [← hδ x,map_add,map_add,trace_smul_deriv hd he,map_smul (christoffel G x),map_smul traceL,
        smul_eq_mul]
      ring
    rw [ENNReal.toReal_ofReal (h₀ x).le,smul_eq_mul,smul_eq_mul,mul_comm]
    exact congrArg (· * m x) h₃.symm
  change ∫ x, _ ∂(volume.withDensity fun x => ENNReal.ofReal (m x)) = 0
  rw [integral_withDensity_eq_integral_toReal_smul hρ.continuous.measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact (integral_congr_ae (.of_forall h)).trans hz

namespace Product

variable {S : ℝ} (P : Product S)

/-- The divergence of the slice field `e_i`, that is `∑_r (A_r)_{ri}`. -/
def frameDiv (i : Fin 3) (p : Point 3) : ℝ := ∑ r, P.connection r r i p

/-- The derivative along the commutator, `[e_i,e_j]v = ∑_r ((A_i)_{rj} - (A_j)_{ri}) e_rv`. -/
def commutator (i j : Fin 3) (v : Point 3 → ℂ) (p : Point 3) : ℂ :=
  ∑ r, (P.connection i r j p - P.connection j r i p) • P.d r v p

section Pointwise

variable {p : Point 3} (hp : p ∈ strip 0 S)
include hp

theorem coord_frame {b : Module.Basis (Fin 3) ℝ Space} (hb : ∀ i, b i = P.e i p) (w : Space)
    (r : Fin 3) : b.repr w r = P.leaf p w (P.e r p) := by
  have h' (j : Fin 3) : P.leaf p (P.e j p) (P.e r p) = if j = r then 1 else 0 :=
    P.orthonormal hp j r
  conv_rhs => rw [← b.sum_repr w]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,hb,h',mul_ite,mul_one,
    mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem expand_frame (w : Space) : ∑ r, P.leaf p w (P.e r p) • P.e r p = w := by
  obtain ⟨b,hb,-⟩ := P.exists_basis hp
  refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) (b.sum_repr w)
  rw [P.coord_frame hp hb,hb]

theorem covariant_sub (i j : Fin 3) :
    P.covariant i j p - P.covariant j i p = P.d i (P.e j) p - P.d j (P.e i) p := by
  rw [covariant,covariant,(P.slice_metric hp.1).toIsMetricOn.christoffel_symm (mem_univ p.2)
    (P.e i p) (P.e j p),add_sub_add_right_eq_sub]

/-- The trace of `∇e_i` in the orthonormal frame. -/
theorem trace_frame (i : Fin 3) :
    traceL (fderiv ℝ (fun y => P.e i (p.1,y)) p.2 +
      christoffel (fun y => P.leaf (p.1,y)) p.2 (P.e i p)) = P.frameDiv i p := by
  obtain ⟨b,hb,-⟩ := P.exists_basis hp
  rw [traceL_eq_sum _ b]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [P.coord_frame hp hb,hb,_root_.add_apply,
    (P.slice_metric hp.1).toIsMetricOn.christoffel_symm (mem_univ p.2) (P.e i p) (P.e r p)]
  rfl

/-- The commutator of two frame derivatives on smooth functions. -/
theorem commutator_eq {v : Point 3 → ℂ} (hv : ContDiffOn ℝ ∞ v (strip 0 S)) (i j : Fin 3) :
    P.d i (P.d j v) p = P.d j (P.d i v) p + P.commutator i j v p := by
  let w : Space → ℂ := fun y => v (p.1,y)
  have hw : ContDiff ℝ ∞ w := slice_smooth hv hp.1
  have hd : Differentiable ℝ (fderiv ℝ w) :=
    (hw.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have h (k l : Fin 3) : P.d k (P.d l v) p =
      fderiv ℝ (fderiv ℝ w) p.2 (P.e k p) (P.e l p) + fderiv ℝ w p.2 (P.d k (P.e l) p) := by
    have h₁ := (hd p.2).hasFDerivAt.clm_apply
      (slice_differentiable (P.smooth_e l) hp).hasFDerivAt
    have h₂ := congrArg (fun T : Space →L[ℝ] ℂ => T (P.e k p)) h₁.fderiv
    refine Eq.trans h₂ ?_
    rw [_root_.add_apply,add_comm]
    rfl
  have hs : fderiv ℝ (fderiv ℝ w) p.2 (P.e i p) (P.e j p) =
      fderiv ℝ (fderiv ℝ w) p.2 (P.e j p) (P.e i p) :=
    (hw.contDiffAt.isSymmSndFDerivAt
      (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).eq _ _
  rw [h i j,h j i,hs,add_assoc]
  congr 1
  rw [← sub_eq_iff_eq_add',← map_sub,← P.covariant_sub hp]
  conv_lhs => rw [← P.expand_frame hp (P.covariant i j p - P.covariant j i p)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul,map_sub,_root_.sub_apply]
  rfl

end Pointwise

section Parts

variable {t : ℝ} (ht : t ∈ Icc 0 S) (i : Fin 3)
include ht

theorem integral_frame_real {f : Space → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∫ x, (fderiv ℝ f x (P.e i (t,x)) + P.frameDiv i (t,x) • f x) ∂P.μ t = 0 :=
  integral_leaf_divergence (P.slice_metric ht).toIsMetricOn (slice_smooth (P.smooth_e i) ht)
    (fun x => P.trace_frame (p := ((t,x) : Point 3)) ⟨ht,mem_univ x⟩ i) hf hc

/-- The divergence formula on a slice for functions with compact support. -/
theorem integral_frame {F : Space → ℂ} (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    ∫ x, (fderiv ℝ F x (P.e i (t,x)) + P.frameDiv i (t,x) • F x) ∂P.μ t = 0 := by
  by_cases hi : Integrable (fun x => fderiv ℝ F x (P.e i (t,x)) + P.frameDiv i (t,x) • F x) (P.μ t)
  swap
  · exact integral_undef hi
  have h (L : ℂ →L[ℝ] ℝ) :
      L (∫ x, (fderiv ℝ F x (P.e i (t,x)) + P.frameDiv i (t,x) • F x) ∂P.μ t) = 0 := by
    rw [← L.integral_comp_comm hi]
    refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_))
      (P.integral_frame_real ht i (L.contDiff.comp hF) (hc.comp_left (g := L) L.map_zero))
    have hd : fderiv ℝ (L ∘ F) x = L.comp (fderiv ℝ F x) :=
      (L.hasFDerivAt.comp x ((hF.differentiable one_ne_zero) x).hasFDerivAt).fderiv
    change L (_ + _) = fderiv ℝ (L ∘ F) x (P.e i (t,x)) + _ • L (F x)
    rw [hd,map_add,map_smul]
    rfl
  exact Complex.ext (h Complex.reCLM) (h Complex.imCLM)

end Parts

end Product

section Bounds

theorem sum_three_le {c : Fin 3 → ℝ} {M : ℝ} (j : Fin 3) (h₀ : c j = 0) (h : ∀ r, |c r| ≤ M) :
    ∑ r, |c r| ≤ 2 * M := by
  rw [Fin.sum_univ_three]
  have h₁ := h 0
  have h₂ := h 1
  have h₃ := h 2
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  all_goals rw [h₀,abs_zero]; linarith

variable {S : ℝ} {P : Product S} {A : Point 3 → Entries} (hA : P.Connection A)

theorem Product.connection_diag {p : Point 3} (hp : p ∈ strip 0 S) (i j : Fin 3) :
    P.connection i j j p = 0 := by
  have h := P.connection_skew hp i j j
  linarith

include hA

theorem Product.Connection.continuous (i r j : Fin 3) :
    ContinuousOn (P.connection i r j) (strip 0 S) := by
  have h {r j : Fin 3} (hj : r < j) : ContinuousOn (P.connection i r j) (strip 0 S) := by
    have hc : ContinuousOn (fun p => A p (i,spatialSlot hj)) (strip 0 S) :=
      (EuclideanSpace.proj (i,spatialSlot hj)).continuous.comp_continuousOn hA.smooth.continuousOn
    exact hc.congr fun p hp => (hA.spatial hp i hj).symm
  rcases lt_trichotomy r j with hj | hj | hj
  · exact h hj
  · subst hj
    exact continuousOn_const.congr fun p hp => Product.connection_diag hp i r
  · exact (h hj).neg.congr fun p hp => P.connection_skew hp i r j

theorem Product.Connection.frameDiv_continuous (i : Fin 3) :
    ContinuousOn (P.frameDiv i) (strip 0 S) :=
  continuousOn_finsetSum _ fun r _ => hA.continuous r r i

variable {p : Point 3} (hp : p ∈ strip 0 S)
include hp

/-- The bound `|div e_i| ≤ 2|A|`. -/
theorem Product.Connection.frameDiv_le (i : Fin 3) : |P.frameDiv i p| ≤ 2 * ‖A p‖ :=
  (Finset.abs_sum_le_sum_abs _ _).trans (sum_three_le i (Product.connection_diag hp i i)
    fun r => hA.entry_le hp r r i)

/-- The bound `|[e_i,e_j]v| ≤ 4|A||dv|`. -/
theorem Product.Connection.commutator_le (i j : Fin 3) (v : Point 3 → ℂ) :
    ‖P.commutator i j v p‖ ≤ 4 * ‖A p‖ * ‖P.grad v p‖ := by
  have h₁ := sum_three_le j (Product.connection_diag hp i j) fun r => hA.entry_le hp i r j
  have h₂ := sum_three_le i (Product.connection_diag hp j i) fun r => hA.entry_le hp j r i
  refine (norm_sum_le _ _).trans ?_
  have h (r : Fin 3) : ‖(P.connection i r j p - P.connection j r i p) • P.d r v p‖ ≤
      (|P.connection i r j p| + |P.connection j r i p|) * ‖P.grad v p‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (abs_sub _ _) (PiLp.norm_apply_le (P.grad v p) r) (norm_nonneg _)
      (add_nonneg (abs_nonneg _) (abs_nonneg _))
  refine (Finset.sum_le_sum fun r _ => h r).trans ?_
  rw [← Finset.sum_mul,Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

end Bounds

end Curvature.ProductSlab.FixedPhase
