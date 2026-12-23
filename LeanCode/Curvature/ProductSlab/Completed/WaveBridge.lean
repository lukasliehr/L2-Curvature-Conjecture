import Curvature.ProductSlab.Completed.CompactEstimates
import Curvature.ProductSlab.Completed.Weighted
import Curvature.Wave.Normal.Classical

/-!
# The wave operator of the chart in coordinates

For `st:fd160-1:path-limit` and `st:restart:completed-wave:evolution`. For a function f which is
smooth on the closed strip the normal derivative of the chart is `n⁻¹∂_tf`. The volume density of
the leaves does not depend on time, so the wave operator of the chart is the coordinate operator of
the normal metric `-n²dt²+g`, and both split as `-T(Tf) + Δf + a·df`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal Matrix Matrix.Norms.L2Operator
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Wave.Normal

variable {a b Λ : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The normal derivative `n⁻¹∂_t` with time derivatives within `[a,b]`. -/
def NormalMetric.vel (N : NormalMetric a b Λ) (u : Point 3 → E) (p : Point 3) : E :=
  (N.n p)⁻¹ • timeD a b u p

end Curvature.Wave.Normal

namespace Curvature.ProductSlab

open Angular (Space)
open Atoms (Test)
open Chart (Form gram)
open Optical.NormalizedPhase.Interval
open Restart.Completed (inv axes pair pair_frame covariant)
open _root_.Curvature.Sobolev (axis)
open Wave (dx)
open Wave.Normal

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

local notation "leafDensity" => Restart.Completed.density

section Algebra

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The metric trace `g^{ij}P_{ij}`. -/
def traceOf (B : Form Space) (P : Space →L[ℝ] Space →L[ℝ] F) : F :=
  ∑ i, ∑ j, inv B i j • P (axis i) (axis j)

/-- The metric product `g^{ij}α_iU_j` of a real covector and a covector with values in F. -/
def dotOf (B : Form Space) (α : Space →L[ℝ] ℝ) (U : Space →L[ℝ] F) : F :=
  ∑ i, ∑ j, (inv B i j * α (axis i)) • U (axis j)

end Algebra

variable {S : ℝ} {D : Framed S} {W : Window S} {lam K : ℝ}

/-- The coordinate derivative of a differentiable slice. -/
theorem dx_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × Space → F} {t : ℝ}
    {x : Space} (h : DifferentiableAt ℝ (fun y => f (t,y)) x) (i : Fin 3) :
    dx f i (t,x) = fderiv ℝ (fun y => f (t,y)) x (axis i) := by
  have h₁ : HasDerivAt (fun s : ℝ => x + s • axis i) (axis i) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (axis (d := 3) i)).const_add x
  have h₂ : HasFDerivAt (fun y => f (t,y)) (fderiv ℝ (fun y => f (t,y)) x)
      (x + (0:ℝ) • axis i) := by
    rw [zero_smul,add_zero]
    exact h.hasFDerivAt
  exact (h₂.comp_hasDerivAt (0:ℝ) h₁).deriv

theorem strip_scalar {f : ℝ × Space → ℝ} (hf : ContDiffOn ℝ ∞ f (strip W.a W.b)) :
    SmoothScalar A (f ∘ incl : W.J × Space → ℝ) :=
  smooth_scalar fun _ hz => Coulomb.Window.Cap.germ W.lt isOpen_univ hf hz

namespace Framed

variable (D W) in
/-- The normal derivative of the chart is the derivative along the time lines over the lapse. -/
theorem T_incl {f : ℝ × Space → ℝ} (hf : ContDiffOn ℝ ∞ f (strip W.a W.b)) (r : W.J) (x : Space) :
    (D.setting W).T (f ∘ incl) (r,x) = (D.lapseAt (r,x))⁻¹ * timeD W.a W.b f (r,x) := by
  have h := D.timeLine_deriv W (strip_scalar hf) r x r
  have hu : UniqueDiffWithinAt ℝ W.J.carrier r.val := (uniqueDiffOn_Icc W.lt) r.val r.2
  have he : derivWithin (fun τ => (f ∘ incl) (timeLine W r x τ)) W.J.carrier r.val =
      timeD W.a W.b f (r,x) := by
    refine derivWithin_congr (fun τ hτ => ?_) ?_
    · have := timeLine_mem W r x ⟨τ,hτ⟩
      exact congrArg (f ∘ incl) this
    · exact congrArg (f ∘ incl) (timeLine_mem W r x r)
  rw [h.derivWithin hu] at he
  have hn : D.lapseAt (r,x) = D.n W (r,x) := D.lapseAt_eq W (r,x)
  rw [← he,hn,inv_mul_cancel_left₀]
  exact (lapse_pos ((D.setting W).timelike (r,x))).ne'

variable (D W) in
/-- The density of the leaves does not depend on time. -/
theorem density_constant (r s : W.J) (x : Space) :
    leafDensity (D.leaf r x) = leafDensity (D.leaf s x) := by
  have hc (t : W.J) : Continuous fun y => D.density W (t,y) :=
    (D.density_continuous W).comp (continuous_const.prodMk continuous_id)
  have h := D.volume_constant W r s
  rw [D.μ_eq W r,D.μ_eq W s] at h
  have hm (t : W.J) : AEMeasurable (fun y => ENNReal.ofReal (D.density W (t,y))) volume :=
    ((hc t).measurable.ennreal_ofReal).aemeasurable
  have h₁ := (withDensity_eq_iff_of_sigmaFinite (hm r) (hm s)).mp h
  have h₂ : (fun y => D.density W (r,y)) = fun y => D.density W (s,y) := by
    refine ((hc r).ae_eq_iff_eq volume (hc s)).mp ?_
    filter_upwards [h₁] with y hy
    exact (ENNReal.ofReal_eq_ofReal_iff (D.density_pos W _).le (D.density_pos W _).le).mp hy
  have h₃ := congrFun h₂ x
  rw [D.density_form W,D.density_form W] at h₃
  rw [D.leaf_eq W r,D.leaf_eq W s]
  exact h₃

variable (hc : D.Cut W lam K)
include hc

theorem Cut.density_normal {t : ℝ} (ht : t ∈ Icc W.a W.b) (x : Space) :
    √(hc.normal.g (t,x)).det = leafDensity (D.leaf t x) := by
  rw [D.leaf_apply W ht]
  have h := D.form_positive W ⟨t,ht⟩ x
  refine (Eq.trans ?_ (metricDensity_of_positive (EuclideanSpace.basisFun (Fin 3) ℝ) h.symm
    h.pos).symm)
  change √(gram (D.leaf t x) (axes 3)).det = _
  rw [D.leaf_apply W ht]

/-- The splitting of the coordinate wave operator. -/
theorem Cut.wave_split {f : ℝ × Space → ℝ} (hf : ContDiffOn ℝ ∞ f (strip W.a W.b)) {t : ℝ}
    (ht : t ∈ Icc W.a W.b) (x : Space) : hc.normal.wave f (t,x) =
      -hc.normal.vel (hc.normal.vel f) (t,x) +
        traceOf (D.leaf t x) (covariant (D.leaf t) (fderiv ℝ fun y => f (t,y))
          (fderiv ℝ (fderiv ℝ fun y => f (t,y))) x) +
        dotOf (D.leaf t x) ((D.lapseAt (t,x))⁻¹ • fderiv ℝ (fun y => D.lapseAt (t,y)) x)
          (fderiv ℝ (fun y => f (t,y)) x) := by
  have hs {g : ℝ × Space → ℝ} (hg : ContDiffOn ℝ ∞ g (strip W.a W.b)) :
      ContDiff ℝ ∞ fun y => g (t,y) :=
    Restart.Completed.slice_smooth (f := fun t x => g (t,x)) hg ht
  have hp : (t,x) ∈ strip W.a W.b := ⟨ht,mem_univ x⟩
  have hG : Chart.IsMetricOn (D.leaf t) univ := by
    rw [D.leaf_apply W ht]
    exact D.form_metric W _
  have hd (s : ℝ) (hs : s ∈ Icc W.a W.b) (y : Space) : 0 < leafDensity (D.leaf s y) := by
    rw [← hc.density_normal hs y]
    exact Real.sqrt_pos.mpr (hc.normal.metric_density (p := (s,y)) ⟨hs,mem_univ y⟩ |> fun _ =>
      by
        have h := hc.normal.ρ_pos (p := (s,y)) ⟨hs,mem_univ y⟩
        by_contra h'
        rw [NormalMetric.ρ,Real.sqrt_eq_zero_of_nonpos (not_lt.mp h'),mul_zero] at h
        exact lt_irrefl _ h)
  have hn := hc.normal.n_pos hp
  have hρ (y : Space) : hc.normal.ρ (t,y) = D.lapseAt (t,y) * leafDensity (D.leaf t y) := by
    rw [NormalMetric.ρ,hc.density_normal ht]
    rfl
  -- the spatial part
  have h₁ : ∑ i, dx (fun q => ∑ j, hc.normal.h q i j • dx f j q) i (t,x) =
      D.lapseAt (t,x) * leafDensity (D.leaf t x) * traceOf (D.leaf t x) (covariant (D.leaf t)
        (fderiv ℝ fun y => f (t,y)) (fderiv ℝ (fderiv ℝ fun y => f (t,y))) x) +
      leafDensity (D.leaf t x) * ∑ i, ∑ j, inv (D.leaf t x) i j *
        (fderiv ℝ (fun y => D.lapseAt (t,y)) x (axis i) *
          fderiv ℝ (fun y => f (t,y)) x (axis j)) := by
    refine Eq.trans ?_ (weighted_laplacian hG (hd t ht) (hs hf) (hs (D.lapseAt_smooth W)) x)
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : (fun y : Space => ∑ j, hc.normal.h (t,y) i j • dx f j (t,y)) = fun y =>
        ∑ j, D.lapseAt (t,y) * leafDensity (D.leaf t y) * inv (D.leaf t y) i j *
          fderiv ℝ (fun z => f (t,z)) y (axis j) := by
      funext y
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [NormalMetric.h,hρ,dx_slice ((hs hf).differentiable (by simp) y)]
      rfl
    have hd' : DifferentiableAt ℝ (fun y : Space => ∑ j, hc.normal.h (t,y) i j • dx f j (t,y))
        x := by
      rw [he]
      refine DifferentiableAt.fun_sum fun j _ => ?_
      have k₁ := (hs (D.lapseAt_smooth W)).differentiable (by simp) x
      have k₂ : DifferentiableAt ℝ (fun y => leafDensity (D.leaf t y)) x :=
        (contDiffOn_univ.mp (hG.density_smooth _)).differentiable (by simp) x
      have k₃ : DifferentiableAt ℝ (fun y => inv (D.leaf t y) i j) x := by
        have h := hs (smooth_entry hc.normal.smooth_inverse i j)
        exact h.differentiable (by simp) x
      have k₄ : DifferentiableAt ℝ (fun y => fderiv ℝ (fun z => f (t,z)) y (axis j)) x :=
        ((((hs hf).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable
          (by simp)) x
      exact ((k₁.mul k₂).mul k₃).mul k₄
    rw [dx_slice hd']
    exact congrArg (fun F => fderiv ℝ F x (axis i)) he
  -- the time part
  have h₂ : timeD W.a W.b (fun q => hc.normal.μ q • timeD W.a W.b f q) (t,x) =
      leafDensity (D.leaf t x) * timeD W.a W.b (hc.normal.vel f) (t,x) := by
    refine Eq.trans ?_ (derivWithin_const_mul_field _)
    refine derivWithin_congr (fun τ hτ => ?_) ?_
    all_goals
      change hc.normal.μ (_,x) * timeD W.a W.b f (_,x) = _ * (_ * _)
    · have h₀ := hc.normal.n_pos (p := (τ,x)) ⟨hτ,mem_univ x⟩
      rw [NormalMetric.μ,NormalMetric.ρ,hc.density_normal hτ,
        D.density_constant W ⟨τ,hτ⟩ ⟨t,ht⟩ x]
      field_simp
    · rw [NormalMetric.μ,NormalMetric.ρ,hc.density_normal ht]
      field_simp
  rw [NormalMetric.wave,NormalMetric.flow,h₁,h₂,hρ,smul_eq_mul]
  have hv : hc.normal.vel (hc.normal.vel f) (t,x) =
      (D.lapseAt (t,x))⁻¹ * timeD W.a W.b (hc.normal.vel f) (t,x) := rfl
  have hw : dotOf (D.leaf t x) ((D.lapseAt (t,x))⁻¹ • fderiv ℝ (fun y => D.lapseAt (t,y)) x)
      (fderiv ℝ (fun y => f (t,y)) x) = (D.lapseAt (t,x))⁻¹ * ∑ i, ∑ j, inv (D.leaf t x) i j *
        (fderiv ℝ (fun y => D.lapseAt (t,y)) x (axis i) *
          fderiv ℝ (fun y => f (t,y)) x (axis j)) := by
    rw [dotOf,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  rw [hv,hw]
  have h₃ : D.lapseAt (t,x) ≠ 0 := hn.ne'
  have h₄ := (hd t ht x).ne'
  field_simp
  ring

/-- The wave operator of the chart is the coordinate operator, for real functions. -/
theorem Cut.box_incl {f : ℝ × Space → ℝ} (hf : ContDiffOn ℝ ∞ f (strip W.a W.b))
    (q : W.J × Space) : (D.setting W).box (f ∘ incl) q = hc.normal.wave f (incl q) := by
  obtain ⟨r,x⟩ := q
  have hφ := strip_scalar hf
  have hT : (D.setting W).T (f ∘ incl) = hc.normal.vel f ∘ incl := by
    funext ⟨s,y⟩
    exact D.T_incl W hf s y
  have hv : ContDiffOn ℝ ∞ (hc.normal.vel f) (strip W.a W.b) := by
    have h₁ : ContDiffOn ℝ ∞ (timeD W.a W.b f) (strip W.a W.b) :=
      (smooth_timeD W.lt isOpen_univ (hf.mono inter_subset_left)).mono
        fun p hp => ⟨hp,mem_univ p⟩
    exact (hc.normal.smooth_n.inv fun p hp => (hc.normal.n_pos hp).ne').smul h₁
  obtain ⟨b,hb,ho⟩ := D.exists_legs W (r,x)
  rw [(D.setting W).wave_splitting hφ,hT]
  refine Eq.trans ?_ (hc.wave_split hf r.2 x).symm
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg Neg.neg (D.T_incl W hv r x)) ?_) ?_
  · rw [Connection.Setting.lap,D.leaf_eq W r]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (trace_bilinear ho _).symm
    rw [D.spatialHessian_slice W hφ,← hb]
    rfl
  · have hn : D.lapseAt (r,x) = D.n W (r,x) := D.lapseAt_eq W (r,x)
    have hs : (fun y => D.lapseAt (r,y)) = fun y => D.n W (r,y) :=
      funext fun y => D.lapseAt_eq W (r,y)
    have h₀ : D.n W (r,x) ≠ 0 := (lapse_pos ((D.setting W).timelike (r,x))).ne'
    rw [Connection.Setting.dotA,D.leaf_eq W r]
    have hp := pair_frame (F := ℝ) ho ((D.lapseAt (r,x))⁻¹ • fderiv ℝ (fun y => D.lapseAt (r,y)) x)
      (fderiv ℝ (fun y => (f ∘ incl) ((r,y) : W.J × Space)) x)
    refine Eq.trans (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hp.symm) ?_
    · rw [hb,D.d_slice W hφ,smul_apply,hn,hs,← D.d_slice W (D.n_smooth W),
        (D.setting W).d_lapse,smul_eq_mul,inv_mul_cancel_left₀ h₀]
      exact mul_comm _ _
    · rw [pair,dotOf]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [smul_eq_mul,mul_assoc]
      exact congrArg (inv _ i j * ·) (mul_comm _ _)

end Framed
end Curvature.ProductSlab
