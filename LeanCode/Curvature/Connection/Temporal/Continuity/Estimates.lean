import Curvature.Calculus.TimeIntegral
import Curvature.Connection.Temporal.Continuity.Families
import Curvature.Elliptic.ScalarChart.Inverse
import Curvature.Elliptic.Space
import Curvature.Geometry.NormalLapse.EnergyPath

/-!
# Slice estimates for families of smooth fields

For `st:connection:temporal-norms:continuity`, steps 2 and 4. Four linear estimates of a smooth
function on `ℝ³` are applied to the slices of a field and to their differences. They are the
embedding of `H¹` in `L⁶`, the supremum bound by two gradients, the Sobolev inequality for a
function with limit zero at infinity and the estimate of the Hessian in `L^{3/2}` by the flat
Laplacian. The increments of a field with time derivative in `L²` are paths in every `L^r`,
`2 ≤ r ≤ ∞`, with no bound that is uniform in the length of the interval.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Connection.Temporal.Continuity

open Harmonic (X)
open Bel (ChartSmooth)
open Optical.NormalData (Event)
open Coulomb.Window (LpPath)
open Sobolev (axis classicalGradient S₃ S₃_pos)
open Elliptic (C_X C_X_pos)

section Functions

variable {v : X → ℝ} (hv : ContDiff ℝ ∞ v)

theorem gradient_bound {p : ℝ≥0∞} (hp : 1 ≤ p) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {f : X → E} (hf : ContDiff ℝ ∞ f) :
    eLpNorm (classicalGradient f) p volume ≤
      ∑ γ, eLpNorm (fun x => classicalGradient f x γ) p volume := by
  refine (array_norms hp fun γ => ?_).2
  exact ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).measurable

theorem gradient_measurable (hf : ContDiff ℝ ∞ v) :
    AEStronglyMeasurable (classicalGradient v) volume :=
  (Sobolev.classicalGradient_continuous (hf.of_le (by simp))).aestronglyMeasurable

include hv

theorem gradient_memLp {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h : ∀ γ, MemLp (fun x => classicalGradient v x γ) p volume) :
    MemLp (classicalGradient v) p volume :=
  ⟨gradient_measurable hv,(gradient_bound hp hv).trans_lt
    (ENNReal.sum_lt_top.mpr fun γ _ => (h γ).2)⟩

theorem hessian_bound {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (classicalGradient (classicalGradient v)) p volume ≤
      ∑ k : Fin 3 × Fin 3, eLpNorm (fun x => classicalGradient (classicalGradient v) x k.1 k.2)
        p volume := by
  have hg := Elliptic.ScalarChart.Inverse.gradient_smooth hv
  have hh := (Elliptic.ScalarChart.Inverse.hess_smooth hv).continuous
  refine (gradient_bound hp hg).trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun α _ => (array_norms hp fun β => ?_).2
  have h₁ : Continuous fun x => classicalGradient (classicalGradient v) x α :=
    (PiLp.continuous_apply 2 _ α).comp hh
  exact ((PiLp.continuous_apply 2 _ β).comp h₁).measurable

theorem hessian_memLp {p : ℝ≥0∞} (hp : 1 ≤ p) (h : ∀ k : Fin 3 × Fin 3,
      MemLp (fun x => classicalGradient (classicalGradient v) x k.1 k.2) p volume) :
    MemLp (classicalGradient (classicalGradient v)) p volume :=
  ⟨(Elliptic.ScalarChart.Inverse.hess_smooth hv).continuous.aestronglyMeasurable,
    (hessian_bound hv hp).trans_lt (ENNReal.sum_lt_top.mpr fun k _ => (h k).2)⟩

/-- The embedding of `H¹` in `L⁶`. -/
theorem six_estimate (h₀ : MemLp v 2 volume)
    (h₁ : ∀ γ, MemLp (fun x => classicalGradient v x γ) 2 volume) :
    eLpNorm v 6 volume ≤
      S₃.toNNReal * ∑ γ, eLpNorm (fun x => classicalGradient v x γ) 2 volume := by
  have h := (Sobolev.sobolev_three (EnergyTest.smooth_weakGradient hv)
    (gradient_memLp hv one_le_two h₁) (.inr (Sobolev.memLp_radialQuotient h₀))).2
  exact h.trans (mul_le_mul_right (gradient_bound one_le_two hv) _)

/-- The Sobolev inequality for a function with limit zero at infinity. -/
theorem decay_estimate (hl : Tendsto v (cocompact X) (𝓝 0))
    (h₁ : ∀ γ, MemLp (fun x => classicalGradient v x γ) 2 volume) :
    eLpNorm v 6 volume ≤
      S₃.toNNReal * ∑ γ, eLpNorm (fun x => classicalGradient v x γ) 2 volume := by
  have hg := gradient_memLp hv one_le_two h₁
  obtain ⟨u,c,h₆,-,-⟩ := ProductSlab.euclidean_decomposition (hv.of_le (by simp)) hg
  have hc : c = 0 := Hilbert.NormalLapse.constant_zero h₆ hl
  rw [hc] at h₆
  simp only [sub_zero] at h₆
  have h := (Sobolev.sobolev_three (EnergyTest.smooth_weakGradient hv) hg (.inl h₆)).2
  exact h.trans (mul_le_mul_right (gradient_bound one_le_two hv) _)

/-- The supremum bound by the gradient and the Hessian in `L²`. -/
theorem sup_estimate (h₀ : MemLp v 6 volume)
    (h₁ : ∀ γ, MemLp (fun x => classicalGradient v x γ) 2 volume)
    (h₂ : ∀ k : Fin 3 × Fin 3,
      MemLp (fun x => classicalGradient (classicalGradient v) x k.1 k.2) 2 volume) :
    eLpNorm v ⊤ volume ≤ C_X.toNNReal *
      (∑ γ, eLpNorm (fun x => classicalGradient v x γ) 2 volume + ∑ k : Fin 3 × Fin 3,
        eLpNorm (fun x => classicalGradient (classicalGradient v) x k.1 k.2) 2 volume) := by
  obtain ⟨u,e₀,e₁,e₂⟩ := Elliptic.X.exists_of_weak ℝ h₀ (gradient_memLp hv one_le_two h₁)
    (hessian_memLp hv one_le_two h₂) (Elliptic.ScalarChart.smooth_gradient hv)
    (Elliptic.ScalarChart.smooth_hessian hv)
  rw [← eLpNorm_congr_ae e₀,Elliptic.X.essential_sup]
  refine iSup_le fun x => ?_
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal (u.norm_representative_le x)).trans ?_
  rw [ENNReal.ofReal_mul C_X_pos.le,Elliptic.X.norm_eq,
    ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),ofReal_norm,ofReal_norm,Lp.enorm_def,
    Lp.enorm_def,eLpNorm_congr_ae e₁,eLpNorm_congr_ae e₂]
  exact mul_le_mul_right
    (add_le_add (gradient_bound one_le_two hv) (hessian_bound hv one_le_two)) _

/-- The Hessian in `L^{3/2}` by the flat Laplacian. -/
theorem flat_estimate (h₀ : MemLp v 6 volume)
    (h₁ : ∀ γ, MemLp (fun x => classicalGradient v x γ) 2 volume)
    (h₂ : MemLp (fun x => ∑ α, classicalGradient (classicalGradient v) x α α) (3/2) volume) :
    eLpNorm (classicalGradient (classicalGradient v)) (3/2) volume ≤
      Elliptic.ScalarChart.Inverse.C₀.toNNReal *
        eLpNorm (fun x => ∑ α, classicalGradient (classicalGradient v) x α α) (3/2) volume := by
  let g : Elliptic.Field Elliptic.Mat := fun _ => 1
  have hq (x y : Elliptic.Point) : Elliptic.ScalarChart.q g x = Elliptic.ScalarChart.q g y := rfl
  have hb : Elliptic.ScalarChart.b g = 0 := by
    funext x
    ext j
    rw [Elliptic.ScalarChart.b_entry]
    have hz (i : Fin 3) : fderiv ℝ (fun y => Elliptic.ScalarChart.q g y i j) x (axis i) = 0 := by
      rw [show (fun y => Elliptic.ScalarChart.q g y i j) = fun _ =>
        Elliptic.ScalarChart.q g x i j from funext fun y => by rw [hq y x],fderiv_const_apply]
      rfl
    simp only [hz,Finset.sum_const_zero,mul_zero]
    rfl
  have hg : Elliptic.ScalarChart.Metric g := by
    refine ⟨contDiff_const,fun _ => Matrix.isSymm_one,fun x w => ?_⟩
    have hw : w.ofLp ⬝ᵥ g x *ᵥ w.ofLp = ‖w‖ ^ 2 := by
      rw [show g x = 1 from rfl,Matrix.one_mulVec,EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ => (sq _).symm
    rw [hw]
    constructor <;> nlinarith [sq_nonneg ‖w‖]
  have hs : Elliptic.ScalarChart.Inverse.Small g := by
    have hi : eLpNorm (fun x => (g x)⁻¹ - 1) ⊤ (volume : Measure Elliptic.Point) = 0 := by
      refine (eLpNorm_congr_norm_ae (g := fun _ => (0:ℝ)) (.of_forall fun x => ?_)).trans
        eLpNorm_zero'
      rw [show g x = 1 from rfl,inv_one,sub_self,norm_zero,norm_zero]
    rw [Elliptic.ScalarChart.Inverse.Small,hb,hi,eLpNorm_zero,add_zero]
    exact zero_le
  have hc : Elliptic.ScalarChart.classical g v =
      fun x => ∑ α, classicalGradient (classicalGradient v) x α α := by
    funext x
    rw [Elliptic.ScalarChart.classical,Elliptic.ScalarChart.expression,hb]
    simp only [show g x = 1 from rfl,inv_one,Matrix.one_apply,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,if_true,Pi.zero_apply,PiLp.zero_apply,
      Finset.sum_const_zero,add_zero]
  have h := Elliptic.ScalarChart.Inverse.estimate hg hs hv h₀
    (gradient_memLp hv one_le_two h₁) (.inl ⟨rfl,rfl⟩) h₂ (hc ▸ hg.classical_weak hv)
  exact le_self_add.trans h

end Functions

variable {D : Type*} {S : D → Slab} {F : D → Event → ℝ}

/-- The derivatives of a difference of slices. -/
theorem slice_diff {S : Slab} {f : Event → ℝ} (hf : ChartSmooth S.Ω f) {s t : ℝ} (hs : s ∈ S.J)
    (ht : t ∈ S.J) : ContDiff ℝ ∞ (fun x : X => f (s,x) - f (t,x)) ∧
    (∀ γ, (fun x => classicalGradient (fun y : X => f (s,y) - f (t,y)) x γ) =
      fun x => S.dx γ f (s,x) - S.dx γ f (t,x)) ∧
    ∀ α β, (fun x => classicalGradient (classicalGradient fun y : X => f (s,y) - f (t,y)) x α β) =
      fun x => S.dx α (S.dx β f) (s,x) - S.dx α (S.dx β f) (t,x) := by
  have us := Slab.slice_smooth hs hf
  have ut := Slab.slice_smooth ht hf
  have h₁ : classicalGradient (fun y : X => f (s,y) - f (t,y)) =
      classicalGradient (fun y : X => f (s,y)) - classicalGradient fun y : X => f (t,y) :=
    Sobolev.classicalGradient_sub us ut
  refine ⟨us.sub ut,fun γ => funext fun x => ?_,fun α β => funext fun x => ?_⟩
  · rw [h₁,← Slab.slice_gradient hs hf,← Slab.slice_gradient ht hf]
    rfl
  · rw [h₁,Sobolev.classicalGradient_sub (Elliptic.ScalarChart.Inverse.gradient_smooth us)
      (Elliptic.ScalarChart.Inverse.gradient_smooth ut),← Slab.slice_hessian hs hf,
      ← Slab.slice_hessian ht hf]
    rfl

theorem slice_first {S : Slab} {f : Event → ℝ} (hf : ChartSmooth S.Ω f) {t : ℝ} (ht : t ∈ S.J)
    (γ : Fin 3) : (fun x => classicalGradient (fun y : X => f (t,y)) x γ) =
      fun x => S.dx γ f (t,x) := funext fun x => Slab.slice_gradient ht hf x γ

theorem slice_second {S : Slab} {f : Event → ℝ} (hf : ChartSmooth S.Ω f) {t : ℝ} (ht : t ∈ S.J)
    (α β : Fin 3) : (fun x => classicalGradient (classicalGradient fun y : X => f (t,y)) x α β) =
      fun x => S.dx α (S.dx β f) (t,x) := funext fun x => Slab.slice_hessian ht hf x α β

namespace Unif

theorem memLp_sub {p : ℝ≥0∞} (h : Unif S p F) {d : D} {s t : ℝ} (hs : s ∈ (S d).J)
    (ht : t ∈ (S d).J) : MemLp (fun x : X => F d (s,x) - F d (t,x)) p volume :=
  (h.memLp hs).sub (h.memLp ht)

/-- A family in `H¹` is controlled in `L⁶`. -/
theorem six (hs : ∀ d, ChartSmooth (S d).Ω (F d)) (h₀ : Unif S 2 F)
    (h₁ : ∀ γ, Unif S 2 fun d => (S d).dx γ (F d)) : Unif S 6 F := by
  refine of_estimate (r := fun _ : Fin 3 => 2) S₃.toNNReal
    (fun d t ht => Slab.slice_measurable ht (hs d)) h₁ (fun d t ht => ?_) fun d t ht s hs' => ?_
  · have h := six_estimate (Slab.slice_smooth ht (hs d)) (h₀.memLp ht) fun γ => by
      rw [slice_first (hs d) ht]
      exact (h₁ γ).memLp ht
    simpa only [slice_first (hs d) ht] using h
  · obtain ⟨hv,hg,-⟩ := slice_diff (hs d) hs' ht
    have h := six_estimate hv (h₀.memLp_sub hs' ht) fun γ => by
      rw [hg]
      exact (h₁ γ).memLp_sub hs' ht
    simpa only [hg] using h

/-- A family with limit c at infinity and gradient in `L²` differs from c by a family in `L⁶`. -/
theorem decay (hs : ∀ d, ChartSmooth (S d).Ω (F d))
    (h₁ : ∀ γ, Unif S 2 fun d => (S d).dx γ (F d)) (c : ℝ)
    (hl : ∀ d, ∀ t ∈ (S d).J, Tendsto (fun x : X => F d (t,x)) (cocompact X) (𝓝 c)) :
    Unif S 6 fun d z => F d z - c := by
  have hc (d : D) : ChartSmooth (S d).Ω fun z => F d z - c := (hs d).sub (.const c)
  have hd (γ : Fin 3) (d : D) : EqOn ((S d).dx γ (F d)) ((S d).dx γ fun z => F d z - c)
      (S d).Ω := by
    intro z hz
    have h := Slab.der_add (v := ((0:ℝ),(axis γ : X))) (hs d) (.const (-c)) hz
    simp only [Slab.der_const,add_zero,← sub_eq_add_neg] at h
    exact h.symm
  have h₁' (γ : Fin 3) := (h₁ γ).congr (hd γ)
  refine of_estimate (r := fun _ : Fin 3 => 2) S₃.toNNReal
    (fun d t ht => Slab.slice_measurable ht (hc d)) h₁' (fun d t ht => ?_) fun d t ht s hs' => ?_
  · have h := decay_estimate (Slab.slice_smooth ht (hc d))
      (by simpa using (hl d t ht).sub_const c) fun γ => by
        rw [slice_first (hc d) ht]
        exact (h₁' γ).memLp ht
    simpa only [slice_first (hc d) ht] using h
  · obtain ⟨hv,hg,-⟩ := slice_diff (hc d) hs' ht
    have h := decay_estimate hv
      (by simpa using ((hl d s hs').sub_const c).sub ((hl d t ht).sub_const c)) fun γ => by
        rw [hg]
        exact (h₁' γ).memLp_sub hs' ht
    simpa only [hg] using h

/-- A family in `L⁶` with two derivatives in `L²` is controlled in the supremum norm. -/
theorem top (hs : ∀ d, ChartSmooth (S d).Ω (F d)) (h₀ : Unif S 6 F)
    (h₁ : ∀ γ, Unif S 2 fun d => (S d).dx γ (F d))
    (h₂ : ∀ α β, Unif S 2 fun d => (S d).dx α ((S d).dx β (F d))) : Unif S ⊤ F := by
  refine of_estimate (ι := Fin 3 ⊕ Fin 3 × Fin 3) (r := fun _ => 2)
    (U := Sum.elim (fun γ d => (S d).dx γ (F d)) fun k d => (S d).dx k.1 ((S d).dx k.2 (F d)))
    C_X.toNNReal (fun d t ht => Slab.slice_measurable ht (hs d))
    (Sum.rec h₁ fun k => h₂ k.1 k.2) (fun d t ht => ?_) fun d t ht s hs' => ?_
  · have h := sup_estimate (Slab.slice_smooth ht (hs d)) (h₀.memLp ht)
      (fun γ => by rw [slice_first (hs d) ht]; exact (h₁ γ).memLp ht)
      (fun k => by rw [slice_second (hs d) ht]; exact (h₂ k.1 k.2).memLp ht)
    simpa only [slice_first (hs d) ht,slice_second (hs d) ht,Fintype.sum_sum_type,Sum.elim_inl,
      Sum.elim_inr] using h
  · obtain ⟨hv,hg,hh⟩ := slice_diff (hs d) hs' ht
    have h := sup_estimate hv (h₀.memLp_sub hs' ht)
      (fun γ => by rw [hg]; exact (h₁ γ).memLp_sub hs' ht)
      (fun k => by rw [hh]; exact (h₂ k.1 k.2).memLp_sub hs' ht)
    simpa only [hg,hh,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using h

/-- The second derivatives in `L^{3/2}` by the flat Laplacian. -/
theorem hessian (hs : ∀ d, ChartSmooth (S d).Ω (F d)) (h₀ : Unif S 6 F)
    (h₁ : ∀ γ, Unif S 2 fun d => (S d).dx γ (F d))
    (h₂ : Unif S (3/2) fun d z => ∑ α, (S d).dx α ((S d).dx α (F d)) z) (α β : Fin 3) :
    Unif S (3/2) fun d => (S d).dx α ((S d).dx β (F d)) := by
  have hp : (1 : ℝ≥0∞) ≤ 3/2 := by
    rw [← Elliptic.ScalarChart.Inverse.three_halves]
    exact ENNReal.one_le_ofReal.mpr (by norm_num)
  have hm {v : X → ℝ} (hv : ContDiff ℝ ∞ v) :
      eLpNorm (fun x => classicalGradient (classicalGradient v) x α β) (3/2) volume ≤
        eLpNorm (classicalGradient (classicalGradient v)) (3/2) volume :=
    eLpNorm_mono fun x => (PiLp.norm_apply_le _ β).trans (PiLp.norm_apply_le _ α)
  refine of_estimate (r := fun _ : Unit => 3/2)
    (U := fun _ d z => ∑ α, (S d).dx α ((S d).dx α (F d)) z)
    Elliptic.ScalarChart.Inverse.C₀.toNNReal
    (fun d t ht => Slab.slice_measurable ht (Slab.der_smooth (Slab.der_smooth (hs d))))
    (fun _ => h₂) (fun d t ht => ?_) fun d t ht s hs' => ?_
  · have hv := Slab.slice_smooth ht (hs d)
    have h := (hm hv).trans (flat_estimate hv (h₀.memLp ht)
      (fun γ => by rw [slice_first (hs d) ht]; exact (h₁ γ).memLp ht)
      (by simpa only [Slab.slice_hessian ht (hs d)] using h₂.memLp ht))
    simpa only [Slab.slice_hessian ht (hs d),Finset.univ_unique,Finset.sum_singleton] using h
  · obtain ⟨hv,hg,hh⟩ := slice_diff (hs d) hs' ht
    have hh' (x : X) (α β : Fin 3) := congrFun (hh α β) x
    have h := (hm hv).trans (flat_estimate hv (h₀.memLp_sub hs' ht)
      (fun γ => by rw [hg]; exact (h₁ γ).memLp_sub hs' ht)
      (by simpa only [hh',Finset.sum_sub_distrib] using h₂.memLp_sub hs' ht))
    simpa only [hh',Finset.univ_unique,Finset.sum_singleton,Finset.sum_sub_distrib] using h

/-- The increments of a bounded field with time derivative in `L²`. -/
theorem increments (hs : ∀ d, ChartSmooth (S d).Ω (F d)) (h₀ : Unif S ⊤ F)
    (h₂ : Unif S 2 fun d => (S d).dt (F d)) {r : ℝ≥0∞} (hr : 2 ≤ r) (d : D) {t : ℝ}
    (ht : t ∈ (S d).J) :
    LpPath (S d).J r volume fun s (x : X) => F d (s,x) - F d (t,x) := by
  obtain ⟨K,hK⟩ := h₂.bound
  have hc {f : Event → ℝ} (hf : ChartSmooth (S d).Ω f) :
      ContinuousOn (Function.uncurry fun (s : ℝ) (x : X) => f (s,x))
        (Icc (S d).a (S d).b ×ˢ univ) :=
    hf.smoothOn.continuousOn.mono fun z hz => (S d).mem z.1 hz.1 z.2
  have key {s u : ℝ} (hs' : s ∈ (S d).J) (hu : u ∈ (S d).J) :
      MemLp (fun x : X => F d (s,x) - F d (u,x)) 2 volume ∧
        eLpNorm (fun x : X => F d (s,x) - F d (u,x)) 2 volume ≤ ENNReal.ofReal (K * |s - u|) := by
    have h := Calculus.time_integral (A := fun s (x : X) => F d (s,x))
      (B := fun s (x : X) => (S d).dt (F d) (s,x)) (p := 2) (M := K) isOpen_univ (hc (hs d))
      (hc (Slab.der_smooth (hs d))) (fun x _ s hi => ?_) (.inl rfl) K.2 (fun s hi => ?_) hs' hu
    · rw [Measure.restrict_univ] at h
      refine ⟨h.1,?_⟩
      change eLpNorm ((fun x : X => F d (s,x)) - fun x : X => F d (u,x)) 2 volume ≤ _
      rw [← ofReal_lpNorm h.1]
      exact ENNReal.ofReal_le_ofReal h.2
    · exact (time_has (hs d) (fun r hr => (S d).mem r hr x) (Ioo_subset_Icc_self hi)).hasDerivAt
        (Icc_mem_nhds hi.1 hi.2)
    · rw [Measure.restrict_univ]
      have hm := h₂.memLp (d := d) hi
      refine ⟨hm,?_⟩
      have := hK d s hi
      rw [← ofReal_lpNorm hm,← ENNReal.ofReal_coe_nnreal] at this
      exact (ENNReal.ofReal_le_ofReal_iff K.2).mp this
  have p₂ : LpPath (S d).J 2 volume fun s (x : X) => F d (s,x) - F d (t,x) := by
    refine ⟨fun s hs' => (Slab.slice_measurable hs' (hs d)).sub (Slab.slice_measurable ht (hs d)),
      fun s hs' => (key hs' ht).1.2,fun s hs' => ?_⟩
    have hz : Tendsto (fun u => ENNReal.ofReal (K * |u - s|)) (𝓝[(S d).J] s) (𝓝 0) := by
      have hc : Continuous fun u : ℝ => ENNReal.ofReal (K * |u - s|) :=
        ENNReal.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.sub continuous_const).abs)
      have h := hc.tendsto s
      simp only [sub_self,abs_zero,mul_zero,ENNReal.ofReal_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have he : ((fun x : X => F d (u,x) - F d (t,x)) - fun x : X => F d (s,x) - F d (t,x)) =
        fun x : X => F d (u,x) - F d (s,x) := funext fun x => sub_sub_sub_cancel_right _ _ _
    rw [he]
    exact (key hu hs').2
  exact (path_interpolation p₂ (path_sub le_top (h₀.path d)
    (path_fixed ((h₀.path d).borel t ht) ((h₀.path d).finite t ht)))).1 r hr

end Unif

end Curvature.Connection.Temporal.Continuity
