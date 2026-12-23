import Curvature.ProductSlab.Completed.SecondCompare

/-!
# Convergence of the second frame derivatives

For `st:fd160-1:path-limit`. The arrays `d²φ_j` of smooth waves with paths converging in `C(I;E_*)`
converge uniformly in the geometric slice norms, since the difference is controlled by the norm of
`E_*`. By the weak product rule on every slice the limit is the array of the weak derivatives
`e_p(e_qφ)`.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Distributions LineDeriv Topology ENNReal Curvature.Sobolev.Homogeneous
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Optical.NormalizedPhase.Interval
open _root_.Curvature.Sobolev (axis Gradient HasWeakDeriv)
open Restart.Completed (HomOne Graph leafVolume leafVolume_ac mulDist mulDist_ofFunction leibniz
  smooth_partial ofFunction ofFunction_apply weakDeriv_iff)
open Wave.Normal

section Product

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {O : Opens V}
  {m : V → ℝ} {f g : V → ℂ}

/-- The weak product rule with a smooth real coefficient on an open set. -/
theorem weak_product (hm : ContDiffOn ℝ ∞ m O) {v : V} (h : HasWeakDeriv μ O [v] f g) :
    HasWeakDeriv μ O [v] (fun p => m p • f p) fun p => fderiv ℝ m p v • f p + m p • g p := by
  have hl {c : V → ℝ} {u : V → ℂ} (hc : ContinuousOn c O) (hu : LocallyIntegrableOn u O μ) :
      LocallyIntegrableOn (fun p => c p • u p) O μ := by
    have h := LocallyIntegrableOn.continuousOn_smul O.isOpen.isLocallyClosed hu hc
    exact h
  have h₁ := hl hm.continuousOn h.source
  have h₂ := hl hm.continuousOn h.target
  have h₃ := hl (smooth_partial hm v).continuousOn h.source
  refine (weakDeriv_iff h₁ (h₃.add h₂) v).mpr ?_
  rw [← mulDist_ofFunction hm h.source h₁,leibniz,(weakDeriv_iff h.source h.target v).mp h,
    mulDist_ofFunction _ h.source h₃,mulDist_ofFunction hm h.target h₂]
  ext ψ
  change ofFunction μ O (fun p => fderiv ℝ m p v • f p) ψ +
    ofFunction μ O (fun p => m p • g p) ψ = _
  rw [ofFunction_apply h₃,ofFunction_apply h₂,ofFunction_apply (h₃.add h₂),
    ← integral_add (Sobolev.integrable_test_smul h₃ ψ) (Sobolev.integrable_test_smul h₂ ψ)]
  exact integral_congr_ae (.of_forall fun x => (smul_add _ _ _).symm)

end Product

variable {S : ℝ} {W : Window S} {θ : Ioc (0:ℝ) 1}

/-- The derivative `e_qu = e_q^b∂_bu` of an element of `Ḣ¹` on the slice at time t. -/
def Framed.firstAt (D : Framed S) (t : ℝ) (u : HomOne) (q : Fin 3) (x : Space) : ℂ :=
  ∑ b, D.legAt q (t,x) b • u.gradient x b

section Weak

variable {D : Framed S}

/-- The array of an element of `E_*` consists of the weak derivatives `e_p(e_qu)`. -/
theorem second_weak (t : W.J) (u : Graph θ) (q : Fin 3) : ∃ g : Fin 3 → Space → ℂ,
    (∀ a, HasWeakDeriv volume ⊤ [axis a] (D.firstAt t (Graph.position u) q) (g a)) ∧
      ∀ p x, D.secondAt t u x p q = ∑ a, D.legAt p ((t:ℝ),x) a • g a x := by
  have hs (b : Fin 3) : ContDiff ℝ ∞ fun x : Space => D.legAt q ((t:ℝ),x) b :=
    Restart.Completed.slice_smooth (f := fun t x => D.legAt q (t,x) b) (D.leg_component W q b) t.2
  refine ⟨fun a x => ∑ b, (fderiv ℝ (fun y => D.legAt q ((t:ℝ),y) b) x (axis a) •
    (Graph.position u).gradient x b + D.legAt q ((t:ℝ),x) b • Graph.hessian u x a b),
    fun a => HasWeakDeriv.finset_sum Finset.univ fun b _ =>
      weak_product (hs b).contDiffOn (Graph.isHessian u a b),fun p x => ?_⟩
  have hd (b : Fin 3) : D.frameD p (fun y => D.legAt q y b) ((t:ℝ),x) =
      ∑ a, D.legAt p ((t:ℝ),x) a • fderiv ℝ (fun y => D.legAt q ((t:ℝ),y) b) x (axis a) :=
    Finset.sum_congr rfl fun a _ => congrArg (_ • ·)
      (dx_slice ((hs b).differentiable (by simp) x) a)
  change ∑ b, D.frameD p (fun y => D.legAt q y b) ((t:ℝ),x) • (Graph.position u).gradient x b +
    ∑ a, ∑ b, (D.legAt p ((t:ℝ),x) a * D.legAt q ((t:ℝ),x) b) • Graph.hessian u x a b = _
  simp only [hd,Finset.smul_sum,smul_add,smul_smul,Finset.sum_add_distrib,Finset.sum_smul,
    smul_eq_mul]
  exact congrArg (· + _) Finset.sum_comm

end Weak

section Limits

variable {D : Data S} {Λ K ε M η : ℝ} (hc : CommonChart D W Λ K ε M η)
  {y : ℕ → C(Icc W.a W.b, Graph θ)} {y₀ : C(Icc W.a W.b, Graph θ)} (hy : Tendsto y atTop (𝓝 y₀))
include hc hy

/-- The covariant Hessians of converging paths converge uniformly in the slice norms. -/
theorem CommonChart.hess_uniform :
    Tendsto (fun j => ⨆ t : W.J, D.hessSize t (y j t - y₀ t)) atTop (𝓝 0) :=
  null_of_le (null_mul (c := graphSize D W Λ) ENNReal.ofReal_ne_top (enorm_null hy)) fun j =>
    iSup_le fun t => (hc.hessSize_le t _).trans (mul_le_mul_right (enorm_le_path (y j - y₀) t) _)

/-- The arrays of second frame derivatives converge uniformly in the slice norms. -/
theorem CommonChart.second_uniform :
    Tendsto (fun j => ⨆ t : W.J, D.secondSize t (y j t - y₀ t)) atTop (𝓝 0) := by
  refine null_of_le (null_mul (c := 2) ENNReal.ofNat_ne_top (hc.hess_uniform hy)) fun j =>
    iSup_le fun t => (hc.second_le t _).trans (mul_le_mul_right ?_ 2)
  exact le_iSup (fun t : W.J => D.hessSize t (y j t - y₀ t)) t

end Limits

section Smooth

variable {D : Framed S} {f w : ℝ × Space → ℂ} (h : StripField W.a W.b f)
  (h' : StripField W.a W.b w)

/-- The distance of the classical array of a smooth field from the array of an element. -/
theorem second_distance (t : W.J) (u : Graph θ) :
    eLpNorm (fun x => (WithLp.toLp 2 fun p => WithLp.toLp 2 fun q =>
      D.frameD p (D.frameD q f) ((t:ℝ),x) : Gradient 3 (Gradient 3 ℂ)) - D.secondAt t u x) 2
        (leafVolume (D.leaf t)) = D.secondSize t (h.graph h' θ t - u) := by
  refine eLpNorm_congr_ae (leafVolume_ac.ae_le ?_)
  filter_upwards [second_path (D := D) h h' (θ := θ) t,
    Framed.secondAt_sub (D := D) (t:ℝ) (h.graph h' θ t) u] with x h₁ h₂
  rw [h₂,h₁]

end Smooth
end Curvature.ProductSlab
