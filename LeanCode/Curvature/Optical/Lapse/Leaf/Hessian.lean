import Curvature.Optical.Lapse.Leaf.Entries

/-!
# The Hessian of a slab function on the leaves

For `st:fd109-1:lapse-commutator` and `st:fd109-1:lapse-spatial`. A smooth function on the closed
slab has a smooth form of leaf Hessians. In the adapted frame its entries are the iterated frame
derivatives minus one product with the rotation entries.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse.Data

open AngularGeometry (NormalSlab)
open AngularGeometry.NormalSlab (slice_deriv)
open Atlas (coefficients)
open Bel (ChartPoint ChartSpace)
open Chart (Form Lin)
open Harmonic (X)
open Slab (side)

local notation "S" => 𝓘(ℝ,X)

variable {s Λ η : ℝ} (B : Data s Λ η) {z : ChartPoint} {f : ChartPoint → ℝ}

/-- The differential along the leaves. -/
def dx (_B : Data s Λ η) (f : ChartPoint → ℝ) (z : ChartPoint) : X →L[ℝ] ℝ :=
  (fderivWithin ℝ f (slab s) z).comp (.inr ℝ ℝ X)

/-- The Hessian on the leaves. -/
def hess (f : ChartPoint → ℝ) (z : ChartPoint) : Form X :=
  (fderivWithin ℝ (B.dx f) (slab s) z).comp (.inr ℝ ℝ X) -
    (ContinuousLinearMap.compL ℝ X X ℝ (B.dx f z)).comp (Chart.christoffel (B.leafMetric z.1) z.2)

theorem hess_apply (f : ChartPoint → ℝ) (z : ChartPoint) (u v : X) : B.hess f z u v =
    fderivWithin ℝ (B.dx f) (slab s) z (0,u) v -
      B.dx f z (Chart.christoffel (B.leafMetric z.1) z.2 u v) := rfl

theorem dx_smooth (hf : ContDiffOn ℝ ∞ f (slab s)) : ContDiffOn ℝ ∞ (B.dx f) (slab s) :=
  (hf.fderivWithin B.unique (by simp)).clm_comp contDiffOn_const

theorem leaf_gamma_smooth :
    ContDiffOn ℝ ∞ (fun z => Chart.christoffel (B.leafMetric z.1) z.2) (slab s) := by
  refine contDiffOn_clm_apply.mpr fun u => contDiffOn_clm_apply.mpr fun v => ?_
  exact ((B.Γ_smooth.clm_apply contDiffOn_const).clm_apply contDiffOn_const).snd.congr
    fun z hz => (B.leaf_gamma hz u v).symm

theorem hess_smooth (hf : ContDiffOn ℝ ∞ f (slab s)) : ContDiffOn ℝ ∞ (B.hess f) (slab s) := by
  refine contDiffOn_clm_apply.mpr fun u => contDiffOn_clm_apply.mpr fun v => ?_
  have hd := (B.dx_smooth hf).fderivWithin B.unique (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
  exact ((hd.clm_apply contDiffOn_const).clm_apply contDiffOn_const).sub ((B.dx_smooth hf).clm_apply
    ((B.leaf_gamma_smooth.clm_apply contDiffOn_const).clm_apply contDiffOn_const))

theorem slice_dx (hf : ContDiffOn ℝ ∞ f (slab s)) {t : ℝ} (ht : t ∈ Icc 0 s) :
    fderiv ℝ (fun y : X => f (t,y)) = fun y => B.dx f (t,y) :=
  funext fun y => (slice_deriv (J := B.times) (E := X) (z := (t,y)) ht
    (hf.differentiableOn (by simp) _ ⟨ht,mem_univ _⟩)).fderiv

/-- The form is the Hessian of the restriction to every leaf. -/
theorem hessian_form (hf : ContDiffOn ℝ ∞ f (slab s)) {t : ℝ} (ht : t ∈ Icc 0 s) :
    Tensor.hessian Initial.basis (B.leaf_riemannian ht).toSmoothMetric (fun y => f (t,y)) =
      Tensor.ofFormField fun y => B.hess f (t,y) := by
  have hs : ContDiff ℝ ∞ fun y : X => f (t,y) :=
    contDiffOn_univ.mp (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun _ _ => ⟨ht,mem_univ _⟩)
  have hm : ContMDiffOn S 𝓘(ℝ,ℝ) 2 (fun y => f (t,y)) univ :=
    ((contMDiff_iff_contDiff.mpr hs).of_le
      (by simpa using (WithTop.coe_le_coe.mpr le_top : ((2:ℕ∞) : WithTop ℕ∞) ≤ ∞))).contMDiffOn
  funext x
  have hc (a : BilinearField S X) : coefficients (chartAt X x) a = a :=
    funext fun y => NormalSlab.coefficients_self a x y
  refine (Green.hessian_tensor (B.leaf_riemannian ht).toSmoothMetric Initial.basis isOpen_univ hm
    (mem_univ x)).trans ?_
  have h (u v : X) := Green.lowered_derivative_chart (B.leaf_riemannian ht).toSmoothMetric
    (chart_mem_maximalAtlas («I» := S) (n := ∞) x) (mem_chart_source X x) isOpen_univ hm
      (mem_univ x) u v
  simp only [hc] at h
  have he : ((B.leafMetric t x).comp ((B.leaf_riemannian ht).toSmoothMetric.vectorDerivative
      (gradient S (B.leafMetric t) fun y => f (t,y)) x) : Form X) = B.hess f (t,x) := by
    refine ContinuousLinearMap.ext fun (u : X) => ContinuousLinearMap.ext fun (v : X) =>
      (h u v).trans ?_
    change Chart.scalarHessian (B.leafMetric t) (fun y => f (t,y)) x u v = _
    rw [Chart.scalarHessian,Chart.oneFormD_apply,B.slice_dx hf ht,
      (slice_deriv (J := B.times) (E := X) (z := (t,x)) ht
        ((B.dx_smooth hf).differentiableOn (by simp) _ ⟨ht,mem_univ _⟩)).fderiv]
    exact (B.hess_apply f (t,x) u v).symm
  rw [Tensor.ofFormField,Tensor.ofFormField]
  exact congrArg (fun A : Form X => Tensor.ofBilinear A.toBilinForm) he

theorem ds_eq (hz : z ∈ slab s) (f : ChartPoint → ℝ) (i : Fin 3) :
    B.ds f i z = B.dx f z (B.e i.succ z).2 := by
  rw [ds,B.e_succ hz i]
  rfl

/-- The entries of the leaf Hessian in the adapted frame. -/
theorem hess_entry (hf : ContDiffOn ℝ ∞ f (slab s)) (hz : z ∈ slab s) (l i : Fin 3) :
    B.entry (B.hess f) l i z = B.ds (B.ds f i) l z -
      ∑ m : Fin 3, B.A l.succ z m.succ i.succ * B.ds f m z := by
  have h₁ : B.ds (B.ds f i) l z =
      fderivWithin ℝ (B.dx f) (slab s) z (B.e l.succ z) (B.e i.succ z).2 +
        B.dx f z (fderivWithin ℝ (B.e i.succ) (slab s) z (B.e l.succ z)).2 := by
    have he := ((((B.dx_smooth hf).differentiableOn (by simp) z hz).hasFDerivWithinAt).clm_apply
      ((((B.e_smooth i.succ).differentiableOn (by simp) z hz).hasFDerivWithinAt).snd)).fderivWithin
        (B.unique z hz)
    have hc : EqOn (B.ds f i) (fun y => B.dx f y (B.e i.succ y).2) (slab s) :=
      fun y hy => B.ds_eq hy f i
    rw [ds,fderivWithin_congr hc (hc hz)]
    refine (DFunLike.congr_fun he (B.e l.succ z)).trans ?_
    exact add_comm _ _
  have h₂ : B.dx f z (fderivWithin ℝ (B.e i.succ) (slab s) z (B.e l.succ z)).2 +
      B.dx f z (Chart.christoffel (B.leafMetric z.1) z.2 (B.e l.succ z).2 (B.e i.succ z).2) =
        ∑ m : Fin 3, B.A l.succ z m.succ i.succ * B.ds f m z := by
    rw [← map_add,B.leaf_frame hz l i,map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul,smul_eq_mul,B.ds_eq hz]
  rw [entry,hess_apply,← B.e_succ hz l,h₁,← h₂]
  ring

/-- The components of the Hessian tensor of a leaf in the adapted frame. -/
theorem hessian_entries (hf : ContDiffOn ℝ ∞ f (slab s)) {t : ℝ} (ht : t ∈ Icc 0 s) (x : X)
    (l i : Fin 3) : DivCurl.tensorBlock (B.leafFrame (z := (t,x)) ⟨ht,mem_univ _⟩)
      (Tensor.hessian Initial.basis (B.leaf_riemannian ht).toSmoothMetric (fun y => f (t,y)) x) l i =
        B.ds (B.ds f i) l (t,x) -
          ∑ m : Fin 3, B.A l.succ (t,x) m.succ i.succ * B.ds f m (t,x) := by
  letI := tangent_finite S x
  rw [B.hessian_form hf ht,← B.hess_entry hf ⟨ht,mem_univ _⟩]
  refine (DivCurl.tensorBlock_ofBilinear _ _ l i).trans ?_
  exact congrArg₂ (fun u v : X => B.hess f (t,x) u v)
    (B.leafFrame_apply (z := (t,x)) ⟨ht,mem_univ _⟩ l) (B.leafFrame_apply ⟨ht,mem_univ _⟩ i)

/-- The components of the third covariant derivative of a function on a leaf. -/
theorem hessian_derivative (hf : ContDiffOn ℝ ∞ f (slab s)) {t : ℝ} (ht : t ∈ Icc 0 s) (x : X)
    (l i j : Fin 3) : DivCurl.tensorThree (B.leafFrame (z := (t,x)) ⟨ht,mem_univ _⟩)
      (Tensor.covariantDerivative Initial.basis (B.leaf_riemannian ht).toSmoothMetric
        (Tensor.hessian Initial.basis (B.leaf_riemannian ht).toSmoothMetric
          fun y => f (t,y)) x) l i j = B.dentry (B.entry (B.hess f)) l i j (t,x) := by
  rw [B.hessian_form hf ht]
  exact B.form_entries (B.hess_smooth hf) ht x l i j

end Curvature.Optical.Lapse.Data
