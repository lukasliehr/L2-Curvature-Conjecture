import Curvature.DivCurl.Components.Forms
import Curvature.DivCurl.Notation.Geometry
import Curvature.Optical.Lapse.Leaf.Norms
import Curvature.ReferenceLapse.NormalEquation.Gauss

/-!
# The second form of a leaf in the connection entries

For `st:fd109-1:lapse-leaf`. In the adapted frame `k_ij = -(A_i)⁰_j`. The leaf derivative of a form
is the derivative of its entries and two products with the rotation entries, which applies to k.
Both formulas hold on every leaf, at the caps too.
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
open Connection (sign)
open Harmonic (X)
open NormalFoliation (slice space k)
open ReferenceLapse (NormalEquation.second)
open ReferenceLapse.NormalEquation (Extends extension_at)
open Slab (side)

local notation "S" => 𝓘(ℝ,X)

variable {s Λ η : ℝ} (B : Data s Λ η) {z : ChartPoint}

/-- The second form entry `k_ij = k(e_i,e_j)`. -/
def kk (i j : Fin 3) (z : ChartPoint) : ℝ := B.k z (B.e i.succ z).2 (B.e j.succ z).2

theorem e_zero : EqOn (B.e 0) B.T (slab s) := B.adapted

theorem k_pair (z : ChartPoint) (u v : X) :
    B.k z u v = -B.metric z (B.derivative B.T z (0,u)) (0,v) := rfl

theorem e_succ (hz : z ∈ slab s) (i : Fin 3) : B.e i.succ z = (0,(B.e i.succ z).2) :=
  B.frame_succ hz i

/-- The second form entries are boost entries of the connection. -/
theorem kk_eq (hz : z ∈ slab s) (i j : Fin 3) : B.kk i j z = -B.A i.succ z 0 j.succ := by
  have h₁ : B.derivative B.T z = B.derivative (B.e 0) z := by
    rw [Fields.derivative,Fields.derivative,fderivWithin_congr B.e_zero (B.e_zero hz),B.e_zero hz]
  have h₂ := B.pair_skew hz (B.e i.succ z) 0 j.succ
  rw [kk,k_pair,h₁,← B.e_succ hz i,← B.e_succ hz j,h₂,Fields.A,B.Aform_eq hz,
    Connection.sign_zero]
  ring

/-- The tangential part of the derivative of a spatial frame vector. -/
theorem tangential (hz : z ∈ slab s) (v : ChartPoint) (i : Fin 3) :
    (B.derivative (B.e i.succ) z v).2 = ∑ m : Fin 3, B.Aform z v m.succ i.succ • (B.e m.succ z).2 := by
  have h₀ : (B.e 0 z).2 = 0 := congrArg Prod.snd (B.e_zero hz)
  rw [B.derivative_frame,Prod.snd_sum,Fin.sum_univ_succ,Prod.smul_snd,h₀,smul_zero,zero_add]
  rfl

/-- The derivative of a scalar along a spatial frame vector. -/
def ds (f : ChartPoint → ℝ) (i : Fin 3) (z : ChartPoint) : ℝ :=
  fderivWithin ℝ f (slab s) z (B.e i.succ z)

/-- The entries of a form on the leaves. -/
def entry (Q : ChartPoint → Form X) (i j : Fin 3) (z : ChartPoint) : ℝ :=
  Q z (B.e i.succ z).2 (B.e j.succ z).2

/-- The entries of the leaf derivative of a form with entries q, the new slot first. -/
def dentry (q : Fin 3 → Fin 3 → ChartPoint → ℝ) (l i j : Fin 3) (z : ChartPoint) : ℝ :=
  B.ds (q i j) l z - ∑ m : Fin 3, B.A l.succ z m.succ i.succ * q m j z -
    ∑ m : Fin 3, B.A l.succ z m.succ j.succ * q i m z

theorem e_snd_smooth (i : Fin 3) : ContDiffOn ℝ ∞ (fun z => (B.e i.succ z).2) (slab s) :=
  (B.e_smooth i.succ).snd

theorem entry_smooth {Q : ChartPoint → Form X} (hQ : ContDiffOn ℝ ∞ Q (slab s)) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (B.entry Q i j) (slab s) :=
  (hQ.clm_apply (B.e_snd_smooth i)).clm_apply (B.e_snd_smooth j)

theorem ds_smooth {f : ChartPoint → ℝ} (hf : ContDiffOn ℝ ∞ f (slab s)) (i : Fin 3) :
    ContDiffOn ℝ ∞ (B.ds f i) (slab s) :=
  B.d_smooth (U := fun _ : Unit => f) (fun _ => hf) (i,())

/-- The spatial connection coefficients of the slab are those of the leaf. -/
theorem leaf_gamma (hz : z ∈ slab s) (u v : X) :
    (B.Γ z (0,u) (0,v)).2 = Chart.christoffel (B.leafMetric z.1) z.2 u v := by
  obtain ⟨t,x⟩ := z
  have ht : t ∈ Icc 0 s := hz.1
  obtain ⟨W,n,h,g,hW,e⟩ := extension_at (D := B.product) (J := B.times) ht
    (chart_mem_maximalAtlas («I» := S) (n := ∞) x) (mem_chart_source X x)
  have hzW : (t,x) ∈ W := hW
  have hΓ : B.Γ (t,x) = Chart.christoffel g (t,x) :=
    (congrFun (B.ΓIn_self x) (t,x)).symm.trans (e.connection ⟨hz,hzW⟩)
  have h₁ : slice h t =ᶠ[𝓝 x] B.leafMetric t := by
    filter_upwards [(e.block.hypersurface t).metric.isOpen.mem_nhds hzW] with y hy
    have hs : (t,y) ∈ side B.times.carrier X ∩ W := ⟨⟨ht,mem_univ _⟩,hy⟩
    exact (e.spatial hs).trans (NormalSlab.coefficients_self _ x y)
  have h₂ : NormalFoliation.sliceGamma h (t,x) = Chart.christoffel (B.leafMetric t) x := by
    rw [NormalFoliation.sliceGamma,Chart.christoffel,Chart.christoffel,h₁.fderiv_eq,h₁.eq_of_nhds]
  rw [hΓ]
  change (Chart.christoffel g (t,x) (space u) (space v)).2 = _
  rw [e.block.gamma_space_space hzW,h₂]
  simp [space,NormalFoliation.normal,NormalFoliation.time]

/-- The leaf connection of the spatial frame has the rotation entries. -/
theorem leaf_frame (hz : z ∈ slab s) (l i : Fin 3) :
    (fderivWithin ℝ (B.e i.succ) (slab s) z (B.e l.succ z)).2 +
      Chart.christoffel (B.leafMetric z.1) z.2 (B.e l.succ z).2 (B.e i.succ z).2 =
        ∑ m : Fin 3, B.A l.succ z m.succ i.succ • (B.e m.succ z).2 := by
  refine Eq.trans ?_ (B.tangential hz (B.e l.succ z) i)
  rw [← B.leaf_gamma hz,← B.e_succ hz l,← B.e_succ hz i]
  rfl

/-- The derivative of an entry along a leaf. -/
theorem ds_entry {Q : ChartPoint → Form X} (hQ : ContDiffOn ℝ ∞ Q (slab s)) (hz : z ∈ slab s)
    (l i j : Fin 3) : B.ds (B.entry Q i j) l z =
      fderivWithin ℝ Q (slab s) z (B.e l.succ z) (B.e i.succ z).2 (B.e j.succ z).2 +
        Q z (fderivWithin ℝ (B.e i.succ) (slab s) z (B.e l.succ z)).2 (B.e j.succ z).2 +
          Q z (B.e i.succ z).2 (fderivWithin ℝ (B.e j.succ) (slab s) z (B.e l.succ z)).2 := by
  have hq := (hQ.differentiableOn (by simp) z hz).hasFDerivWithinAt
  have he (a : Fin 3) := (((B.e_smooth a.succ).differentiableOn
    (by simp) z hz).hasFDerivWithinAt).snd
  have h := ((hq.clm_apply (he i)).clm_apply (he j)).fderivWithin (B.unique z hz)
  have h₁ := DFunLike.congr_fun h (B.e l.succ z)
  refine h₁.trans ?_
  change Q z (B.e i.succ z).2 (fderivWithin ℝ (B.e j.succ) (slab s) z (B.e l.succ z)).2 +
    (Q z (fderivWithin ℝ (B.e i.succ) (slab s) z (B.e l.succ z)).2 (B.e j.succ z).2 +
      fderivWithin ℝ Q (slab s) z (B.e l.succ z) (B.e i.succ z).2 (B.e j.succ z).2) = _
  ring

/-- The leaf derivative of a form in the adapted frame. -/
theorem form_entries {Q : ChartPoint → Form X} (hQ : ContDiffOn ℝ ∞ Q (slab s)) {t : ℝ}
    (ht : t ∈ Icc 0 s) (x : X) (l i j : Fin 3) :
    DivCurl.tensorThree (B.leafFrame (z := (t,x)) ⟨ht,mem_univ _⟩)
      (Tensor.covariantDerivative Initial.basis (B.leaf_riemannian ht).toSmoothMetric
        (Tensor.ofFormField fun y => Q (t,y)) x) l i j = B.dentry (B.entry Q) l i j (t,x) := by
  let z : ChartPoint := (t,x)
  have hz : z ∈ slab s := ⟨ht,mem_univ _⟩
  have hL (v : X) : Tensor.modelDirection X x v = v :=
    congrArg Prod.snd (NormalSlab.frame_preferred (E := X) (M := X) z (0,v))
  have hc (a : BilinearField S X) : coefficients (chartAt X x) a = a :=
    funext fun y => NormalSlab.coefficients_self a x y
  have hd := slice_deriv (J := B.times) (E := X) (z := z) ht (hQ.differentiableOn (by simp) z hz)
  have h₁ := DivCurl.covariantDerivative_form (k := fun y => Q (t,y)) (p := x) Initial.basis
    (B.leaf_riemannian ht).toSmoothMetric (by rw [hc]; exact hd.differentiableAt)
    (B.leafFrame hz) l i j
  simp only [hL,hc] at h₁
  refine h₁.trans ?_
  let F (a : Fin 3) : X := B.leafFrame hz a
  let E (a : Fin 3) : X := (B.e a.succ z).2
  change DivCurl.formD (B.leafMetric t) (fun y => Q (t,y)) x (F l) (F i) (F j) = _
  rw [show F = E from funext fun a => B.leafFrame_apply hz a,DivCurl.formD_apply,hd.fderiv]
  have h₂ := B.ds_entry hQ hz l i j
  have h₃ (a b : Fin 3) :
      Q z (fderivWithin ℝ (B.e a.succ) (slab s) z (B.e l.succ z)).2 (E b) +
        Q z (Chart.christoffel (B.leafMetric t) x (E l) (E a)) (E b) =
          ∑ m : Fin 3, B.A l.succ z m.succ a.succ * B.entry Q m b z := by
    rw [← add_apply,← map_add,B.leaf_frame hz l a]
    simp only [map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul]
    rfl
  have h₄ (a b : Fin 3) :
      Q z (E b) (fderivWithin ℝ (B.e a.succ) (slab s) z (B.e l.succ z)).2 +
        Q z (E b) (Chart.christoffel (B.leafMetric t) x (E l) (E a)) =
          ∑ m : Fin 3, B.A l.succ z m.succ a.succ * B.entry Q b m z := by
    rw [← map_add,B.leaf_frame hz l a]
    simp only [map_sum,map_smul,smul_eq_mul]
    rfl
  have h₅ : fderivWithin ℝ Q (slab s) z (B.e l.succ z) (E i) (E j) =
      ((fderivWithin ℝ Q (side B.times.carrier X) z).comp (.inr ℝ ℝ X)) (E l) (E i) (E j) := by
    rw [B.e_succ hz l]
    rfl
  rw [dentry,h₂,← h₃,← h₄]
  change ((fderivWithin ℝ Q (side B.times.carrier X) z).comp (.inr ℝ ℝ X)) (E l) (E i) (E j) - _ -
    _ = _
  rw [← h₅]
  ring

section Second

/-- The second form of a leaf as a tensor field. -/
def leafK (t : ℝ) : Tensor.Field X X 0 2 :=
  Tensor.ofFormField (NormalEquation.second B.product t)

theorem kk_eq_entry : B.kk = B.entry B.product.k := by
  funext i j z
  rw [kk,entry,product_k]

theorem second_smooth : ContDiffOn ℝ ∞ B.product.k (slab s) := by
  rintro ⟨t,x⟩ hz
  obtain ⟨W,n,h,g,hW,e⟩ := extension_at (D := B.product) (J := B.times) hz.1
    (chart_mem_maximalAtlas («I» := S) (n := ∞) x) (mem_chart_source X x)
  have hzW : (t,x) ∈ W := hW
  have hs {y : ChartPoint} (hy : y ∈ slab s ∩ W) : B.product.k y = k n g y := by
    rw [e.second hy]
    exact (NormalSlab.coefficients_self (fun x => B.product.k (y.1,x)) x y.2).symm
  have h₁ := (e.block.k_smooth.contDiffAt (e.block.isOpen.mem_nhds hzW)).contDiffWithinAt
    (s := slab s)
  refine h₁.congr_of_eventuallyEq ?_ (hs ⟨hz,hzW⟩)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (e.block.isOpen.mem_nhds hzW)]
    with y hy hy'
  exact hs ⟨hy,hy'⟩

theorem ds_kk (hz : z ∈ slab s) (l i j : Fin 3) :
    B.ds (B.kk i j) l z = -B.d B.spatial (l,(i,0,j.succ)) z := by
  have he : EqOn (B.kk i j) (fun y => -B.spatial (i,0,j.succ) y) (slab s) :=
    fun _ hy => B.kk_eq hy i j
  rw [ds,fderivWithin_congr he (he hz)]
  have h := fderivWithin_fun_neg (𝕜 := ℝ) (f := B.spatial (i,0,j.succ)) (B.unique z hz)
  rw [h]
  rfl

/-- The entries of the leaf derivative of the second form. -/
def dkk (l i j : Fin 3) (z : ChartPoint) : ℝ :=
  -B.d B.spatial (l,(i,0,j.succ)) z - ∑ m : Fin 3, B.A l.succ z m.succ i.succ * B.kk m j z -
    ∑ m : Fin 3, B.A l.succ z m.succ j.succ * B.kk i m z

/-- The leaf derivative of the second form in the adapted frame. -/
theorem covariant_entries {t : ℝ} (ht : t ∈ Icc 0 s) (x : X) (l i j : Fin 3) :
    DivCurl.tensorThree (B.leafFrame (z := (t,x)) ⟨ht,mem_univ _⟩)
      (Tensor.covariantDerivative Initial.basis (B.leaf_riemannian ht).toSmoothMetric
        (B.leafK t) x) l i j = B.dkk l i j (t,x) := by
  refine (B.form_entries B.second_smooth ht x l i j).trans ?_
  rw [dentry,dkk,← B.kk_eq_entry,B.ds_kk ⟨ht,mem_univ _⟩]

end Second

end Curvature.Optical.Lapse.Data
