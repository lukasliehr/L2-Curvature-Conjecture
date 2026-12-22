import Curvature.Optical.ClosedData.Metric
import Curvature.Optical.NormalRays.Coefficient

/-!
# Normal products

The coefficients in Definition `st:fd119-1:phase`. A normal product is the slab
`I × ℝ³` with metric `-n²dt² + g`. All coefficients are total representatives, used
only on `Slab.side I Space`. The differential within this set includes the time
direction at both time faces, so the coordinate formula for the connection is the one of
`st:coarea:conventions` (C1), with no separate treatment of a face.
-/

open Filter Set
open scoped ContDiff Topology Matrix Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.NormalizedPhase

open Angular (Space)
open NormalData (Mat Event Window)
open Chart (Form Lin)

section Form

/-- The bilinear form of a matrix in Cartesian coordinates. -/
def form (A : Mat) : Form Space :=
  ∑ i, ∑ k, A i k • (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).smulRight
    (EuclideanSpace.proj (𝕜 := ℝ) k : Space →L[ℝ] ℝ)

theorem form_apply (A : Mat) (v w : Space) : form A v w = NormalData.bilinear A v w := by
  rw [NormalData.bilinear_eq,form]
  simp only [sum_apply,smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul,
    dotProduct,Matrix.mulVec,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  change A i k * (v i * w k) = v i * (A i k * w k)
  ring

theorem contDiff_form : ContDiff ℝ ∞ form := by
  refine ContDiff.sum fun i _ => ContDiff.sum fun k _ => ?_
  let L : Mat →ₗ[ℝ] ℝ := Matrix.entryLinearMap ℝ ℝ i k
  exact (LinearMap.toContinuousLinearMap L).contDiff.smul contDiff_const

end Form

/-- A normal product over `I = [0,τ]` or `[0,τ)` with metric lower bound m. -/
structure Product (τ m : ℝ) (I : Set ℝ) where
  time : 0 < τ ∧ τ ≤ 1
  lower : 0 < m
  interval : I = Icc 0 τ ∨ I = Ico 0 τ
  n : Event → ℝ
  g : Event → Mat
  smooth_n : Slab.Smooth I n
  smooth_g : Slab.Smooth I g
  lapse : ∀ t ∈ I, ∀ x, n (t,x) ∈ Icc (1/2 : ℝ) 2
  symmetric : ∀ t ∈ I, ∀ x, (g (t,x)).IsSymm
  metric_lower : ∀ t ∈ I, ∀ x v, m * ‖v‖^2 ≤ NormalData.bilinear (g (t,x)) v v

namespace Product

variable {τ m : ℝ} {I : Set ℝ} (P : Product τ m I)

/-- The set of points of the product. -/
abbrev slab (_ : Product τ m I) : Set Event := Slab.side I Space

include P in
theorem window : Window 1 I := ⟨τ,P.time.1,P.time.2,P.interval⟩

/-- The slice metric. -/
def h (p : Event) : Form Space := form (P.g p)

/-- The spacetime metric `-n²dt² + g`. -/
def metric (p : Event) : Form Event := ClosedData.productForm (P.n p) (P.h p)

/-- The future unit normal `n⁻¹∂_t`. -/
def T (p : Event) : Event := ((P.n p)⁻¹,0)

/-- The connection coefficients, by the Koszul formula within the slab. -/
def Γ (p : Event) : Lin Event (Lin Event Event) :=
  (ContinuousLinearMap.compL ℝ Event (Lin Event ℝ) Event (P.metric p).inverse).comp
    (Chart.koszul (fderivWithin ℝ P.metric P.slab p))

/-- The covariant derivative `X ↦ D_X Y` of the spacetime metric at p. -/
def cov (Y : Event → Event) (p : Event) : Lin Event Event :=
  fderivWithin ℝ Y P.slab p + (P.Γ p).flip (Y p)

/-- The slice gradient of a function on the slab. -/
def slope (f : Event → ℝ) (p : Event) : Space :=
  (P.h p).inverse (fderiv ℝ (fun x => f (p.1,x)) p.2)

/-- The acceleration `a = ∇log n`. -/
def a (p : Event) : Space := P.slope (fun q => Real.log (P.n q)) p

/-- The pairing `g(D_X Y,Z)` for slice vectors X and Z. -/
def second (Y : Event → Event) (p : Event) : Form Space :=
  ((ContinuousLinearMap.inr ℝ ℝ Space).precomp ℝ).comp
    ((P.metric p).comp ((P.cov Y p).comp (.inr ℝ ℝ Space)))

/-- The second form `k(X,Y) = -g(D_X T,Y)` of the slice. -/
def k (p : Event) : Form Space := -P.second P.T p

/-- The length of a slice vector. -/
def length (p : Event) (v : Space) : ℝ := √(P.h p v v)

theorem metric_apply (p u v : Event) :
    P.metric p u v = -(P.n p)^2 * u.1 * v.1 + P.h p u.2 v.2 :=
  ClosedData.productForm_apply _ _ _ _

theorem cov_apply (Y : Event → Event) (p X : Event) :
    P.cov Y p X = fderivWithin ℝ Y P.slab p X + P.Γ p X (Y p) := rfl

theorem second_apply (Y : Event → Event) (p : Event) (X Z : Space) :
    P.second Y p X Z = P.metric p (P.cov Y p (0,X)) (0,Z) := rfl

theorem k_apply (p : Event) (X Y : Space) :
    P.k p X Y = -P.metric p (P.cov P.T p (0,X)) (0,Y) := rfl

theorem unique : UniqueDiffOn ℝ P.slab :=
  Slab.unique P.window.interval P.window.nontrivial

theorem h_form (p : Event) (v w : Space) : P.h p v w = NormalData.bilinear (P.g p) v w :=
  form_apply _ _ _

variable {p : Event} (hp : p ∈ P.slab)
include hp

theorem n_pos : 0 < P.n p := (by norm_num : (0:ℝ) < 1/2).trans_le (P.lapse _ hp.1 p.2).1

theorem h_symm (v w : Space) : P.h p v w = P.h p w v := by
  rw [h_form,h_form]
  exact NormalData.bilinear_symm (P.symmetric _ hp.1 p.2) v w

theorem h_lower (v : Space) : m * ‖v‖^2 ≤ P.h p v v := by
  rw [h_form]
  exact P.metric_lower _ hp.1 p.2 v

theorem h_pos (v : Space) (hv : v ≠ 0) : 0 < P.h p v v :=
  (mul_pos P.lower (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (P.h_lower hp v)

theorem h_nonneg (v : Space) : 0 ≤ P.h p v v :=
  (mul_nonneg P.lower.le (sq_nonneg _)).trans (P.h_lower hp v)

theorem h_invertible : (P.h p).IsInvertible := by
  refine Chart.Form.invertible_of_injective fun u v huv => ?_
  by_contra hne
  have he : P.h p (u-v) = 0 := by rw [map_sub,huv,sub_self]
  have hz := P.h_pos hp (u-v) (sub_ne_zero.mpr hne)
  rw [he,zero_apply] at hz
  exact hz.false

/-- The slice gradient is dual to the spatial differential. -/
theorem slope_pair (f : Event → ℝ) (v : Space) :
    P.h p (P.slope f p) v = fderiv ℝ (fun x => f (p.1,x)) p.2 v := by
  rw [slope,(P.h_invertible hp).self_apply_inverse]

theorem metric_symm (u v : Event) : P.metric p u v = P.metric p v u := by
  rw [metric_apply,metric_apply,P.h_symm hp u.2]
  ring

theorem metric_invertible : (P.metric p).IsInvertible :=
  ClosedData.productForm_invertible (P.n_pos hp) (P.h_pos hp)

theorem T_pair (X : Event) : P.metric p (P.T p) X = -(P.n p * X.1) := by
  have hn := (P.n_pos hp).ne'
  rw [metric_apply,T,map_zero,zero_apply,add_zero]
  field_simp

theorem T_unit : P.metric p (P.T p) (P.T p) = -1 := by
  rw [P.T_pair hp,T,mul_inv_cancel₀ (P.n_pos hp).ne']

omit hp in
theorem slice_pair (p : Event) (v w : Space) : P.metric p (0,v) (0,w) = P.h p v w := by
  rw [metric_apply]
  simp

omit hp

theorem smooth_n_on : ContDiffOn ℝ ∞ P.n P.slab := P.smooth_n.smooth

theorem smooth_h : ContDiffOn ℝ ∞ P.h P.slab := contDiff_form.comp_contDiffOn P.smooth_g.smooth

theorem smooth_metric : ContDiffOn ℝ ∞ P.metric P.slab :=
  ClosedData.productForm_smooth P.smooth_n_on P.smooth_h

theorem smooth_T : ContDiffOn ℝ ∞ P.T P.slab :=
  (P.smooth_n_on.inv fun _ hp => (P.n_pos hp).ne').prodMk contDiffOn_const

theorem dense : P.slab ⊆ closure (interior P.slab) := by
  have hi : closure (Ioo 0 τ) = Icc 0 τ := closure_Ioo P.time.1.ne
  have hs : Ioo 0 τ ⊆ interior I := by
    refine interior_maximal ?_ isOpen_Ioo
    obtain h | h := P.interval <;> rw [h]
    exacts [Ioo_subset_Icc_self,Ioo_subset_Ico_self]
  have hc : I ⊆ Icc 0 τ := by
    obtain h | h := P.interval <;> rw [h]
    exact Ico_subset_Icc_self
  intro p hp
  rw [slab,Slab.side,interior_prod_eq,interior_univ,closure_prod_eq,closure_univ]
  exact ⟨closure_mono hs (hi.symm ▸ hc hp.1),mem_univ _⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Event → F}

/-- Spatial derivatives within the slab are the ordinary derivatives on the slices. -/
theorem slice_deriv (hf : DifferentiableWithinAt ℝ f P.slab p) (hp : p ∈ P.slab) :
    HasFDerivAt (fun x => f (p.1,x))
      ((fderivWithin ℝ f P.slab p).comp (.inr ℝ ℝ Space)) p.2 := by
  have h := hf.hasFDerivWithinAt.comp (f := fun x => (p.1,x)) (s := univ) p.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2).hasFDerivWithinAt fun x _ => ⟨hp.1,mem_univ _⟩
  exact hasFDerivWithinAt_univ.mp h

/-- The first component of the differential is the one-sided time derivative. -/
theorem time_deriv (hf : DifferentiableWithinAt ℝ f P.slab p) :
    HasDerivWithinAt (fun s => f (s,p.2)) (fderivWithin ℝ f P.slab p (1,0)) I p.1 := by
  have h := hf.hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s : ℝ => (s,p.2)) (s := I) p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)).hasDerivWithinAt
    fun s hs => ⟨hs,mem_univ _⟩
  exact h

end Product

end Curvature.Optical.NormalizedPhase
