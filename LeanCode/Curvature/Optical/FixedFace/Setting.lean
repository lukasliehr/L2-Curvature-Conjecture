import Curvature.Optical.FixedFace.Ambient
import Curvature.Optical.Lapse.Leaf.Commutator
import Curvature.Optical.ReferenceCut.Result

/-!
# The provisional lapse data on a manifold with time faces

For `st:fm109-2:fixed-face-data`. The provisional metric on `[0,S] × ℝ³` is a vacuum metric on the
product manifold over the closed interval, whose time faces are part of the manifold. The adapted
frame of the data completes it to a connection setting. Its connection coefficients and second
form are the ones of the data in Cartesian coordinates, the caps included.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology Matrix.Norms.L2Operator
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace

open Angular (Space)
open Bel (ChartPoint ChartSpace)
open Chart (Form)
open Connection (sign)
open NormalData (Event Mat)
open NormalizedPhase (Product)
open NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model
local notation "S₃" => 𝓘(ℝ,Space)

section Matrix

/-- The coefficient matrix of a form on ℝ³. -/
def coefMatrix : Form Space →ₗ[ℝ] Mat where
  toFun F := .of fun i k => F (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem form_coef (F : Form Space) : NormalizedPhase.form (coefMatrix F) = F := by
  ext v w
  rw [NormalizedPhase.form_apply,NormalData.bilinear_eq]
  have h (z : Space) : z = ∑ i, z i • (EuclideanSpace.single i 1 : Space) := by
    simpa using ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr z).symm
  conv_rhs => rw [h v,h w]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,dotProduct,Matrix.mulVec,
    Finset.mul_sum,coefMatrix,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

end Matrix

variable {S Λ η : ℝ} (B : Lapse.Data S Λ η)

theorem smooth_of {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ChartPoint → F}
    (hf : Bel.ChartSmooth (Lapse.slab S) f) : Slab.Smooth (Icc 0 S) f := fun z hz => by
  obtain ⟨g,D,ho,hzD,hg,he⟩ := hf z hz
  exact Slab.germ_iff.mpr ⟨D,g,ho,hzD,hg,he⟩

/-- The provisional data as a normalized product. -/
def product : Product S Λ⁻¹ (Icc 0 S) where
  time := ⟨B.time.1,B.time.2⟩
  lower := inv_pos.mpr (zero_lt_one.trans_le B.one)
  interval := .inl rfl
  n := B.n
  g z := coefMatrix (B.g z)
  smooth_n := smooth_of B.smooth_n
  smooth_g z hz := (smooth_of B.smooth_g z hz).postcomp hz isOpen_univ (mem_univ _)
    (LinearMap.toContinuousLinearMap coefMatrix).contDiff.contDiffOn
  lapse t ht x := ⟨(B.lapse (t,x) ⟨ht,mem_univ _⟩).1,
    (B.lapse (t,x) ⟨ht,mem_univ _⟩).2.trans one_le_two⟩
  symmetric t ht x := by
    ext i k
    exact B.symmetric (t,x) ⟨ht,mem_univ _⟩ _ _
  metric_lower t ht x v := by
    rw [← NormalizedPhase.form_apply,form_coef]
    exact (B.comparison (t,x) ⟨ht,mem_univ _⟩ v).1

theorem product_h : (product B).h = B.g := funext fun _ => form_coef _

theorem product_metric : (product B).metric = B.metric := by
  funext z
  rw [Product.metric,product_h]
  rfl

theorem product_Γ : (product B).Γ = B.Γ := by
  funext z
  rw [Product.Γ,product_metric]
  rfl

theorem product_cov (Y : ChartPoint → ChartPoint) : (product B).cov Y = B.derivative Y := by
  funext z
  rw [Product.cov,product_Γ]
  rfl

theorem product_curvature : Ambient.curvature (product B) = B.curvature := by
  funext z
  rw [Ambient.curvature,product_Γ]
  rfl

/-- The closed slab as a manifold with time faces. -/
abbrev Carrier := (product B).domain × Space

/-- The spacetime metric on the manifold. -/
abbrev metric := (product B).field

/-- The time function on the manifold. -/
abbrev clock := (product B).clock

variable {B} in
theorem mem_slab (q : Carrier B) : incl q ∈ Lapse.slab S := incl_mem q

/-- The point of the manifold over a point of the slab, extended to all times. -/
def point (z : ChartPoint) : Carrier B := (⟨projIcc 0 S B.time.1.le z.1,Subtype.property _⟩,z.2)

variable {B} in
theorem incl_point {z : ChartPoint} (hz : z ∈ Lapse.slab S) : incl (point B z) = z :=
  Prod.ext (congrArg Subtype.val (projIcc_of_mem B.time.1.le hz.1)) rfl

theorem metric_apply (q : Carrier B) (u v : TangentSpace A q) :
    metric B q u v = B.metric (incl q) (dι q u) (dι q v) := by
  rw [Product.field_apply,product_metric]

/-- The components of a tangent vector determine it. -/
def pull (q : Carrier B) : ChartPoint ≃L[ℝ] TangentSpace A q := (incl_invertible q).choose.symm

@[simp] theorem dι_pull (q : Carrier B) (X : ChartPoint) : dι q (pull B q X) = X := by
  have h := (incl_invertible q).choose_spec
  conv_lhs => rw [← h]
  exact (incl_invertible q).choose.apply_symm_apply X

theorem pull_dι (q : Carrier B) (v : TangentSpace A q) : pull B q (dι q v) = v :=
  (incl_invertible q).injective (dι_pull B q _)

/-- The Levi-Civita derivative of the manifold is the one of the data. -/
theorem connection {Y : ∀ q : Carrier B, TangentSpace A q} {F : ChartPoint → ChartPoint}
    (hF : Slab.Smooth (Icc 0 S) F) (hY : ∀ q, dι q (Y q) = F (incl q)) (q : Carrier B)
    (v : TangentSpace A q) :
    dι q ((product B).lorentzian.toSmoothMetric.vectorDerivative Y q v) =
      B.derivative F (incl q) (dι q v) := by
  rw [Ambient.connection hF hY,product_cov]

/-- The curvature of the manifold is the one of the data. -/
theorem four (q : Carrier B) (u v z w : TangentSpace A q) :
    (product B).lorentzian.toSmoothMetric.four q u v z w =
      B.four (incl q) (dι q u) (dι q v) (dι q z) (dι q w) := by
  rw [Ambient.four,product_curvature,product_metric]
  rfl

theorem vacuum : (product B).lorentzian.toSmoothMetric.Vacuum := by
  refine Ambient.vacuum (ε := sign) Connection.sign_mul B.frame (fun z hz i j => ?_)
    fun z hz X Y => ?_
  · rw [product_metric]
    exact B.ortho z hz i j
  · rw [product_curvature,product_metric]
    exact B.vacuum z hz X Y

theorem smooth_T : Slab.Smooth (Icc 0 S) B.T := fun z hz =>
  (smooth_of B.smooth_n z hz).postcomp (a := fun r : ℝ => ((r⁻¹,0) : ChartPoint)) hz isOpen_ne
    (B.n_pos hz).ne' ((contDiffOn_id.inv fun _ h => h).prodMk contDiffOn_const)

theorem normal_eq (q : Carrier B) : dι q (normal A (metric B) (clock B) q) = B.T (incl q) :=
  Product.normal_eq q

theorem lapse_eq (q : Carrier B) : lapse A (metric B) (clock B) q = B.n (incl q) :=
  Product.lapse_eq q

/-- The second form of the manifold is the one of the data. -/
theorem second (q : Carrier B) (u v : TangentSpace A q) :
    (product B).lorentzian.toSmoothMetric.secondForm (clock B) q u v =
      -B.metric (incl q) (B.derivative B.T (incl q) (dι q u)) (dι q v) := by
  rw [SmoothMetric.secondForm,metric_apply,connection B (smooth_T B) (normal_eq B)]

/-- The adapted frame of the data on the manifold. -/
def frame (q : Carrier B) : Basis (Fin 4) ℝ (TangentSpace A q) :=
  (B.frame (incl q)).map (pull B q).toLinearEquiv

@[simp] theorem dι_frame (q : Carrier B) (i : Fin 4) : dι q (frame B q i) = B.e i (incl q) := by
  rw [show frame B q i = pull B q (B.frame (incl q) i) from Basis.map_apply _ _ _,dι_pull]
  rfl

section Levels

open Temporal (Leaf inclusion)
open ReferenceCut (leafCharts leafManifold)
open NormalizedPhase.Product (cutClock)

attribute [local instance] leafCharts leafManifold

theorem levels : Connection.HasLevels A (clock B) := by
  rintro _ ⟨p,rfl⟩
  exact ⟨Space,inferInstance,S₃,
    inferInstanceAs (ChartedSpace Space
      (Leaf (product B).domain (cutClock (product B).domain) p.1)),
    inferInstanceAs (IsManifold S₃ ∞
      (Leaf (product B).domain (cutClock (product B).domain) p.1)),
    ((product B).cut_level (K := (product B).domain) Subset.rfl p.1).1⟩

end Levels

/-- The provisional data as a connection setting on the manifold with time faces. -/
def setting : Connection.Setting A (metric B) (clock B) where
  dim := (product B).temporal.dimension
  atlas := transitions
  metric := (product B).lorentzian
  orientation := (product B).orientation
  clock := (product B).smooth_clock
  timelike := (product B).temporal.timelike
  past := (product B).temporal.negative_gradient_future
  levels := levels B
  frame := frame B
  orthonormal q i j := by
    refine (metric_apply B q _ _).trans ?_
    rw [dι_frame,dι_frame]
    exact B.ortho _ (mem_slab q) i j
  first q := (incl_invertible q).injective (by
    rw [normal_eq,dι_frame]
    exact B.adapted _ (mem_slab q))
  smooth i := Ambient.smooth_field (smooth_of (B.smooth_e i)) fun q => dι_frame B q i
  maximal q := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (B.maximal _ (mem_slab q))
    refine (second B q _ _).trans ?_
    rw [dι_frame,B.e_succ (mem_slab q),← B.k_pair]
    rfl

theorem setting_metric : (setting B).metric = (product B).lorentzian := rfl

end Curvature.Optical.FixedFace
