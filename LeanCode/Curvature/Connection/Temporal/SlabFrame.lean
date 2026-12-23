import Curvature.Connection.Temporal.NormalProduct
import Curvature.Coulomb.Data.FrameSetting
import Curvature.Geometry.SlabMetric.Curvature

/-!
# The connection setting of a slab with an orthonormal frame

For `st:fd038-2:normal`. Let `-n² dt² + h` be a smooth metric on `J × ℝ³` for a time interval J
with any of its caps. If the slices are maximal, a smooth orthonormal frame of the slices together
with `T = n⁻¹ ∂_t` gives an adapted-frame setting on the slab. The inclusion of the slab is a
product chart for it.
-/

open Filter Module Set Manifold IsManifold Matrix
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Connection.Temporal

open Harmonic (X)
open Chart (Form)
open Bel (ChartSmooth)
open Coulomb (Leaf.metric Leaf.adapted Leaf.adapted_apply Leaf.adapted_lorentz Leaf.lift
  Leaf.dι_lift Leaf.lift_slice Leaf.lift_smooth Leaf.T_smooth)
open Optical
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock cut_clock)
open Sobolev (axis)

local notation "A" => Optical.NormalizedPhase.Interval.model

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {J : Time.Domain}

theorem slab_chart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {I : Set ℝ}
    {f : Event → F} : Slab.Smooth I f ↔ ChartSmooth (Slab.side I X) f :=
  forall₂_congr fun _ _ => Slab.germ_iff.trans
    ⟨fun ⟨U,g,ho,hz,hg,he⟩ => ⟨g,U,ho,hz,hg,he⟩,fun ⟨g,U,ho,hz,hg,he⟩ => ⟨U,g,ho,hz,hg,he⟩⟩

theorem inclusion_etale : ProductSlab.Etale A 𝓘(ℝ,Event) (incl : J × X → Event) where
  dim := rfl
  smooth := incl_smooth
  extensions p a b hp _ := by
    refine ⟨bwd a,univ,isOpen_univ,mem_univ _,(bwd_smooth a).contDiffOn,fun _ _ _ => ?_,
      fun q hq _ => ?_⟩
    · rw [extChartAt_model_space_eq_id]
      exact mem_univ _
    · rw [bwd_chart hq,extChartAt_model_space_eq_id]
      rfl
  invertible := incl_invertible

theorem inclusion_range : range (incl : J × X → Event) = Slab.side J.carrier X := by
  ext z
  exact ⟨by rintro ⟨q,rfl⟩; exact incl_mem q,fun hz => ⟨(⟨z.1,hz.1⟩,z.2),rfl⟩⟩

variable (P : SlabMetric J)

/-- The second form `k(v,w) = -𝐠(D_v T,w)` of the slices, with the Levi-Civita connection D of
the spacetime metric. -/
def shape (p : Event) : Form X :=
  pullForm (ContinuousLinearMap.inr ℝ ℝ X) (-((P.metric p).comp (P.cov P.T p)))

theorem shape_apply (p : Event) (v w : X) :
    shape P p v w = -P.metric p (P.cov P.T p ((0:ℝ),v)) ((0:ℝ),w) := rfl

/-- The trace `g^{ab} k_{ab}`. -/
def shapeTrace (p : Event) : ℝ :=
  ∑ a, ∑ b, (entriesL (P.h p))⁻¹ a b * shape P p (axis a) (axis b)

theorem smooth_T : Slab.Smooth J.carrier P.T := slab_chart.mpr
  (((slab_chart.mp P.smooth_n).inv fun _ hz => (P.n_pos hz).ne').pair (.const 0))

theorem shape_manifold (q : J × X) (u v : TangentSpace A q) :
    P.lorentzian.toSmoothMetric.secondForm (cutClock J) q u v =
      -P.metric (incl q) (P.cov P.T (incl q) (dι q u)) (dι q v) := by
  rw [SmoothMetric.secondForm,SlabMetric.field_apply]
  exact congrArg (fun x => -P.metric (incl q) x (dι q v))
    (SlabMetric.connection (smooth_T P) P.normal_eq q u)

/-- A smooth orthonormal frame of the slices. -/
structure SlabFrame (E : Fin 3 → Event → X) : Prop where
  smooth : ∀ i, Slab.Smooth J.carrier (E i)
  orthonormal : ∀ p ∈ P.slab, ∀ i j, P.h p (E i p) (E j p) = if i = j then 1 else 0

variable {P} {E : Fin 3 → Event → X}

/-- The trace of the second form in the frame. -/
theorem SlabFrame.trace (h : SlabFrame P E) {p : Event} (hp : p ∈ P.slab) :
    ∑ i, shape P p (E i p) (E i p) = shapeTrace P p := by
  let e : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a j => E j p a
  have hc (B : Form X) (i j : Fin 3) : (eᵀ * entriesL B * e) i j = B (E i p) (E j p) := by
    rw [entries_form,Matrix.mul_assoc]
    rfl
  have ho : eᵀ * entriesL (P.h p) * e = 1 := by
    ext i j
    rw [hc,h.orthonormal p hp,Matrix.one_apply]
  have hi := Elliptic.ScalarChart.frame_inverse ho
  have hs : ((entriesL (P.h p))⁻¹).IsSymm := by
    rw [← hi]
    exact Matrix.isSymm_mul_transpose_self e
  have ht : (eᵀ * entriesL (shape P p) * e).trace =
      ((entriesL (P.h p))⁻¹ * entriesL (shape P p)).trace := by
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,hi]
  have hl : ∑ i, shape P p (E i p) (E i p) = (eᵀ * entriesL (shape P p) * e).trace :=
    Finset.sum_congr rfl fun i _ => (hc _ i i).symm
  rw [hl,ht,Matrix.trace_mul_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hs.apply a b,mul_comm]
  rfl

theorem SlabFrame.leaf (h : SlabFrame P E) (r : J) :
    Coulomb.Frame (Leaf.metric P r) fun i x => E i (r.val,x) where
  smooth i := (contMDiffOn_vectorSpace_iff_contDiffOn (V := fun x : X => E i (r.val,x))).mpr
    (leaf_smooth (slab_chart.mp (h.smooth i)) fun x => ⟨r.property,mem_univ x⟩).contDiffOn
  orthonormal x i j := h.orthonormal _ ⟨r.property,mem_univ x⟩ i j

/-- The basis `(T,E₁,E₂,E₃)`. -/
def SlabFrame.basis (h : SlabFrame P E) (q : J × X) : Basis (Fin 4) ℝ (TangentSpace A q) :=
  Leaf.adapted P q.1 (h.leaf q.1) q.2

theorem SlabFrame.basis_zero (h : SlabFrame P E) (q : J × X) :
    h.basis q 0 = normal A P.field (cutClock J) q :=
  Leaf.adapted_apply P q.1 (h.leaf q.1) q.2 0

theorem SlabFrame.basis_succ (h : SlabFrame P E) (q : J × X) (i : Fin 3) :
    h.basis q i.succ = Leaf.lift (E i) q :=
  (Leaf.adapted_apply P q.1 (h.leaf q.1) q.2 i.succ).trans (Leaf.lift_slice (E i) q.1 q.2).symm

/-- The metric and the frame `(T,E)` give the connection setting through the caps. -/
def SlabFrame.setting (h : SlabFrame P E) (hm : ∀ p ∈ P.slab, shapeTrace P p = 0) :
    Setting A P.field (cutClock J) where
  dim := P.temporal.dimension
  atlas := transitions
  metric := P.lorentzian
  orientation := P.temporal.orientation
  clock := cut_clock
  timelike := P.timelike
  past := P.temporal.negative_gradient_future
  levels := ProductSlab.product_levels J
  frame := h.basis
  orthonormal q := Leaf.adapted_lorentz P q.1 (h.leaf q.1) q.2
  first := h.basis_zero
  smooth i := by
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [show (fun q => h.basis q 0) = normal A P.field (cutClock J) from funext h.basis_zero]
      exact Leaf.T_smooth P
    · rw [show (fun q => h.basis q i.succ) = Leaf.lift (E i) from
        funext fun q => h.basis_succ q i]
      exact Leaf.lift_smooth (h.smooth i)
  maximal q := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      ((h.trace (incl_mem q)).trans (hm _ (incl_mem q)))
    rw [h.basis_succ]
    refine (shape_manifold P q _ _).trans ?_
    rw [Leaf.dι_lift]
    rfl

/-- The inclusion of the slab is a product chart. -/
def SlabFrame.chart (h : SlabFrame P E) (hm : ∀ p ∈ P.slab, shapeTrace P p = 0) :
    ProductChart (h.setting hm) P.slab where
  map := incl
  etale := inclusion_etale
  embedding := incl_embedding
  range_eq := inclusion_range
  unique := P.unique
  clock _ := rfl
  n := P.n
  h := P.h
  frame := E
  smooth_n := slab_chart.mp P.smooth_n
  smooth_h := slab_chart.mp P.smooth_h
  smooth_frame i := slab_chart.mp (h.smooth i)
  n_pos := P.n_pos
  h_symm := P.h_symm
  h_pos := P.h_pos
  metric _ u v := SlabMetric.field_apply u v
  frame_eq i q := (congrArg (dι q) (h.basis_succ q i)).trans (Leaf.dι_lift (E i) q)

end Curvature.Connection.Temporal
