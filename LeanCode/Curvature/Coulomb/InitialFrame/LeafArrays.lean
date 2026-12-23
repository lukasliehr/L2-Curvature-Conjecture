import Curvature.Coulomb.InitialFrame.ConnectionArray
import Curvature.Coulomb.InitialFrame.ChartDatum
import Curvature.Coulomb.Data.Rotation

/-!
# Arrays on a leaf of a normal chart

For Proposition `st:preliminaries:reference-initial:bounds`. On a leaf of a vacuum normal chart with
an adapted frame `e` the lowered entries of `A` are the rotational connection of the leaf evaluated
on `e_l` and the boosts `k(e_l,e_j)`. If `e(0)` is the canonical frame `f₀`, they are the entries of
the initial frame lemma. For arrays of smooth scalar entries the first and the second frame
derivatives are bounded by the coordinate derivatives, with the exponents `(3,6,2)`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold Function
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.InitialFrame

open Bel (ChartSmooth)
open Connection (Setting)
open Connection.Temporal (VacuumChart SlabFrame leaf_smooth)
open Connection.Temporal.LeafEquation (scalar_product exponents)
open Connection.Temporal.VacuumChart (setting setting_fields)
open Elliptic.ReferenceChart (Pair Entries classicalD Orthonormal connection_entry)
open Elliptic.ScalarChart (Metric)
open Harmonic (X)
open Initial (leafGram leafSecond startTime)
open Initial.TemporalBound (frameMatrix frame_smooth frame_orthonormal first_sum second_sum
  root_sum array_sum gradient_sum)
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval (incl slice)
open Sobolev (axis classicalGradient)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "I" => 𝓘(ℝ, X)

/-! ### The entries of the connection -/

section Connection

variable {V : VacuumChart} {E : Fin 3 → Event → X} (h : SlabFrame V.space E) (r : V.J) (x : X)

/-- The rotational entries `(A_l)_{ij} = g(∇_{e_l} e_j, e_i)` of the leaf. -/
theorem leaf_rotation (l i j : Fin 3) :
    Connection.lower ((setting h).A l.succ (r,x)) i.succ j.succ =
      rotational (Leaf.riemannian V.space r).toSmoothMetric (fun i y => E i (r.val,y)) x
        (fun _ => E l (r.val,x)) i j := by
  have hd := Leaf.derivative_lift V.space r x (h.smooth j) (E l (r.val,x))
  have hp := Leaf.push_pair V.space r x
    (Leaf.nabla V.space r (fun y => E j (r.val,y)) x (E l (r.val,x))) (E i (r.val,x))
  have hn := Leaf.push_normal V.space r x (E i (r.val,x))
  have he (m : Fin 3) : (setting h).e m.succ (slice r x) = Leaf.push r x (E m (r.val,x)) :=
    (h.basis_succ (slice r x) m).trans (Leaf.lift_slice (E m) r x)
  have hf : (setting h).e j.succ = Leaf.lift (E j) := funext fun q => h.basis_succ q j
  refine ((setting h).lower_Aform (slice r x) _ i.succ j.succ).trans ?_
  change V.space.field (slice r x) (V.space.lorentzian.toSmoothMetric.vectorDerivative
    ((setting h).e j.succ) (slice r x) ((setting h).e l.succ (slice r x)))
      ((setting h).e i.succ (slice r x)) = _
  rw [hf, he, he, hd, map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, hp, hn, smul_zero,
    sub_zero]
  rfl

/-- The time row `(A_l)_{0j} = k(e_l,e_j)`. -/
theorem leaf_boost (l j : Fin 3) : Connection.lower ((setting h).A l.succ (r,x)) 0 j.succ =
    Leaf.k V.space r x ![E l (r.val,x), E j (r.val,x)] :=
  (((setting h).boost_entries (r,x) l j).2.2.2.2.1.trans
    ((setting_fields h (r,x)).2.2.2.2 l j)).trans
      (Initial.leaf_second V.space r x (E l (r.val,x)) (E j (r.val,x))).symm

/-- With `e(0) = f₀` the entries of `A` at zero are those of the initial frame lemma. -/
theorem spatial_initial (hE : ∀ i x, E i (0,x) = initialFrame (chartMetric V) i x) :
    (setting h).spatialEntries (startTime V,x) =
      connectionArray (chart_riemannian V) (chartSecond V) x := by
  have hf : (fun i y => E i ((startTime V).val,y)) = initialFrame (chartMetric V) :=
    funext fun i => funext fun y => hE i y
  refine PiLp.ext fun q => ?_
  obtain ⟨l, ⟨⟨a, b⟩, hab⟩⟩ := q
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.pos_iff_ne_zero.mp ((Fin.zero_le a).trans_lt hab))
  change Connection.lower ((setting h).A l.succ (startTime V,x)) a j.succ =
    connectionMatrix (chart_riemannian V) (chartSecond V) l x a j.succ
  refine Fin.cases ?_ (fun i => ?_) a
  · refine (leaf_boost h (startTime V) x l j).trans ?_
    rw [connectionMatrix_time]
    exact congrArg₂ (fun v w : X => chartSecond V x ![v, w]) (hE l x) (hE j x)
  · refine (leaf_rotation h (startTime V) x l i j).trans ?_
    rw [connectionMatrix_rotation, hf]
    exact congrArg (fun v : X => rotational (chart_riemannian V).toSmoothMetric
      (initialFrame (chartMetric V)) x (fun _ => v) i j) (hE l x)

omit h r x in
theorem frame_initial (hE : ∀ i x, E i (0,x) = initialFrame (chartMetric V) i x) :
    frameMatrix E 0 = fun x => frameArray fun j => initialFrame (chartMetric V) j x := by
  funext x
  ext a j
  exact congrArg (fun v : X => v a) (hE j x)

end Connection

/-! ### Frame derivatives of a function -/

section Frame

variable {g e : X → Mat₃} (hg : Metric g) (he : ContDiff ℝ ∞ e) (ho : Orthonormal g e)
  {u : X → ℝ} (hu : ContDiff ℝ ∞ u)
include hg ho

theorem frame_pointwise (x : X) : ‖classicalD e u x‖ ≤ 2 * ‖classicalGradient u x‖ := by
  have hr : √2 ≤ (2:ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [← Elliptic.ReferenceChart.read_classical]
  exact (hg.read_bounds ho (classicalGradient u) x).2.trans
    (mul_le_mul_of_nonneg_right hr (norm_nonneg _))

include he hu in
/-- The second frame derivatives of a smooth function, with the exponents `(3,6,2)`. -/
theorem frame_second_two : eLpNorm (classicalD e (classicalD e u)) 2 volume ≤
    2 * eLpNorm (classicalGradient (classicalGradient u)) 2 volume +
      2 * (eLpNorm (classicalGradient e) 3 volume * eLpNorm (classicalGradient u) 6 volume) := by
  have hr : √2 ≤ (2:ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h₁ := Elliptic.ScalarChart.smooth_gradient hu
  have h₀ : ContDiffOn ℝ 1 (classicalGradient u) ((⊤ : Elliptic.Region) : Set X) :=
    ((Elliptic.classicalGradient_smooth hu).of_le (by simp)).contDiffOn
  have h₂ : Elliptic.WeakGradient ⊤ (classicalGradient u)
      (classicalGradient (classicalGradient u)) :=
    ⟨(Sobolev.hasWeakDeriv_of_contDiffOn h₀ (axis 0)).source,
      fun i => Sobolev.hasWeakDeriv_of_contDiffOn h₀ (axis i)⟩
  have hd := (Elliptic.ReferenceChart.dd_classical he hu).symm.trans
    (Connection.Temporal.FrameDerivatives.dd_eq he h₁ h₂)
  have cG : Continuous (classicalGradient u) := (Elliptic.classicalGradient_smooth hu).continuous
  have cH : Continuous (classicalGradient (classicalGradient u)) :=
    (Elliptic.classicalGradient_smooth (Elliptic.classicalGradient_smooth hu)).continuous
  have cE : Continuous (classicalGradient e) := (Elliptic.classicalGradient_smooth he).continuous
  refine (eLpNorm_mono_ae (g := fun x => 2 * ‖classicalGradient (classicalGradient u) x‖ +
    2 * (‖classicalGradient e x‖ * ‖classicalGradient u x‖)) ?_).trans ?_
  · filter_upwards [hd] with x hx
    rw [hx]
    refine (Connection.Temporal.FrameDerivatives.second_norm (e := e) _ _ x hg ho).trans
      (le_trans ?_ (le_abs_self _))
    have := mul_nonneg (norm_nonneg (classicalGradient e x)) (norm_nonneg (classicalGradient u x))
    nlinarith
  · have hc {F : X → ℝ} : eLpNorm (fun x => 2 * F x) 2 volume = 2 * eLpNorm F 2 volume := by
      have h := eLpNorm_const_smul (2:ℝ) F 2 (volume : Measure X)
      rw [Real.enorm_eq_ofReal (by norm_num), ENNReal.ofReal_ofNat] at h
      exact h
    refine (eLpNorm_add_le (cH.norm.const_mul 2).aestronglyMeasurable
      ((cE.norm.mul cG.norm).const_mul 2).aestronglyMeasurable one_le_two).trans ?_
    rw [hc, hc, eLpNorm_norm]
    refine add_le_add_right (mul_le_mul_right ?_ _) _
    refine (scalar_product (p₁ := 3) (p₂ := 6) exponents.1 cE.norm.aestronglyMeasurable
      cG.norm.aestronglyMeasurable).trans ?_
    rw [eLpNorm_norm, eLpNorm_norm]

end Frame

/-! ### Frame derivatives of arrays -/

section Arrays

variable {V : VacuumChart} {E : Fin 3 → Event → X} (h : SlabFrame V.space E) (r : V.J)
  (hg : Metric (V.gram r)) {ι : Type*} [Fintype ι] {F : V.J × X → EuclideanSpace ℝ ι}
  {f : ι → Event → ℝ} (hF : ∀ k, (fun q => F q k) = f k ∘ incl)
  (hf : ∀ k, ChartSmooth V.space.slab (f k))

include hf in
omit [Fintype ι] in
theorem entry_leaf_smooth (k : ι) : ContDiff ℝ ∞ fun x : X => f k (r.val,x) :=
  leaf_smooth (hf k) fun x => V.mem r.property x

include hF

omit [Fintype ι] in
theorem array_entry (k : ι) : (fun x : X => F (r,x) k) = fun x : X => f k (r.val,x) :=
  funext fun x => congrFun (hF k) (r,x)

include hf

omit [Fintype ι] in
theorem array_entry_smooth (k : ι) : ContDiff ℝ ∞ fun x : X => F (r,x) k :=
  array_entry r hF k ▸ entry_leaf_smooth r hf k

include hg

/-- `|dF| ≤ 2|DF|` for an array. -/
theorem array_first (p : ℝ≥0∞) :
    eLpNorm (fun x : X => (setting h).derivArray F (r,x)) p volume ≤
      2 * eLpNorm (classicalGradient fun x : X => F (r,x)) p volume := by
  have hb := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := volume)
    (f := fun x : X => (setting h).derivArray F (r,x))
    (g := classicalGradient fun x : X => F (r,x)) (c := 2) (.of_forall fun x => by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [first_sum h r x hF hf, mul_pow,
        gradient_sum (F := fun x : X => F (r,x)) (array_entry_smooth r hF hf) x, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← mul_pow, array_entry r hF k]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
        (frame_pointwise hg (frame_orthonormal h r) x)) p
  rwa [ENNReal.ofReal_ofNat] at hb

/-- `‖dF‖_p ≤ 2 ∑ ‖DF_k‖_p` for an array. -/
theorem array_first_sum {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x : X => (setting h).derivArray F (r,x)) p volume ≤
      ∑ k, 2 * eLpNorm (classicalGradient fun x : X => F (r,x) k) p volume := by
  refine (array_first h r hg hF hf p).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_right (array_sum hp (fun k => (Elliptic.classicalGradient_smooth
    (array_entry_smooth r hF hf k)).continuous.aestronglyMeasurable) fun x => ?_) _
  exact (root_sum (norm_nonneg _) (fun _ => norm_nonneg _)
    (gradient_sum (F := fun x : X => F (r,x)) (array_entry_smooth r hF hf) x)).2

/-- `‖ddF‖₂ ≤ 2 ∑ (‖D²F_k‖₂ + ‖De‖₃ ‖DF_k‖₆)` for an array. -/
theorem array_second : eLpNorm (fun x : X => (setting h).derivArray ((setting h).derivArray F)
      (r,x)) 2 volume ≤
    ∑ k, (2 * eLpNorm (classicalGradient (classicalGradient fun x : X => F (r,x) k)) 2 volume +
      2 * (eLpNorm (classicalGradient (frameMatrix E r)) 3 volume *
        eLpNorm (classicalGradient fun x : X => F (r,x) k) 6 volume)) := by
  have hs (k : ι) := entry_leaf_smooth r hf k
  refine (array_sum one_le_two (G := fun k => classicalD (frameMatrix E r)
    (classicalD (frameMatrix E r) fun x : X => f k (r.val,x)))
    (fun k => (Elliptic.ReferenceChart.classicalD_smooth (frame_smooth h r)
      (Elliptic.ReferenceChart.classicalD_smooth (frame_smooth h r)
        (hs k))).continuous.aestronglyMeasurable) fun x => ?_).trans
      (Finset.sum_le_sum fun k _ => ?_)
  · exact (root_sum (norm_nonneg _) (fun k => norm_nonneg _) (second_sum h r x hF hf)).2
  · rw [array_entry r hF k]
    exact frame_second_two hg (frame_smooth h r) (frame_orthonormal h r) (hs k)

end Arrays

end Curvature.Coulomb.InitialFrame
