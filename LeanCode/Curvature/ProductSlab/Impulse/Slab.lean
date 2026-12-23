import Curvature.Angular.Frequency
import Curvature.Geometry.RicciCoordinates.Metric
import Curvature.ProductSlab.Completed.WaveBridge
import Curvature.ProductSlab.Impulse.Lapse
import Curvature.Strichartz.Parametrix.Joint

/-!
# The slab of the impulse construction

The geometric part of Definition `st:fm161-2:impulse-data`. The metric `-n²dt²+g(t)` on
`[0,S] × ℝ³` is a normal metric in the fixed coordinates, smooth up to both caps, with maximal
slices, a smooth adapted orthonormal frame, a finite norm `‖∇n‖_{L^∞L³(dμ)}` and phases jointly
smooth in all variables. The comparison of covectors and densities bounds the coordinate slope of
the lapse, so multiplication by the lapse acts on the homogeneous space at every time.
-/

open Filter Matrix MeasureTheory Set Manifold
open scoped ContDiff ENNReal Topology Matrix.Norms.L2Operator

noncomputable section

namespace Curvature.Wave.Normal.NormalMetric

open Angular (Space)
open Chart (Form gram)
open Restart.Completed (Elliptic arr axes density inv length leafVolume eLpNorm_length)
open Sobolev (axis)

variable {a b Λ S : ℝ} (N : NormalMetric a b Λ)

/-- The metric of the slice through p as a bilinear form. -/
def leaf (p : Point 3) : Form Space := RicciCoordinates.form (N.g p)

theorem leaf_apply (p : Point 3) (v w : Space) :
    N.leaf p v w = v.ofLp ⬝ᵥ N.g p *ᵥ w.ofLp := by
  rw [leaf,RicciCoordinates.form_apply]
  simp only [dotProduct,mulVec,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem leaf_gram (p : Point 3) : gram (N.leaf p) (axes 3) = N.g p := by
  ext i j
  rw [Chart.gram_apply,Restart.Completed.axes_apply,Restart.Completed.axes_apply,N.leaf_apply]
  simp [axis,dotProduct,mulVec]

theorem leaf_inv (p : Point 3) (i j : Fin 3) : inv (N.leaf p) i j = (N.g p)⁻¹ i j := by
  change (gram (N.leaf p) (axes 3))⁻¹ i j = _
  rw [N.leaf_gram]

theorem leaf_elliptic {p : Point 3} (hp : p ∈ strip a b) : Elliptic (N.leaf p) Λ where
  symm v w := by
    rw [N.leaf_apply,N.leaf_apply,dotProduct_mulVec,← mulVec_transpose,(N.symm hp).eq,
      dotProduct_comm]
  one_le := N.one_le
  lower v := by
    rw [N.leaf_apply]
    exact (N.bounds hp v).1
  upper v := by
    rw [N.leaf_apply]
    exact (N.bounds hp v).2

theorem leaf_density {p : Point 3} (hp : p ∈ strip a b) :
    density (N.leaf p) = √(N.g p).det := by
  have h := N.leaf_elliptic hp
  refine (metricDensity_of_positive (EuclideanSpace.basisFun (Fin 3) ℝ) h.symm
    fun v hv => ?_).trans ?_
  · exact (mul_pos (inv_pos.mpr N.pos) (pow_pos (norm_pos_iff.mpr hv) 2)).trans_le (h.lower v)
  · change √(gram (N.leaf p) (axes 3)).det = _
    rw [N.leaf_gram]

/-- The length `|∇f|` of the gradient on the slices. -/
def gradLength (f : Point 3 → ℝ) (p : Point 3) : ℝ :=
  length (N.leaf p) (fderiv ℝ (fun y => f (p.1,y)) p.2)

/-- The norm `‖∇n‖` in `L^∞_tL³(dμ_t)`. -/
def slope : ℝ≥0∞ := essSup (fun t => eLpNorm (fun x => N.gradLength N.n (t,x)) 3
  (leafVolume fun x => N.leaf (t,x))) (volume.restrict (Icc a b))

/-- The covector comparison and the cube root of the density comparison give the factor Λ. -/
theorem slope_slice {t : ℝ} (ht : t ∈ Icc a b) :
    eLpNorm (fun x => arr (fderiv ℝ (fun y => N.n (t,y)) x)) 3 volume ≤
      ENNReal.ofReal Λ * eLpNorm (fun x => N.gradLength N.n (t,x)) 3
        (leafVolume fun x => N.leaf (t,x)) := by
  have h := (eLpNorm_length (G := fun x => N.leaf (t,x)) (Λ := Λ) (p := 3)
    (fun x => N.leaf_elliptic ⟨ht,mem_univ _⟩) (by norm_num)
    fun x => fderiv ℝ (fun y => N.n (t,y)) x).2
  rwa [show (1/2 + 3 / (2 * (3:ℝ≥0∞).toReal) : ℝ) = 1 by norm_num,Real.rpow_one] at h

/-- The bound `‖∂n‖_{L^∞L³(dx)} ≤ Λ‖∇n‖_{L^∞L³(dμ_t)}`. -/
theorem lapseSlope_le (N : NormalMetric 0 S Λ) :
    ProductSlab.Impulse.lapseSlope N.n S ≤ ENNReal.ofReal Λ * N.slope := by
  rw [slope,← ENNReal.essSup_const_mul]
  refine essSup_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using N.slope_slice ht

/-- The lapse of a normal metric with finite slope satisfies the hypotheses of Lemma
`st:homrestart:distributional:lapse`. -/
theorem lapse_multiplier (N : NormalMetric 0 S Λ) (h : N.slope < ⊤) :
    ProductSlab.Impulse.Lapse N.n S where
  pos := N.lt
  smooth := N.smooth_n
  bound s hs x := by
    have h := N.lapse (p := (s,x)) ⟨hs,mem_univ _⟩
    exact ⟨(by norm_num : (0:ℝ) < 1/2).trans_le h.1,h.2⟩
  slope := N.lapseSlope_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)

end Curvature.Wave.Normal.NormalMetric

namespace Curvature.ProductSlab.Impulse

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open Optical.NormalizedPhase.Interval (incl)
open Wave (Point)
open Wave.Normal

attribute [local instance] Time.Domain.charts Time.Domain.manifold

/-- The two signs. -/
instance signFintype : Fintype Sign where
  elems := (({-1,1} : Finset ℝ).subtype fun ε => ε = -1 ∨ ε = 1)
  complete σ := Finset.mem_subtype.mpr (by
    rw [Finset.mem_insert,Finset.mem_singleton]
    exact σ.property)

theorem sum_sign {M : Type*} [AddCommMonoid M] (f : Sign → M) :
    ∑ σ, f σ = f ⟨1,Or.inr rfl⟩ + f ⟨-1,Or.inl rfl⟩ := by
  classical
  have h : (Finset.univ : Finset Sign) = {⟨1,Or.inr rfl⟩,⟨-1,Or.inl rfl⟩} := by
    ext σ
    obtain ⟨x,rfl | rfl⟩ := σ <;> simp
  rw [h,Finset.sum_insert (by
    rw [Finset.mem_singleton,Subtype.mk.injEq]
    norm_num),Finset.sum_singleton]

/-- The metric `-n²dt²+g(t)` on `[0,S] × ℝ³` with maximal slices, the frame `e₀ = n⁻¹∂_t`, `e_i` and
the phases `u_{σ,ω}`. The atoms born at s use these phases on `t ≥ s`. The trace condition is the
vanishing of the mean curvature, since the second fundamental form is `∂_tg/(2n)` up to sign. -/
structure Slab (S Λ : ℝ) extends NormalMetric 0 S Λ where
  le_one : S ≤ 1
  maximal : ∀ {p}, p ∈ strip 0 S →
    ∑ i, ∑ j, (g p)⁻¹ i j * timeD 0 S (fun q => g q i j) p = 0
  e : Fin 3 → Point 3 → Space
  smooth_e : ∀ i, ContDiffOn ℝ ∞ (e i) (strip 0 S)
  orthonormal : ∀ {p}, p ∈ strip 0 S → ∀ i j,
    toNormalMetric.leaf p (e i p) (e j p) = if i = j then 1 else 0
  slope_lt : toNormalMetric.slope < ⊤
  u : Sign → Sphere → Point 3 → ℝ
  smooth_u : ∀ σ, SmoothScalar (Optical.NormalizedPhase.Interval.model.prod (𝓡 2))
    fun q : (Time.Domain.closedInterval lt × Space) × Sphere => u σ q.2 (incl q.1)
  slope_pos : ∀ σ θ {p}, p ∈ strip 0 S → 0 < toNormalMetric.gradLength (u σ θ) p
  signed : ∀ σ θ {p}, p ∈ strip 0 S →
    toNormalMetric.vel (u σ θ) p = -σ.val * toNormalMetric.gradLength (u σ θ) p

namespace Slab

variable {S Λ : ℝ} (G : Slab S Λ)

include G in
theorem pos : 0 < S := G.lt

/-- The lapse acts on the homogeneous space at every time of `[0,S]`. -/
theorem lapse_mul : Lapse G.n S := G.lapse_multiplier G.slope_lt

/-- The volume `dℳ = n dt dμ_t` on a subset of the slab. -/
def volumeOn (D : Set (ℝ × Space)) : Measure (ℝ × Space) :=
  (volume.restrict D).withDensity fun p => ENNReal.ofReal (G.ρ p)

theorem smooth_phase (σ : Sign) (θ : Sphere) : ContDiffOn ℝ ∞ (G.u σ θ) (strip 0 S) :=
  strip_smooth (W := (⟨0,S,G.lt,Subset.rfl⟩ : Window S)) ((G.smooth_u σ).fixed θ) fun _ => rfl

end Slab
end Curvature.ProductSlab.Impulse
