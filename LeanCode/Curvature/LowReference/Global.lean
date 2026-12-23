import Curvature.LowReference.CollarClasses

/-!
# Global coefficients

Lemma `st:fd180-8:global`. The classes on the members of the collar cover are glued to classes on
`[0,S]`. The slices of `Ẋ` are in `L⁶` at every time. For `1 - n` this is the normalization of the
lapse, and `∂_t(n⁻¹) = n⁻²∂_t(1-n)`. The identity `n⁻¹Ẋ - g⁻¹kX = Xq` is the spatial component of
`D_T e_j` in the Cartesian basis, once by the coordinate formula and once by the definition of the
connection matrix. It holds on the whole product and does not use the cover.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.LowReference

open Bel (ChartPoint ChartSmooth)
open Coulomb (Mat₃)
open Coulomb.Window (product)
open Harmonic (X)
open Optical
open Optical.Lapse (Framed)
open Optical.NormalizedPhase.Interval
open Sobolev (axis)
open Strategy.NormalGraph (curvatureArray metricArray secondArray)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

/-! ### The time derivative of the frame matrix -/

section Rotation

variable {S : ℝ} (B : Framed S)

/-- The spatial component of `D_T e_j` in Cartesian coordinates. -/
theorem time_column {z : ChartPoint} (hz : z ∈ Lapse.slab S) (hm : B.Maximal) (j : Fin 3) :
    (B.n z)⁻¹ • (timeDerivative 0 S (fun y => (B.e j.succ y).2) z -
        Coulomb.Leaf.B B.slabMetric ⟨z.1, hz.1⟩ z.2 (B.e j.succ z).2) =
      ∑ m : Fin 3, B.A 0 z m.succ j.succ • (B.e m.succ z).2 := by
  have hV : Slab.Smooth B.times.carrier fun y => (B.e j.succ y).2 :=
    window_slab ((smooth_iff B.length).mpr (B.e_snd_smooth j))
  have hY (q : B.times × X) : dι q ((Framed.setting hm).e j.succ q) =
      (0,(B.e j.succ (incl q)).2) := (Framed.dι_e q j.succ).trans (B.e_succ (Framed.incl_slab q) j)
  let r : B.times := ⟨z.1, hz.1⟩
  have h₁ := Coulomb.Leaf.derivative_T B.slabMetric r z.2 hV hY
  have h₂ := Framed.field_derivative (Lapse.chart_slab (B.smooth_e j.succ))
    (fun q => Framed.dι_e (hm := hm) q j.succ) (slice r z.2)
    (Coulomb.Leaf.T B.slabMetric (slice r z.2))
  have hT : dι (slice r z.2) (Coulomb.Leaf.T B.slabMetric (slice r z.2)) = B.T z :=
    B.slabMetric.normal_eq (slice r z.2)
  rw [hT] at h₂
  have h := congrArg Prod.snd (h₁.symm.trans h₂)
  have h₃ := B.tangential hz (B.T z) j
  have h₄ : B.Aform z (B.T z) = B.A 0 z := congrArg (B.Aform z) (B.e_zero hz).symm
  rw [h₄] at h₃
  have h₀ : (B.slabMetric.T (r.val,z.2)).2 = 0 := rfl
  simp only [Prod.snd_add, Prod.smul_snd] at h
  rw [h₀, smul_zero, add_zero] at h
  exact h.trans h₃

/-- `n⁻¹Ẋ - g⁻¹kX = Xq` on the product, with the mixed rotation block `q` of `A₀`. -/
theorem frame_velocity {z : ChartPoint} (hz : z ∈ Lapse.slab S) (hm : B.Maximal) :
    (B.n z)⁻¹ • timeDerivative 0 S (fun y => frameArray B y.1 y.2) z -
        (metricArray B z.1 z.2)⁻¹ * secondArray B z.1 z.2 * frameArray B z.1 z.2 =
      frameArray B z.1 z.2 * Connection.rot (B.A 0 z) := by
  let P : Mat₃ := (metricArray B z.1 z.2)⁻¹ * secondArray B z.1 z.2
  have hP : Coulomb.endomorphismArray (Coulomb.Leaf.B B.slabMetric ⟨z.1, hz.1⟩ z.2) =
      B.n z • P := by
    have h₁ : Coulomb.Leaf.array B.slabMetric z.1 z.2 = metricArray B z.1 z.2 :=
      restrict_array B.length Subset.rfl z.1 z.2
    have h₂ : Coulomb.Leaf.secondArray B.slabMetric z.1 z.2 = secondArray B z.1 z.2 :=
      restrict_second B.length Subset.rfl hz.1 z.2
    have h := Coulomb.Leaf.B_matrix B.slabMetric ⟨z.1, hz.1⟩ z.2
    rw [h₁, h₂] at h
    exact h
  have hn : B.n z ≠ 0 := (B.n_pos hz).ne'
  ext p j
  have h := congrArg (fun v : X => v p) (time_column B hz hm j)
  have hd : timeDerivative 0 S (fun y => (B.e j.succ y).2) z =
      Coulomb.column j (timeDerivative 0 S (fun y => frameArray B y.1 y.2) z) :=
    time_component B.length (smooth_frame B) (Coulomb.column j).toContinuousLinearMap hz
  have hB : Coulomb.Leaf.B B.slabMetric ⟨z.1, hz.1⟩ z.2 (B.e j.succ z).2 =
      Coulomb.column j (B.n z • P * frameArray B z.1 z.2) := by
    rw [← hP]
    exact (Coulomb.column_mul _ (frameArray B z.1 z.2) j).symm
  rw [hd, hB, ← map_sub, ← map_smul, smul_sub, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hn,
    one_smul] at h
  refine Eq.trans h ?_
  rw [Matrix.mul_apply, WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

end Rotation

/-! ### The classes on the whole interval -/

namespace JetData

variable {S Λ : ℝ} (D : JetData S Λ)

theorem time_cover : Cover 0 S D.cover.a D.cover.b := ⟨D.length, D.cover.lt, D.cover.cover⟩

/-- The metric is in `ℬ`. -/
theorem metric_class : ClassB 0 S fun z => metricArray D.toFramed z.1 z.2 :=
  ClassB.glue D.time_cover (smooth_metric D.toFramed) fun j =>
    (collar_classes (D.cover.collar j) (D.cover.lt j) (D.cover.subset j)).1

theorem inverse_identities {z : ChartPoint} (hz : z ∈ window 0 S) :
    metricArray D.toFramed z.1 z.2 * (metricArray D.toFramed z.1 z.2)⁻¹ = 1 ∧
      (metricArray D.toFramed z.1 z.2)⁻¹ * metricArray D.toFramed z.1 z.2 = 1 :=
  metric_inverse D.length Subset.rfl hz

theorem smooth_inverse :
    ChartSmooth (window 0 S) fun z => (metricArray D.toFramed z.1 z.2)⁻¹ :=
  (smooth_metric D.toFramed).mapOn Connection.Temporal.det_open Connection.Temporal.inverse_smooth
    fun z hz => by
      have h := Coulomb.Leaf.array_det (restrict D.toFramed D.length Subset.rfl) ⟨z.1, hz.1⟩ z.2
      rwa [restrict_array] at h

/-- The inverse metric is in `ℬ`. -/
theorem inverse_class : ClassB 0 S fun z => (metricArray D.toFramed z.1 z.2)⁻¹ :=
  ClassB.glue D.time_cover D.smooth_inverse fun j =>
    (collar_classes (D.cover.collar j) (D.cover.lt j) (D.cover.subset j)).2.1

/-- The lapse is in `ℬ`. -/
theorem lapse_class : ClassB 0 S D.n :=
  ClassB.glue D.time_cover D.smooth_n fun j =>
    (collar_classes (D.cover.collar j) (D.cover.lt j) (D.cover.subset j)).2.2.1

theorem lapse_ne {z : ChartPoint} (hz : z ∈ window 0 S) : D.n z ≠ 0 := (D.n_pos hz).ne'

/-- The reciprocal lapse is in `ℬ`. -/
theorem reciprocal_class : ClassB 0 S fun z => (D.n z)⁻¹ :=
  ClassB.glue D.time_cover (D.smooth_n.inv fun _ hz => D.lapse_ne hz) fun j =>
    (collar_classes (D.cover.collar j) (D.cover.lt j) (D.cover.subset j)).2.2.2.1

/-- The frame matrix is in `ℬ`. -/
theorem frame_class : ClassB 0 S fun z => frameArray D.toFramed z.1 z.2 :=
  ClassB.glue D.time_cover (smooth_frame D.toFramed) fun j =>
    (collar_classes (D.cover.collar j) (D.cover.lt j) (D.cover.subset j)).2.2.2.2.1

/-- The second form is in `ℋ`. -/
theorem second_class : ClassH 0 S fun z => secondArray D.toFramed z.1 z.2 :=
  ClassH.glue D.time_cover (smooth_second D.toFramed) fun j =>
    (collar_classes (D.cover.collar j) (D.cover.lt j) (D.cover.subset j)).2.2.2.2.2.1

/-- The curvature in the basis `(T,∂_{x^i})` is in `ℋ`. -/
theorem curvature_class : ClassH 0 S fun z => curvatureArray D.toFramed z.1 z.2 :=
  ClassH.glue D.time_cover (smooth_curvature D.toFramed) fun j =>
    (collar_classes (D.cover.collar j) (D.cover.lt j) (D.cover.subset j)).2.2.2.2.2.2

/-- The deviation `1 - n` is in `𝒩`. -/
theorem deviation_class : ClassN 0 S fun z => 1 - D.n z where
  toClassB := ((ClassB.const (1:ℝ)).add
    (D.lapse_class.linear (-ContinuousLinearMap.id ℝ ℝ))).congr fun z _ => sub_eq_add_neg 1 (D.n z)
  six t ht := (D.energy t ht).1

/-- The derivative `Ẋ` is in `𝒩`. -/
theorem velocity_class :
    ClassN 0 S (timeDerivative 0 S fun z => frameArray D.toFramed z.1 z.2) where
  toClassB := D.frame_class.time D.length
  six t ht := by
    obtain ⟨j, hj⟩ := D.time_cover.exists_mem ht
    have he := slice_congr (iterate_restrict D.length (D.cover.lt j) (D.cover.subset j)
      (smooth_frame D.toFramed) 1) hj
    refine (memLp_congr_ae (.of_eq he)).mp ?_
    exact collar_velocity (D.cover.collar j) (D.cover.lt j) (D.cover.subset j) hj

/-- `∂_t(n⁻¹) = n⁻²∂_t(1-n)`. -/
theorem reciprocal_rate {z : ChartPoint} (hz : z ∈ window 0 S) :
    timeDerivative 0 S (fun y => (D.n y)⁻¹) z =
      (D.n z)⁻¹ * (D.n z)⁻¹ * timeDerivative 0 S (fun y => 1 - D.n y) z := by
  have hu := uniqueDiffOn_Icc D.length z.1 hz.1
  have hd := time_derivative D.length D.smooth_n hz.1 z.2
  have h₁ := (hd.inv (D.lapse_ne hz)).derivWithin hu
  have h₂ := (hd.const_sub 1).derivWithin hu
  refine h₁.trans (Eq.trans ?_ (congrArg ((D.n z)⁻¹ * (D.n z)⁻¹ * ·) h₂).symm)
  have := D.lapse_ne hz
  field_simp

/-- The derivative `∂_t(n⁻¹)` is in `𝒩`. -/
theorem reciprocal_rate_class : ClassN 0 S (timeDerivative 0 S fun z => (D.n z)⁻¹) :=
  (ClassN.apply₂ (ContinuousLinearMap.mul ℝ ℝ) (ClassB.apply₂ (ContinuousLinearMap.mul ℝ ℝ)
    D.reciprocal_class D.reciprocal_class) (D.deviation_class.time D.length)).congr
      fun _ hz => D.reciprocal_rate hz

/-- **Global coefficients.** The arrays are those in the fixed labels, with X the matrix of the
frame and the curvature in the basis `(T,∂_{x^i})`. -/
theorem global_coefficients :
    (ClassB 0 S (fun z => metricArray D.toFramed z.1 z.2) ∧
      ClassB 0 S (fun z => (metricArray D.toFramed z.1 z.2)⁻¹) ∧
      ClassB 0 S D.n ∧ ClassB 0 S (fun z => (D.n z)⁻¹) ∧
      ClassB 0 S fun z => frameArray D.toFramed z.1 z.2) ∧
    (ClassH 0 S (fun z => secondArray D.toFramed z.1 z.2) ∧
      ClassH 0 S fun z => curvatureArray D.toFramed z.1 z.2) ∧
    (ClassN 0 S (fun z => 1 - D.n z) ∧
      ClassN 0 S (timeDerivative 0 S fun z => frameArray D.toFramed z.1 z.2) ∧
      ClassN 0 S (timeDerivative 0 S fun z => (D.n z)⁻¹)) ∧
    ∀ z ∈ Lapse.slab S,
      (D.n z)⁻¹ • timeDerivative 0 S (fun y => frameArray D.toFramed y.1 y.2) z -
          (metricArray D.toFramed z.1 z.2)⁻¹ * secondArray D.toFramed z.1 z.2 *
            frameArray D.toFramed z.1 z.2 =
        frameArray D.toFramed z.1 z.2 * D.rotation z :=
  ⟨⟨D.metric_class, D.inverse_class, D.lapse_class, D.reciprocal_class, D.frame_class⟩,
    ⟨D.second_class, D.curvature_class⟩,
    ⟨D.deviation_class, D.velocity_class, D.reciprocal_rate_class⟩,
    fun _ hz => frame_velocity D.toFramed hz D.maximal⟩

end JetData

end Curvature.LowReference
