import Curvature.TransportCap.Charts
import Curvature.TransportCap.Time

/-!
# Charts transported along the null generators

The coordinates `(t,y)` on the faces in Definition `st:fm139-1:transport-data`, which are carried
by `n L` with `L = T + N` and `N = -b ∇v`, and the mixed norms `Q` and `R` in the labels
`z = (s,y)`. Slice smoothness and continuity along the rays make the inverse chart and its label
derivatives jointly Borel. Hence `dV` has the density `n b J` in `dt dz`.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.TransportCap

open Angular (Space)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab Optical.PhaseSlab
open Optical.Buffer (gram)

/-- The spatial part `N = -b ∇v` of the null generator, with `b = |∇v|⁻¹`. -/
def direction {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] (D : NormalSlab J E M)
    (v : ℝ × M → ℝ) (p : ℝ × M) : E := -((D.length p (D.grad p v))⁻¹ • D.grad p v)

section Domain

variable {J : Time.Domain}

/-- The label coordinates on the slices, transported by `n L`. On every face the inverse chart is
smooth in `(t,y)` up to the included times. -/
structure RayChart (D : NormalSlab J Space Space) (v : ℝ × Space → ℝ) (K : ℝ) extends
    SliceChart D v K where
  face : ∀ s, ContDiffOn ℝ ∞ (fun p : ℝ × Plane => x p.1 (s,p.2)) (J.carrier ×ˢ univ)
  ray : ∀ z, ∀ t ∈ J.carrier, HasDerivWithinAt (fun r => x r z)
    (D.n (t,x t z) • direction D v (t,x t z)) J.carrier t

namespace SliceChart

variable {D : NormalSlab J Space Space} {v : ℝ × Space → ℝ} {K : ℝ} (c : SliceChart D v K)

/-- The point of the slab with the time `t` and the labels `z`. -/
def point (q : ℝ × (ℝ × Plane)) : ℝ × Space := (q.1,c.x q.1 q.2)

/-- The coordinates `(t,y)` are onto the face `{v = s}`. -/
theorem face_bij (s : ℝ) : BijOn (fun p : ℝ × Plane => c.point (p.1,(s,p.2))) (J.carrier ×ˢ univ)
    {p | p.1 ∈ J.carrier ∧ v p = s} := by
  refine ⟨fun p hp => ⟨hp.1,c.level p.1 hp.1 _⟩,?_,fun p hp => ?_⟩
  · rintro ⟨t,y⟩ ⟨ht,-⟩ ⟨t',y'⟩ - he
    obtain ⟨rfl,h⟩ := Prod.mk.inj he
    have h1 := congrArg (c.y t) h
    rw [c.right t ht,c.right t ht] at h1
    exact Prod.ext rfl h1
  · refine ⟨(p.1,c.y p.1 p.2),⟨hp.1,mem_univ _⟩,Prod.ext rfl ?_⟩
    have h := c.left p.1 hp.1 p.2
    rwa [show v (p.1,p.2) = s from hp.2] at h

/-- The density `n b J` of the spacetime volume in `dt dz`. -/
def density (q : ℝ × (ℝ × Plane)) : ℝ :=
  D.n (c.point q) * lapse D v (c.point q) * c.areaDensity q.1 q.2

variable {W : Type*} [ENorm W]

/-- The norm `Q(H) = ‖H‖_{L^∞_z L²_t}` in the labels `z = (s,y)`. -/
def Q (H : ℝ × Space → W) : ℝ≥0∞ := mixed volume J.carrier ⊤ 2 fun q => H (c.point q)

/-- The norm `R(H) = ‖H‖_{L²_z L^∞_t}` in the labels `z = (s,y)`. -/
def R (H : ℝ × Space → W) : ℝ≥0∞ := mixed volume J.carrier 2 ⊤ fun q => H (c.point q)

/-- The norm `‖H‖_{L^∞_y L²_t}` on the face `{v = s}`. -/
def faceQ (s : ℝ) (H : ℝ × Space → W) : ℝ≥0∞ :=
  mixed (volume : Measure Plane) J.carrier ⊤ 2 fun q => H (c.point (q.1,(s,q.2)))

/-- The norm `‖H‖_{L²_y L^∞_t}` on the face `{v = s}`. -/
def faceR (s : ℝ) (H : ℝ × Space → W) : ℝ≥0∞ :=
  mixed (volume : Measure Plane) J.carrier 2 ⊤ fun q => H (c.point (q.1,(s,q.2)))

/-- The norm `‖H‖_{L²_z L¹_t}` in the labels `z = (s,y)`. -/
def one (H : ℝ × Space → W) : ℝ≥0∞ := mixed volume J.carrier 2 1 fun q => H (c.point q)

variable {W' : Type*} [ENorm W'] {H : ℝ × Space → W} {H' : ℝ × Space → W'}

theorem Q_mono (h : ∀ p, ‖H p‖ₑ ≤ ‖H' p‖ₑ) : c.Q H ≤ c.Q H' := mixed_mono fun _ => h _

theorem R_mono (h : ∀ p, ‖H p‖ₑ ≤ ‖H' p‖ₑ) : c.R H ≤ c.R H' := mixed_mono fun _ => h _

theorem one_mono (h : ∀ p, ‖H p‖ₑ ≤ ‖H' p‖ₑ) : c.one H ≤ c.one H' := mixed_mono fun _ => h _

end SliceChart

end Domain

namespace RayChart

variable {S : ℝ} {hS : 0 < S} {D : NormalSlab (Time.Domain.closedInterval hS) Space Space}
    {v : ℝ × Space → ℝ} {K : ℝ} (c : RayChart D v K)

/-- The inverse chart with the time projected to `[0,S]`. -/
def slide (q : ℝ × (ℝ × Plane)) : ℝ × Space := c.point (projIcc 0 S hS.le q.1,q.2)

theorem slide_mem (q : ℝ × (ℝ × Plane)) : (c.slide q).1 ∈ Icc 0 S :=
  (projIcc 0 S hS.le q.1).property

theorem slide_eq {q : ℝ × (ℝ × Plane)} (hq : q.1 ∈ Icc 0 S) : c.slide q = c.point q := by
  rw [slide,projIcc_of_mem hS.le hq]

theorem clamp_continuous (hS : 0 < S) : Continuous fun t : ℝ => (projIcc 0 S hS.le t : ℝ) :=
  continuous_subtype_val.comp continuous_projIcc

/-- The inverse chart is jointly Borel. It is continuous along the rays and smooth on slices. -/
theorem slide_measurable : Measurable c.slide := by
  have h : Measurable (Function.uncurry fun (t : ℝ) (z : ℝ × Plane) =>
      c.x (projIcc 0 S hS.le t) z) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun z => ?_) fun t =>
      (c.smooth_x _ (projIcc 0 S hS.le t).property).continuous.measurable
    have h1 : ContinuousOn (fun r => c.x r z) (Icc 0 S) :=
      fun t ht => (c.ray z t ht).continuousWithinAt
    exact h1.comp_continuous (clamp_continuous hS) fun t => (projIcc 0 S hS.le t).property
  exact ((clamp_continuous hS).measurable.comp measurable_fst).prodMk h

/-- A function which is Borel on the slab is jointly Borel in time and labels. -/
theorem pull_measurable {Z : Type*} [MeasurableSpace Z] {f : ℝ × Space → Z}
    (hf : Measurable ((Icc 0 S ×ˢ univ).restrict f)) : Measurable fun q => f (c.slide q) :=
  hf.comp (f := fun q => (⟨c.slide q,c.slide_mem q,mem_univ _⟩ : ↥(Icc 0 S ×ˢ (univ : Set Space))))
    c.slide_measurable.subtype_mk

/-- The label derivatives of the inverse chart are jointly Borel. -/
theorem tangent_measurable (w : Plane) :
    Measurable fun q : ℝ × (ℝ × Plane) => c.tangent (projIcc 0 S hS.le q.1) q.2 w := by
  let f (n : ℕ) (q : ℝ × (ℝ × Plane)) : Space :=
    (n:ℝ) • ((c.slide (q.1,q.2 + (n:ℝ)⁻¹ • ((0:ℝ),w))).2 - (c.slide q).2)
  refine measurable_of_tendsto_metrizable (f := f) (fun n => ?_) (tendsto_pi_nhds.mpr fun q => ?_)
  · have h : Measurable fun q : ℝ × (ℝ × Plane) => (q.1,q.2 + (n:ℝ)⁻¹ • ((0:ℝ),w)) := by fun_prop
    exact ((c.slide_measurable.comp h).snd.sub c.slide_measurable.snd).const_smul (n:ℝ)
  · have hd : HasFDerivAt (c.x (projIcc 0 S hS.le q.1))
        (fderiv ℝ (c.x (projIcc 0 S hS.le q.1)) q.2) q.2 :=
      ((c.smooth_x _ (projIcc 0 S hS.le q.1).property).differentiable (by simp) q.2).hasFDerivAt
    exact hd.lim ((0:ℝ),w) (tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop)

theorem areaDensity_measurable :
    Measurable fun q : ℝ × (ℝ × Plane) => c.areaDensity (projIcc 0 S hS.le q.1) q.2 := by
  haveI : ProperSpace (Space →L[ℝ] Space →L[ℝ] ℝ) :=
    FiniteDimensional.proper_real (Space →L[ℝ] Space →L[ℝ] ℝ)
  have hg : Measurable fun q => D.slice (c.slide q) :=
    c.pull_measurable (slice_continuousOn D).restrict.measurable
  have he (u w : Plane) : Measurable fun q : ℝ × (ℝ × Plane) => D.slice (c.slide q)
      (c.tangent (projIcc 0 S hS.le q.1) q.2 u) (c.tangent (projIcc 0 S hS.le q.1) q.2 w) := by
    have h : Continuous fun a : (Space →L[ℝ] Space →L[ℝ] ℝ) × Space × Space => a.1 a.2.1 a.2.2 := by
      fun_prop
    exact h.measurable.comp (hg.prodMk ((c.tangent_measurable u).prodMk (c.tangent_measurable w)))
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hd (q : ℝ × (ℝ × Plane)) : c.areaDensity (projIcc 0 S hS.le q.1) q.2 =
      √(gram (D.slice (c.slide q)) (c.tangent (projIcc 0 S hS.le q.1) q.2)).det := rfl
  simp only [hd,Matrix.det_fin_two]
  exact (((he (e 0) (e 0)).mul (he (e 1) (e 1))).sub ((he (e 0) (e 1)).mul (he (e 1) (e 0)))).sqrt

theorem density_measurable (h : Regular D v) :
    Measurable fun q : ℝ × (ℝ × Plane) => c.density (projIcc 0 S hS.le q.1,q.2) := by
  have hn : Measurable fun q => D.n (c.slide q) :=
    c.pull_measurable (lapse_continuousOn D).restrict.measurable
  have hb : Measurable fun q => lapse D v (c.slide q) :=
    c.pull_measurable (h.lapse_continuous.restrict).measurable
  exact (hn.mul hb).mul c.areaDensity_measurable

end RayChart

end Curvature.TransportCap
