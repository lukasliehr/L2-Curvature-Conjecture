import Curvature.Registration.ReversedPrefix.Basic
import Curvature.Registration.ReversedPrefix.Terminal
import Curvature.Introduction.Development.Controlled
import Curvature.Geometry.MetricTransport.Connection

/-!
# Ambient acceleration from the intrinsic logarithmic lapse gradient

For `st:fd217-1:registration`, first use the normal product to identify
the derivative along the unit normal on the entire original manifold.
The inclusion of the cut transports that derivative, including on its
upper face. Thus the same pointwise constant works after reversal.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Development

open Harmonic (X)
open Temporal (Leaf inclusion ambient)
open TimeCut (Cut restricted leafCharts leafManifold)
open Registration.SmallGraph (acceleration)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F) (hd : d.Smooth)

def normalAcceleration (p : M) : TangentSpace I p :=
  d.space.slab.metric.toSmoothMetric.vectorDerivative (normal I g t) p (normal I g t p)

theorem slice_logGradient (s : J) (x : D.M) :
    mfderiv S S (d.slice s) x
      (gradient S (d.product.metric s.val) (Real.log ∘ lapse I g t ∘ ambient F s.val) x) =
        d.logGradient s (d.slice s x) := by
  let G := inducedField S I (inclusion J.toDomain t s) g
  let f := fun p : Leaf J.toDomain t s => lapse I g t p.val
  have P : MetricTransport S S (d.product.metric s.val) G (d.slice s) univ :=
    ⟨isOpen_univ,(d.slice s).contMDiff.contMDiffOn,rfl,fun x _ =>
      IsometricPullback.metric_apply (d.slice s) (d.product.metric_pullback d.space s).symm x⟩
  have hn : f (d.slice s x) ≠ 0 := (d.space.slab.lapse_pos _).ne'
  have hl : MDifferentiableAt S 𝓘(ℝ,ℝ) (Real.log ∘ f) (d.slice s x) :=
    (Real.hasDerivAt_log hn).differentiableAt.mdifferentiableAt.comp (d.slice s x)
      ((d.lapse_smooth s).mdifferentiable (by simp) _)
  have he : Real.log ∘ lapse I g t ∘ ambient F s.val = (Real.log ∘ f) ∘ d.slice s := by
    funext p
    rfl
  rw [he]
  exact P.gradient_map (d.product.riemannian d.space s).toSmoothMetric (mem_univ x) hl
    (d.space.slab.slice_metric s).toSmoothMetric

include hd

theorem normalAcceleration_eq (s : J) (p : Leaf J.toDomain t s) :
    d.normalAcceleration p.val =
      mfderiv S I (inclusion J.toDomain t s) p (d.logGradient s p) := by
  obtain ⟨x,hx⟩ := (d.slice s).surjective p
  change d.slice s x = p at hx
  subst p
  have ha := (d.smooth_product hd).2.1.acceleration s.property x
  rw [normalVelocity,map_smul] at ha
  change _ • d.normalAcceleration (F (s.val,x)) = mfderiv S I (ambient F s.val) x
    (gradient S (d.product.metric s.val) (lapse I g t ∘ ambient F s.val) x) at ha
  rw [← d.slice_logGradient s x,d.slice_differential,
    d.product.lapse_gradient_log d.space s.property x,map_smul,← ha]
  exact (inv_smul_smul₀ (d.space.slab.lapse_pos (F (s.val,x))).ne' _).symm

theorem normalAcceleration_length (s : J) (p : Leaf J.toDomain t s) :
    Real.sqrt (g p.val (d.normalAcceleration p.val) (d.normalAcceleration p.val)) =
      d.logGradientLength s p := by
  rw [d.normalAcceleration_eq hd s p]
  rfl

variable {b A : ℝ} (hb : 0 < b) (hbJ : Icc 0 b ⊆ J.carrier)

theorem normalAcceleration_bound
    (ha : ∀ s : J, s.val ∈ Icc 0 b → ∀ p, d.logGradientLength s p ≤ A) :
    ∀ p : M, t p ∈ Icc 0 b → Real.sqrt (g p (d.normalAcceleration p) (d.normalAcceleration p)) ≤ A := by
  intro p hp
  let s : J := ⟨t p,d.space.slab.values p⟩
  exact (d.normalAcceleration_length hd s ⟨p,rfl⟩).trans_le (ha s hp _)

theorem physical_prefix_acceleration :
    let K := Time.Domain.closedInterval hb
    let C := TimeCut.restrict d.space (K := K) hbJ
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) (K := K) (J := J.toDomain) hbJ
    letI := leafManifold (t := t) (K := K) (J := J.toDomain) hbJ
    let P := d.physical_prefix hb hbJ
    ∀ p : Cut t K, mfderiv R I Subtype.val p (acceleration P p) = d.normalAcceleration p.val := by
  intro K C P p
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (K := K) (J := J.toDomain) hbJ
  letI := leafManifold (t := t) (K := K) (J := J.toDomain) hbJ
  have hdims := P.space.slab.dimension.trans d.space.slab.dimension.symm
  have hn := C.normal d.space.slab.metric d.space.slab.clock
  have he := P.space.slab.metric.toSmoothMetric.vectorDerivative_map
    d.space.slab.metric.toSmoothMetric (C.smooth.mdifferentiable (by simp)) C.extensions hdims
    (C.metric_apply g)
    (P.space.slab.metric.toSmoothMetric.smooth_normal (C.smooth_clock hd) P.space.slab.timelike)
    (d.space.slab.metric.toSmoothMetric.smooth_normal hd d.space.slab.timelike) hn p
    (normal R (C.metric g) (restricted t K) p)
  unfold acceleration normalAcceleration
  exact he.trans (congrArg (d.space.slab.metric.toSmoothMetric.vectorDerivative
    (normal I g t) p.val) (hn p))

end Curvature.Development
