import Curvature.LowReference.Bilinear.Pointwise
import Curvature.LowReference.Prefix.RemainderInitial
import Curvature.LowReference.Prefix.WaveRecord
import Curvature.LowReference.TimeWindow.Flux
import Curvature.Regional.Algebra.Insertion

/-!
# The curvature of the normalized product in the observer convention

For `st:fd180-5:labels`. The covariant curvature in the observer convention of
`st:weighted-divcurl:vacuum` is `R_{αβγδ} = g(R♯(e_α,e_β)e_δ,e_γ)`, and the lengths are those of
`h_T = g + 2T♭⊗T♭`. At every point of a slab, caps included, the contractions of the curvature with
a vector in the first and in the last slot have the same length, which is the square sum over the
adapted frame. So (B1) and (B2) of the selected datum give `‖R(t)‖₂ ≤ m` at every time and the
bound `m` for both contractions with `Y = T + σN_σ` in `L²(n dt dA_t)` on every full face.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy

attribute [-instance] Selected.intervalCharts Selected.intervalManifold

open Angular (Sphere)
open DivCurl (arrayNorm)

local notation "A₄" => 𝓡∂ 4

universe u

namespace Slab

variable (S : Slab.{u}) (p : S.M)

/-- The covariant curvature is the one of the observer convention,
`R(x,y,u,v) = g(R♯(x,y)v,u)`. -/
theorem observer_value (x y u v : TangentSpace A₄ p) :
    letI := tangent_finite A₄ p
    Bel.value (S.metric.jetTensor 0 p) x y u v =
      S.g p u (S.metric.toSmoothMetric.mixed p x y v) :=
  (Optical.Lapse.Framed.jet_value S.metric.toSmoothMetric x y u v).trans
    ((S.R_operator p x y u v).2.trans (S.R_operator p u v x y).1)

/-- The curvature of the vacuum slab has all symmetries of a Weyl tensor, at the caps too. -/
theorem curvature_weyl :
    letI := tangent_finite A₄ p
    Bel.IsWeyl (S.metric.flat p) (S.metric.jetTensor 0 p) := by
  letI := tangent_finite A₄ p
  refine Bel.isWeyl_of_entries (L := S.metric.flat p) (b := S.frame p) (S.orthonormal p) ?_
  convert Bel.vacuum_entries S.metric (S.orthonormal p) (S.maximal.vacuum p) using 1
  funext i j k l
  rw [Bel.entries_apply]
  exact Optical.Lapse.Framed.jet_value S.metric.toSmoothMetric _ _ _ _

/-- The length for `h_T` of the contraction `R(·,·,·,L)`. -/
def lastLength (L : TangentSpace A₄ p) : ℝ :=
  letI := tangent_finite A₄ p
  S.metric.observerNorm (normal_unit (S.maximal.timelike p))
    (Bel.insertLast (S.metric.jetTensor 0 p) L)

/-- The length for `h_T` of the contraction `R(L,·,·,·)`. -/
def firstLength (L : TangentSpace A₄ p) : ℝ :=
  letI := tangent_finite A₄ p
  S.metric.observerNorm (normal_unit (S.maximal.timelike p))
    (Tensor.insert 0 L (S.metric.jetTensor 0 p))

/-- The square sum over the adapted frame is the last-slot contraction. -/
theorem lastLength_eq (L : TangentSpace A₄ p) : S.lastLength p L = arrayNorm (S.RL p L) := by
  letI := tangent_finite A₄ p
  have h := (S.tframe p).observer_three S.metric (Bel.insertLast (S.metric.jetTensor 0 p) L)
  refine (Real.sqrt_sq (Real.sqrt_nonneg _)).symm.trans (congrArg Real.sqrt (h.trans ?_))
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => congrArg (· ^ 2) ?_
  have hx : S.frame p ∘ ![i,j,k] = ![S.frame p i,S.frame p j,S.frame p k] := by
    funext l
    fin_cases l <;> rfl
  rw [Tensor.components_eq_evaluate,← Tensor.covariant_apply,hx,Bel.insertLast_apply]
  exact Optical.Lapse.Framed.jet_value S.metric.toSmoothMetric _ _ _ _

/-- The contractions in the first and in the last slot have the same length. -/
theorem firstLength_eq (L : TangentSpace A₄ p) : S.firstLength p L = S.lastLength p L :=
  (Regional.insertion_eq (S.tframe p) S.metric (S.curvature_weyl p) L).symm

end Slab

namespace Selected.Datum

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
  {p : Initial.Annulus.Parameters A} {P : Provisional.Choices p} {q : Numbers}
  (Y : Datum.{u} P q)

/-- (B1) in the labels at every time. -/
theorem leaf_curvature {t : ℝ} (ht : t ∈ Icc 0 Y.S) :
    Y.framed.leafNorm t 2 Y.framed.R ≤ ENNReal.ofReal q.m :=
  (Y.normalData.slice_bounds ht).curvature

/-- (B1) at every time, for the length of the curvature in the metric `h_T`. -/
theorem slab_curvature (t : Y.R.S.J) :
    eLpNorm (fun z : Y.R.S.Leaf t => Y.R.S.maximal.curvatureLength z.val) 2 (Y.R.S.μ t) ≤
      ENNReal.ofReal q.m := by
  have h := Y.R.S.framed_leafSize Y.R.label (fun a z hz => Y.R.S.framed_R Y.R.label hz a) 2 t
  have he : Y.R.S.slice 2 (Y.R.S.len Y.R.S.R) t =
      eLpNorm (fun z : Y.R.S.Leaf t => Y.R.S.maximal.curvatureLength z.val) 2 (Y.R.S.μ t) :=
    (Y.R.S.slice_eq 2 _ t).trans
      (congrArg (fun f => eLpNorm f 2 (Y.R.S.μ t)) (funext fun z => Y.R.S.R_length z.val))
  exact (he.symm.trans h.symm).trans_le (Y.leaf_curvature t.property)

/-- (B2) with birth zero, on every full face. -/
theorem face_array (σ : Sign) (θ : Sphere) (v : ℝ) :
    eLpNorm (fun w => arrayNorm (Y.R.S.RL w ((Y.R.phases.signed σ θ).null.L w))) 2
      ((Y.R.phases.signed σ θ).face v) ≤ ENNReal.ofReal q.m := by
  have hb := Y.bootstrap Y.S Y.R.S.positive le_rfl (some .b2) (by decide)
  have hu : {w | Y.R.S.t w ∈ Icc 0 Y.R.S.τ} = univ :=
    eq_univ_of_forall fun w => Y.R.S.maximal.values w
  have h := LowReference.TimeWindow.flux_term Y.R.phases Y.R.S.τ σ θ v (r := 0)
    ⟨le_rfl,Y.R.S.positive⟩
  rw [hu,Measure.restrict_univ,LowReference.TimeWindow.flux_eq (h₀ := Y.R.S.positive)
    (hs := le_rfl)] at h
  exact h.trans hb

/-- Both contractions with the generator `Y = T + σN_σ` on every full face. -/
theorem face_curvature (σ : Sign) (θ : Sphere) (v : ℝ) :
    eLpNorm (fun w => Y.R.S.firstLength w ((Y.R.phases.signed σ θ).null.L w)) 2
        ((Y.R.phases.signed σ θ).face v) =
      eLpNorm (fun w => Y.R.S.lastLength w ((Y.R.phases.signed σ θ).null.L w)) 2
        ((Y.R.phases.signed σ θ).face v) ∧
    eLpNorm (fun w => Y.R.S.lastLength w ((Y.R.phases.signed σ θ).null.L w)) 2
        ((Y.R.phases.signed σ θ).face v) ≤ ENNReal.ofReal q.m := by
  refine ⟨congrArg (fun f => eLpNorm f 2 _) (funext fun w => Y.R.S.firstLength_eq w _),?_⟩
  refine (le_of_eq ?_).trans (Y.face_array σ θ v)
  exact congrArg (fun f => eLpNorm f 2 _) (funext fun w => Y.R.S.lastLength_eq w _)

end Selected.Datum
end Curvature.Strategy
