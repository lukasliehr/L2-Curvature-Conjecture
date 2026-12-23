import Curvature.Connection.Connection.Traces
import Curvature.ProductSlab.Pullback

/-!
# The adapted frame of a restriction

For `st:fd156-1:product` and `st:fd156-1:faces`. The frame of the restriction has the original
frame as its image. Hence frame derivatives, connection matrices, second form, acceleration,
wave operator, energy tensor and the regional density restrict pointwise, and the restriction
of a vacuum Coulomb setting is again a vacuum Coulomb setting.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.ProductSlab.Etale

open Connection (D Mat sign lower matrix rot HasLevels Setting)

variable {E H M F K N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} {Φ : N → M}
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ M] [IsManifold J ∞ N]
    {g : BilinearField I M} {t f : M → ℝ}

/-- The restriction of a connection setting. The levels of the restricted clock are supplied
separately, since they can have new boundary points. -/
def setting (h : Etale J I Φ) (C : Setting I g t) (ha : HasChartExtensions J J (id : N → N))
    (hl : HasLevels J (t ∘ Φ)) : Setting J (inducedField J I Φ g) (t ∘ Φ) :=
  let A := h.ambient ha ⟨C.dim,C.atlas,C.metric,C.clock,C.timelike⟩
  have he (p : N) (i : Fin 4) : mfderiv J I Φ p
      ((C.frame (Φ p)).map (h.push p).symm.toLinearEquiv i) = C.frame (Φ p) i := by
    rw [Basis.map_apply]
    exact h.push_symm p _
  { dim := A.dim
    atlas := ha
    metric := A.metric
    orientation := A.orientation
    clock := A.clock
    timelike := A.timelike
    past := fun p => by
      refine (A.future_iff p _).mpr ⟨?_,?_⟩
      · rw [Timelike,map_neg,map_neg,neg_apply,neg_neg]
        exact A.timelike p
      · rw [map_neg,← A.metric.toSmoothMetric.gradient_pairing]
        exact neg_pos.mpr (A.timelike p)
    levels := hl
    frame := fun p => (C.frame (Φ p)).map (h.push p).symm.toLinearEquiv
    orthonormal := fun p i j => by
      rw [ContinuousLinearMap.toBilinForm_apply,inducedField_apply,he,he]
      exact C.orthonormal _ _ _
    first := fun p => by
      apply (h.invertible p).injective
      rw [he,C.first]
      exact (h.normal C.metric.toSmoothMetric C.clock p).symm
    smooth := fun i => h.field (C.smooth i) fun p => he p i
    maximal := fun p => by
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (C.maximal (Φ p))
      rw [(h.metric C.metric.toSmoothMetric).secondForm_map C.metric.toSmoothMetric h.mdiff
        h.extensions h.dim (fun _ _ _ => rfl) C.clock (fun _ => rfl) A.clock A.timelike
        C.timelike,he] }

theorem frame_map (h : Etale J I Φ) (C : Setting I g t) (ha : HasChartExtensions J J (id : N → N))
    (hl : HasLevels J (t ∘ Φ)) (p : N) (μ : Fin 4) :
    mfderiv J I Φ p ((h.setting C ha hl).e μ p) = C.e μ (Φ p) :=
  h.push_symm p _

section Natural

variable (h : Etale J I Φ) (C : Setting I g t) (C' : Setting J (inducedField J I Φ g) (t ∘ Φ))
    (hC : ∀ p μ, mfderiv J I Φ p (C'.e μ p) = C.e μ (Φ p)) (p : N)
include h hC

theorem D_map (hf : MDifferentiable I 𝓘(ℝ,ℝ) f) (μ : Fin 4) :
    D J (C'.e μ) (f ∘ Φ) p = D I (C.e μ) f (Φ p) := by
  rw [D,h.deriv hf,hC]
  rfl

theorem D_comp (hf : MDifferentiable I 𝓘(ℝ,ℝ) f) (μ : Fin 4) :
    D J (C'.e μ) (f ∘ Φ) = D I (C.e μ) f ∘ Φ := funext fun p => h.D_map C C' hC p hf μ

theorem T_map (hf : MDifferentiable I 𝓘(ℝ,ℝ) f) : C'.T (f ∘ Φ) p = C.T f (Φ p) :=
  h.D_map C C' hC p hf 0

theorem d_map (hf : MDifferentiable I 𝓘(ℝ,ℝ) f) : C'.d (f ∘ Φ) p = C.d f (Φ p) :=
  funext fun i => h.D_map C C' hC p hf i.succ

theorem Aform_map (v : TangentSpace J p) :
    C'.Aform p v = C.Aform (Φ p) (mfderiv J I Φ p v) := by
  ext i j
  rw [Setting.Aform_entry,Setting.Aform_entry]
  change sign i * g (Φ p) (mfderiv J I Φ p ((h.metric C.metric.toSmoothMetric).vectorDerivative
    (C'.e j) p v)) (mfderiv J I Φ p (C'.e i p)) = _
  rw [h.derivative C.metric.toSmoothMetric (C.smooth j) (fun p => hC p j),hC]
  rfl

theorem A_map (μ : Fin 4) : C'.A μ p = C.A μ (Φ p) := by
  rw [Setting.A,h.Aform_map C C' hC,hC]
  rfl

theorem r_map (i : Fin 3) : C'.r i p = C.r i (Φ p) := congrArg rot (h.A_map C C' hC p i.succ)

theorem q_map : C'.q p = C.q (Φ p) := congrArg rot (h.A_map C C' hC p 0)

theorem k_map (i j : Fin 3) : C'.k i j p = C.k i j (Φ p) := by
  refine ((h.metric C.metric.toSmoothMetric).secondForm_map C.metric.toSmoothMetric h.mdiff
    h.extensions h.dim (fun _ _ _ => rfl) C.clock (fun _ => rfl) C'.clock C'.timelike
    C.timelike p _ _).trans ?_
  rw [hC,hC]
  rfl

theorem a_map (i : Fin 3) : C'.a i p = C.a i (Φ p) := by
  have hn := h.normal C.metric.toSmoothMetric C.clock
  have H := h.derivative C.metric.toSmoothMetric
    (C.metric.toSmoothMetric.smooth_normal C.clock C.timelike) hn p
    (Curvature.normal J (inducedField J I Φ g) (t ∘ Φ) p)
  rw [hn] at H
  change g (Φ p) (mfderiv J I Φ p _) (mfderiv J I Φ p (C'.e i.succ p)) = _
  rw [hC]
  exact congrArg (fun v => g (Φ p) v (C.e i.succ (Φ p))) H

theorem S_map : C'.S p = C.S (Φ p) := by
  refine Finset.sum_congr rfl fun i _ => congrArg₂ (· - ·) ?_
    (Finset.sum_congr rfl fun k _ => ?_)
  · ext u v
    have he : (fun z => C'.A i.succ z u v) = (fun z => C.A i.succ z u v) ∘ Φ :=
      funext fun z => congrFun (congrFun (h.A_map C C' hC z i.succ) u) v
    change D J (C'.e i.succ) (fun z => C'.A i.succ z u v) p = _
    rw [he]
    exact h.D_map C C' hC p (C.smooth_A i.succ u v).mdifferentiable i.succ
  · rw [h.r_map C C' hC,h.A_map C C' hC]

theorem box_map (hf : SmoothScalar I f) : C'.box (f ∘ Φ) p = C.box f (Φ p) := by
  refine Finset.sum_congr rfl fun i _ => congrArg (sign i * ·) ?_
  refine (h.hessian C.metric.toSmoothMetric hf p _ _).trans ?_
  rw [hC]

theorem coulomb_map (hc : C.Coulomb) : C'.Coulomb := fun p =>
  (congrArg rot (h.S_map C C' hC p)).trans (hc (Φ p))

omit hC in
theorem vacuum_map (hv : C.metric.Vacuum) : C'.metric.Vacuum := by
  intro p
  ext v
  refine ((h.metric C.metric.toSmoothMetric).ricciJet_map C.metric.toSmoothMetric h.mdiff
    h.extensions h.dim (fun _ _ _ => rfl) 0 p v).trans ?_
  rw [hv (Φ p)]
  rfl

omit C' hC in
include C in
theorem stress_map (hf : SmoothScalar I f) (u v : TangentSpace J p) :
    Atoms.stress (g := inducedField J I Φ g) (f ∘ Φ) p u v =
      Atoms.stress (g := g) f (Φ p) (mfderiv J I Φ p u) (mfderiv J I Φ p v) := by
  rw [Atoms.stress_apply,Atoms.stress_apply,inducedField_apply,
    h.gradient C.metric.toSmoothMetric hf,h.deriv hf.mdifferentiable,h.deriv hf.mdifferentiable]
  rfl

omit hC in
theorem deformation_map (u v : TangentSpace J p) : Atoms.deformation C' p u v =
    Atoms.deformation C (Φ p) (mfderiv J I Φ p u) (mfderiv J I Φ p v) := by
  have hn := C.metric.toSmoothMetric.smooth_normal C.clock C.timelike
  have H (w : TangentSpace J p) := h.derivative C.metric.toSmoothMetric hn
    (h.normal C.metric.toSmoothMetric C.clock) p w
  rw [Atoms.deformation_apply,Atoms.deformation_apply,← H u,← H v]
  rfl

/-- The density of the regional identity restricts. -/
theorem bulk_map (hf : SmoothScalar I f) :
    Atoms.bulk C' (f ∘ Φ) p = Atoms.bulk C f (Φ p) := by
  rw [Atoms.bulk,Atoms.bulk,h.box_map C C' hC p hf,h.T_map C C' hC p hf.mdifferentiable,
    Atoms.contraction,Atoms.contraction]
  refine congrArg (_ + (1/2) * ·) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl
    fun k _ => ?_)
  rw [h.stress_map C p hf,h.deformation_map C C',hC,hC]

end Natural
end Curvature.ProductSlab.Etale
