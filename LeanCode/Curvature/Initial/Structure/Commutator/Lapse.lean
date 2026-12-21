import Curvature.Initial.Structure.Commutator.Expansion
import Curvature.Initial.Structure.Commutator.Restriction

/-!
# The normal commutator applied to the lapse

Lemma 53.5 (`st:x3-067:leaf-commutators`).
The leaf divergence of B uses the derivative of the actual
restricted form. The last identity holds in every orthonormal
frame of the level at the chosen point.
-/

open Filter Module Set IsManifold Manifold VectorField
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels.Data

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    {p : M} {X : TangentField V M}

local notation "I" => 𝓘(ℝ,V)
local notation "J" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {f h : M → ℝ}
local notation "Z" => transport g u
local notation "N" => normal g u
local notation "a" => lapse g u
local notation "lg" => (fun r => Real.log (lapse g u r))

theorem lapse_flux (s : ℝ) (x : level U u s) :
    a x.val ^ 2 * D.commutator x.val =
      2 * g x.val (dP g u a x.val) (dP g u (q g u) x.val) +
        act (dP g u a) D.c x.val -
          2 * D.testDivergence (Tensor.ofFormField D.B) s (dP g u a) x := by
  let X := dP g u a
  let Y := fun r => D.raisedB r (X r)
  have he : D.flux a = D.c • X + (-2:ℝ) • Y := by
    rw [neg_smul,← sub_eq_add_neg]
    rfl
  have hp := x.property.1
  have hx := D.smooth_dP D.smooth_lapse
  have hy := D.smooth_Bgrad D.smooth_lapse
  have hb : D.adjustedDiv (D.flux a) x.val =
      act X D.c x.val + D.c x.val * D.levelLaplace a x.val +
        (-2:ℝ) * D.testDivergence (Tensor.ofFormField D.B) s X x := by
    rw [he,D.adjusted_linear hp (D.smooth_c.smul_section hx) hy,
      D.adjusted_smul hp hx D.smooth_c,D.adjusted_gradient D.smooth_lapse hp,
      D.adjusted_Bgrad s x D.smooth_lapse]
  unfold commutator
  change a x.val ^ 2 * (normalAction g u (fun r => (a r)⁻¹ * D.levelLaplace a r) x.val -
    (a x.val)⁻¹ * D.levelLaplace (normalAction g u a) x.val) = _
  rw [D.normal_laplace hp D.smooth_lapse,D.transport_laplace hp D.smooth_lapse,hb]
  dsimp only [X,q]
  ring

theorem lapse_commutator (s : ℝ) (x : level U u s) :
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    ∀ e : Basis (Fin 2) ℝ (TangentSpace J x), Observer.OrthoFrame (D.gamma s x).toBilinForm e →
      let v := D.grad s (a ∘ Subtype.val) x
      a x.val ^ 2 * D.commutator x.val =
      2 * g x.val (dP g u a x.val) (dP g u (q g u) x.val) -
      2 * (∑ i, ∑ j, D.restrict s D.B x (e i) (e j) *
        Tensor.evaluate Fin.elim0 ![e i,e j] (D.leafHessian s a x)) +
      (mvfderiv J (D.c ∘ Subtype.val) x v -
        2 * ∑ i, Tensor.evaluate Fin.elim0 ![e i,e i,v]
          (Tensor.covariantDerivative (finBasis ℝ Plane) (D.riemannian s).toSmoothMetric
            (Tensor.ofFormField (D.restrict s D.B)) x)) := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  intro e he v
  have hv : D.incl s x v = dP g u a x.val := D.grad_eq_proj s D.smooth_lapse x
  have hc : mvfderiv J (D.c ∘ Subtype.val) x v = act (dP g u a) D.c x.val := by
    have hh : mvfderiv J (D.c ∘ Subtype.val) x v =
        mvfderiv I D.c x.val (D.incl s x v) :=
      mfderiv_comp_apply x ((D.smooth_c.contMDiffAt
        (D.open_set.mem_nhds x.property.1)).mdifferentiableAt (by simp))
        ((D.embedded s).inclusion_smooth.mdifferentiable (by simp) x) v
    rw [hh,hv]
    rfl
  rw [D.lapse_flux,D.expand_Bgrad s x D.smooth_lapse D.smooth_B e he,hc,
    Finset.sum_add_distrib]
  simp only [D.derivative_B s x D.smooth_B,hv,D.restrict_apply]
  ring

end Curvature.Initial.LocalLevels.Data
