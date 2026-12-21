import Curvature.Initial.LocalLevels.Basic

/-!
# Slice charts and intrinsic operators of a regular level

The charted structure is the one obtained by fixing the first
coordinate of the adapted charts. It is local to the statements so
that different parametrizations cause no instance ambiguity.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]

local notation "I" => 𝓘(ℝ,V)

abbrev Plane := EuclideanSpace ℝ (Fin 2)
local notation "J" => 𝓘(ℝ,Plane)

abbrev level (U : Set M) (u : M → ℝ) (s : ℝ) : Set M := {p | p ∈ U ∧ u p = s}

namespace Data

variable {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)

def split (D : Data g U u) : V ≃L[ℝ] ℝ × Plane :=
  ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_prod, finrank_self, D.dim,
    finrank_euclideanSpace_fin])

theorem adapted {p : M} (hp : p ∈ U) :
    ∃ A : Coarea.AdaptedChart U u D.split, p ∈ A.chart.source :=
  Coarea.adapted_chart D.split D.open_set hp D.smooth (D.surjective hp)

include D in
theorem embedded (s : ℝ) : IsEmbeddedSlice (V := V) ℝ Plane (level U u s) :=
  Coarea.embedded_level D.split (by simp [Plane]) D.open_set D.smooth
    (fun _ hp => D.surjective hp) s

variable (s : ℝ)

/-- The differential of the leaf inclusion. -/
def incl (q : level U u s) :
    letI := (D.embedded s).charted
    TangentSpace J q →L[ℝ] TangentSpace I q.val :=
  letI := (D.embedded s).charted
  mfderiv J I (Subtype.val : level U u s → M) q

theorem tangent_iff (q : level U u s) (v : TangentSpace I q.val) :
    letI := (D.embedded s).charted
    (∃ w, D.incl s q w = v) ↔ mvfderiv I u q.val v = 0 := by
  obtain ⟨A,hA⟩ := D.adapted q.property.1
  exact A.tangent_iff (D.embedded s) q hA v

theorem tangent_normal (q : level U u s) (v : TangentSpace I q.val) :
    letI := (D.embedded s).charted
    (∃ w, D.incl s q w = v) ↔ g q.val (normal g u q.val) v = 0 :=
  (D.tangent_iff s q v).trans (D.normal_iff q.property.1 v).symm

theorem proj_incl (q : level U u s) :
    letI := (D.embedded s).charted
    ∀ w, proj g u q.val (D.incl s q w) = D.incl s q w :=
  fun w => D.proj_of_tangent ((D.tangent_iff s q _).mp ⟨w,rfl⟩)

def restrict (T : BilinearField I M) :
    letI := (D.embedded s).charted
    BilinearField J (level U u s) :=
  letI := (D.embedded s).charted
  inducedField J I (Subtype.val : level U u s → M) T

theorem restrict_apply (T : BilinearField I M) (q : level U u s) :
    letI := (D.embedded s).charted
    ∀ v w, D.restrict s T q v w = T q.val (D.incl s q v) (D.incl s q w) :=
  fun _ _ => rfl

def gamma :
    letI := (D.embedded s).charted
    BilinearField J (level U u s) := D.restrict s g

theorem riemannian :
    letI := (D.embedded s).charted
    IsRiemannian J (D.gamma s) :=
  (D.embedded s).smooth_metric_of_positive D.metric

theorem leaf_connection :
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    IsLeviCivitaOn (D.riemannian s).toSmoothMetric.cov (D.gamma s) univ := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  exact (D.riemannian s).toSmoothMetric.isLeviCivitaOn isOpen_univ

def grad (f : level U u s → ℝ) :
    letI := (D.embedded s).charted
    TangentField Plane (level U u s) :=
  letI := (D.embedded s).charted
  gradient J (D.gamma s) f

def div :
    letI := (D.embedded s).charted
    TangentField Plane (level U u s) → level U u s → ℝ :=
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  Coarea.divergence (D.riemannian s).toSmoothMetric

def divForm :
    letI := (D.embedded s).charted
    ((q : level U u s) → Dual ℝ (TangentSpace J q)) → level U u s → ℝ :=
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  fun β => D.div s (fun q => ((D.riemannian s).flat q).symm (β q))

theorem grad_eq_proj {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U)
    (q : level U u s) :
    letI := (D.embedded s).charted
    D.incl s q (D.grad s (f ∘ Subtype.val) q) =
      proj g u q.val (gradient I g f q.val) := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  obtain ⟨w, hw⟩ := (D.tangent_iff s q _).mpr (D.proj_tangent q.property.1 (gradient I g f q.val))
  suffices w = D.grad s (f ∘ Subtype.val) q from this ▸ hw
  apply (D.riemannian s).toSmoothMetric.gradient_unique
  intro v
  have hc : mvfderiv J (f ∘ Subtype.val) q v = mvfderiv I f q.val (D.incl s q v) :=
    mfderiv_comp_apply q ((hf.contMDiffAt (D.open_set.mem_nhds q.property.1)).mdifferentiableAt
      (by simp)) ((D.embedded s).inclusion_smooth.mdifferentiable (by simp) q) v
  rw [hc, gamma, D.restrict_apply, hw, proj_apply, map_sub, map_smul,
    sub_apply, smul_apply, D.metric.gradient_pairing,
    (D.tangent_normal s q _).mp ⟨v,rfl⟩, smul_zero, sub_zero]

end Data
end Curvature.Initial.LocalLevels
