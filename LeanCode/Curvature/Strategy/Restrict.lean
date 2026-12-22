import Curvature.Strategy.Arrays
import Curvature.Atoms.Setting.Strip
import Curvature.Introduction.Development.Slabs.Ambient

/-!
# Restriction of a framed slab to an earlier final time

For `st:strategyoftheproof:setting`. The restriction to `[0,s]` is the cut of the slab with
the restricted metric, clock and frame. The inclusion of the cut is smooth with invertible
differential, so frame derivatives, connection coefficients and curvature components of the
cut are the original ones at the same points, including the new final time face.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Strategy.Slab

open TimeCut (Cut restricted)

local notation "S₃" => 𝓘(ℝ,Harmonic.X)
local notation "A₄" => 𝓡∂ 4

universe u
variable (S : Slab.{u}) {s : ℝ} (h₀ : 0 < s) (hs : s ≤ S.τ)

theorem window (hs : s ≤ S.τ) : (Time.Domain.closedInterval h₀).carrier ⊆ S.J.carrier :=
  Icc_subset_Icc_right hs

/-- The cut of the slab at the times `[0,s]`. -/
def cutting : TimeCut.Structure A₄ S.t (Time.Domain.closedInterval h₀) :=
  TimeCut.restrict S.maximal.space (S.window h₀ hs)

/-- The restriction of a framed slab to `[0,s]`. -/
def restrict : Slab.{u} :=
  let K := Time.Domain.closedInterval h₀
  let C := S.cutting h₀ hs
  letI := C.charts
  letI := C.manifold
  letI := TimeCut.leafCharts (t := S.t) (K := K) (J := S.J) (S.window h₀ hs)
  letI := TimeCut.leafManifold (t := S.t) (K := K) (J := S.J) (S.window h₀ hs)
  let e (p : Cut S.t K) := (S.frame p.val).map (C.invertible p).choose.symm.toLinearEquiv
  have he (p : Cut S.t K) (i : Fin 4) : mfderiv A₄ A₄ Subtype.val p (e p i) = S.frame p.val i := by
    rw [← (C.invertible p).choose_spec]
    exact (C.invertible p).choose.apply_symm_apply _
  { M := Cut S.t K
    g := C.metric S.g
    t := restricted S.t K
    o := (C.temporalSpace S.maximal.space (S.window h₀ hs)).slab.orientation
    τ := s
    positive := h₀
    maximal := S.maximal.restriction h₀ (S.window h₀ hs)
    frame := e
    orthonormal := by
      intro p i k
      rw [ContinuousLinearMap.toBilinForm_apply,C.metric_apply,he,he]
      exact S.orthonormal _ _ _
    first := by
      intro p
      apply (C.invertible p).injective
      rw [he,S.first]
      exact (C.normal S.metric S.maximal.slab.clock p).symm
    smooth := fun i => Atoms.FramedSlab.smooth_restrict C (S.smooth i) _ fun p => he p i }

/-- The inclusion of the restriction. -/
def inc : (S.restrict h₀ hs).M → S.M := Subtype.val

theorem inc_injective : Function.Injective (S.inc h₀ hs) := Subtype.val_injective

theorem inc_range : range (S.inc h₀ hs) = S.cut s := Subtype.range_coe

theorem restrict_τ : (S.restrict h₀ hs).τ = s := rfl

theorem restrict_t (p : (S.restrict h₀ hs).M) : (S.restrict h₀ hs).t p = S.t (S.inc h₀ hs p) := rfl

theorem inc_smooth : ContMDiff A₄ A₄ ∞ (S.inc h₀ hs) := (S.cutting h₀ hs).smooth

theorem inc_extensions : HasChartExtensions A₄ A₄ (S.inc h₀ hs) := (S.cutting h₀ hs).extensions

theorem inc_embedding : Topology.IsClosedEmbedding (S.inc h₀ hs) :=
  (isClosed_Icc.preimage S.maximal.clock_smooth.continuous).isClosedEmbedding_subtypeVal

/-- The inclusion is isometric. -/
theorem inc_metric (p : (S.restrict h₀ hs).M) (u v : TangentSpace A₄ p) :
    (S.restrict h₀ hs).g p u v = S.g (S.inc h₀ hs p) (mfderiv A₄ A₄ (S.inc h₀ hs) p u)
      (mfderiv A₄ A₄ (S.inc h₀ hs) p v) := rfl

/-- The restricted frame is the original one. -/
theorem inc_frame (μ : Fin 4) (p : (S.restrict h₀ hs).M) :
    mfderiv A₄ A₄ (S.inc h₀ hs) p ((S.restrict h₀ hs).e μ p) = S.e μ (S.inc h₀ hs p) := by
  let C := S.cutting h₀ hs
  letI := C.charts
  exact (C.cutLinear_apply p _).symm.trans ((C.cutLinear p).apply_symm_apply _)

theorem restrict_n (p : (S.restrict h₀ hs).M) : (S.restrict h₀ hs).n p = S.n (S.inc h₀ hs p) :=
  (S.cutting h₀ hs).lapse S.metric S.maximal.slab.clock p

variable {S}

theorem scalar_inc {φ : S.M → ℝ} (h : SmoothScalar A₄ φ) :
    SmoothScalar A₄ (φ ∘ S.inc h₀ hs) := h.comp (S.inc_extensions h₀ hs)

/-- Frame derivatives restrict. -/
theorem restrict_d {φ : S.M → ℝ} (h : MDifferentiable A₄ 𝓘(ℝ,ℝ) φ) (μ : Fin 4)
    (p : (S.restrict h₀ hs).M) :
    (S.restrict h₀ hs).d μ (φ ∘ S.inc h₀ hs) p = S.d μ φ (S.inc h₀ hs p) := by
  have hc := mfderiv_comp_apply p (h (S.inc h₀ hs p))
    ((S.inc_smooth h₀ hs).mdifferentiable (by simp) p) ((S.restrict h₀ hs).e μ p)
  rw [S.inc_frame h₀ hs] at hc
  exact hc

variable (S)

/-- The Levi-Civita derivative restricts. -/
theorem restrict_derivative {Y : ∀ p : S.M, TangentSpace A₄ p}
    {Z : ∀ p : (S.restrict h₀ hs).M, TangentSpace A₄ p} (hY : SmoothField A₄ Y)
    (hZ : SmoothField A₄ Z)
    (hm : ∀ p, mfderiv A₄ A₄ (S.inc h₀ hs) p (Z p) = Y (S.inc h₀ hs p))
    (p : (S.restrict h₀ hs).M) (v : TangentSpace A₄ p) :
    mfderiv A₄ A₄ (S.inc h₀ hs) p ((S.restrict h₀ hs).metric.vectorDerivative Z p v) =
      S.metric.vectorDerivative Y (S.inc h₀ hs p) (mfderiv A₄ A₄ (S.inc h₀ hs) p v) :=
  SmoothMetric.vectorDerivative_map _ S.metric.toSmoothMetric
    ((S.inc_smooth h₀ hs).mdifferentiable (by simp)) (S.inc_extensions h₀ hs) rfl
    (S.inc_metric h₀ hs) hZ hY hm p v

/-- The connection coefficients restrict. -/
theorem restrict_conn (μ α β : Fin 4) (p : (S.restrict h₀ hs).M) :
    (S.restrict h₀ hs).conn μ α β p = S.conn μ α β (S.inc h₀ hs p) := by
  have h := S.restrict_derivative h₀ hs (S.smooth β) ((S.restrict h₀ hs).smooth β)
    (S.inc_frame h₀ hs β) p ((S.restrict h₀ hs).e μ p)
  rw [S.inc_frame h₀ hs μ p] at h
  rw [conn_eq,conn_eq,S.inc_metric h₀ hs,S.inc_frame h₀ hs α p]
  exact congrArg (fun v => S.g (S.inc h₀ hs p) v (S.e α (S.inc h₀ hs p))) h

end Curvature.Strategy.Slab
