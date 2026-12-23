import Curvature.Optical.Negative.Phase
import Curvature.Optical.SignedFaces.Basic
import Curvature.Strichartz.Parametrix.Phase

/-!
# The normal optical data of a signed phase

On the open part of a uniform normal product the function `U = σu_σ(·,θ)` satisfies `TU < 0` and
the eikonal equation. Its null lapse and the images of its fields V, L in the closed product are
the fields of `st:fd149-2:faces`.
-/

open Module Set Manifold IsManifold
open scoped Curvature.NormalFoliation ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical

open Angular (Space Sphere)
open ClosedData (times includeInterior)
open Lapse (UniformProduct)
open NormalData (Event)
open NormalizedPhase.Interval
open NormalizedPhase.Product (cutClock cut_clock)
open Strategy (Sign)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model
local notation "A₀" => 𝓘(ℝ,Event)

variable {S Λ : ℝ}

namespace Lapse.UniformProduct

variable (D : UniformProduct S Λ)

/-- The inclusion of the open product `(0,S) × ℝ³` into the closed one. -/
def inner : times 0 S × Space → D.times × Space :=
  SlabMetric.inner (J := D.times) Ioo_subset_Icc_self

theorem inner_etale : ProductSlab.Etale A₀ A D.inner :=
  SlabMetric.inner_etale (J := D.times) Ioo_subset_Icc_self

theorem incl_inner (p : times 0 S × Space) : incl (D.inner p) = includeInterior p := rfl

/-- The differential of the inclusion. -/
def push (p : times 0 S × Space) : TangentSpace A₀ p →L[ℝ] TangentSpace A (D.inner p) :=
  mfderiv A₀ A D.inner p

theorem push_deriv (p : times 0 S × Space) (v : TangentSpace A₀ p) :
    dι (D.inner p) (D.push p v) = (v : Event) :=
  SlabMetric.inner_deriv (J := D.times) Ioo_subset_Icc_self p v

theorem push_T (p : times 0 S × Space) : D.push p (D.base.T p) =
    normal A D.field (cutClock D.times) (D.inner p) :=
  D.slabMetric.inner_T Ioo_subset_Icc_self p

theorem push_pair (p : times 0 S × Space) (u v : TangentSpace A₀ p) :
    D.base.metric p u v = D.field (D.inner p) (D.push p u) (D.push p v) :=
  D.slabMetric.inner_pair Ioo_subset_Icc_self p u v

theorem push_gradient {f : D.times × Space → ℝ} (hf : SmoothScalar A f) (p : times 0 S × Space) :
    D.push p (gradient A₀ D.base.metric (f ∘ D.inner) p) = gradient A D.field f (D.inner p) :=
  D.slabMetric.inner_gradient Ioo_subset_Icc_self hf p

theorem push_time {f : D.times × Space → ℝ} (hf : SmoothScalar A f) (p : times 0 S × Space) :
    act D.base.T (f ∘ D.inner) p =
      mvfderiv A f (D.inner p) (normal A D.field (cutClock D.times) (D.inner p)) :=
  D.slabMetric.inner_time Ioo_subset_Icc_self hf p

theorem push_injective (p : times 0 S × Space) : Function.Injective (D.push p) := fun u v h =>
  (D.push_deriv p u).symm.trans ((congrArg (dι (D.inner p)) h).trans (D.push_deriv p v))

/-- The derivative of a function along a vector of the open product. -/
theorem push_apply {f : D.times × Space → ℝ} (hf : MDifferentiable A 𝓘(ℝ,ℝ) f)
    (p : times 0 S × Space) (v : TangentSpace A₀ p) :
    mvfderiv A₀ (f ∘ D.inner) p v = mvfderiv A f (D.inner p) (D.push p v) :=
  D.inner_etale.deriv hf p v

end Lapse.UniformProduct

namespace SignedFaces

variable {D : UniformProduct S Λ} (W : SignedFaces D) (σ : Sign) (θ : Sphere)

theorem U_smooth : SmoothScalar A fun q => W.U σ (q,θ) := (W.U_phase σ).smooth.fixed θ

/-- The function `U = σu_σ(·,θ)` as a normal optical function with `TU < 0`. -/
def optical : Negative D.base univ where
  dimension := finrank_euclideanSpace_fin
  vacuum := D.base_vacuum
  maximal := D.base_maximal
  isOpen := isOpen_univ
  U := (fun q => W.U σ (q,θ)) ∘ D.inner
  smooth := contMDiffOn_univ.mpr
    ((Coarea.scalar_contMDiff (W.U_smooth σ θ)).comp D.inner_etale.smooth)
  null p _ := by
    rw [D.push_pair,D.push_gradient (W.U_smooth σ θ)]
    exact (W.U_phase σ).null _ θ
  negative p _ := by
    rw [D.push_time (W.U_smooth σ θ)]
    have h := (W.U_phase σ).signed (D.inner p) θ
    rwa [one_mul] at h

theorem optical_U (p : times 0 S × Space) : (W.optical σ θ).U p = W.U σ (D.inner p,θ) := rfl

variable (p : times 0 S × Space)

theorem optical_b : (W.optical σ θ).b p = (W.U_phase σ).b (D.inner p) θ := by
  have h : act D.base.T (W.optical σ θ).U p = -1 * ((W.U_phase σ).b (D.inner p) θ)⁻¹ :=
    (D.push_time (W.U_smooth σ θ) p).trans ((W.U_phase σ).deriv_time D.temporal _ θ)
  rw [(W.optical σ θ).b_eq,h,neg_one_mul,inv_neg,neg_neg,inv_inv]

theorem optical_L : D.push p ((W.optical σ θ).L p) = (W.phase σ).ell (D.inner p) θ := by
  have hb := ((W.U_phase σ).b_pos (D.inner p) θ).ne'
  have h := congrArg (D.push p) ((W.optical σ θ).gradient_eq (mem_univ p))
  have hg : D.push p (gradient A₀ D.base.metric (W.optical σ θ).U p) =
      gradient A D.field (fun q => W.U σ (q,θ)) (D.inner p) := D.push_gradient (W.U_smooth σ θ) p
  rw [hg,(W.U_phase σ).gradient_eq D.temporal,one_mul,map_smul,W.optical_b] at h
  have he := congrArg (fun v => (W.U_phase σ).b (D.inner p) θ • v) h
  rw [smul_smul,smul_smul,mul_inv_cancel₀ hb,one_smul,one_smul] at he
  rw [← he,W.U_L,Strichartz.Phase.ell,one_smul]

theorem optical_V : D.push p ((W.optical σ θ).V p) = (W.U_phase σ).N (D.inner p) θ := by
  have h : (W.optical σ θ).L p = D.base.T p + (W.optical σ θ).V p := rfl
  have h₁ := W.optical_L σ θ p
  rw [h,map_add,D.push_T,W.U_L] at h₁
  exact add_left_cancel h₁

end SignedFaces

end Curvature.Optical
