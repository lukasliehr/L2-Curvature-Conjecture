import Curvature.Atoms.Setting.Slab
import Curvature.Strichartz.FixedFace.Arrays
import Curvature.Strichartz.FixedFace.Data
import Curvature.Strichartz.Parametrix.Hypotheses

/-!
# Framed maximal slabs in normal labels

For `st:a20-fixed-bands:estimates`. The wave data live on the product `[0,S] × ℝ³`, the parametrix
on a framed maximal slab over `[0,S]`. Both have the same normal labels if the points of the slab
are labelled by `(t,x)` through a diffeomorphism up to the caps which carries the clock and the
frame to those of the product. Then the metrics agree, the arrays of frame derivatives, the leaf
Hessian and the wave operator are those of the product, and the phases of the wave data are phases
of the parametrix.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strichartz.FixedFace

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open Harmonic (X)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock cut_clock)
open ProductSlab (Data Framed Etale)
open Temporal (Leaf inclusion)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "A₄" => 𝓡∂ 4

section Joint

variable {E F G H K L M N P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace L] [TopologicalSpace M]
    [TopologicalSpace N] [TopologicalSpace P] [ChartedSpace H M] [ChartedSpace K N]
    [ChartedSpace L P] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ F K}
    {I'' : ModelWithCorners ℝ G L} {Φ : N → M}

/-- Joint smoothness in a point and a parameter is preserved by maps with local extensions. -/
theorem joint_pullback {u : M × P → ℝ} (hu : SmoothScalar (I.prod I'') u)
    (hΦ : HasChartExtensions I' I Φ) :
    SmoothScalar (I'.prod I'') fun z : N × P => u (Φ z.1,z.2) := by
  rintro ⟨p,θ⟩ ⟨a,c⟩ hp
  rw [extChartAt_prod] at hp
  obtain ⟨f,W,R⟩ := hΦ p a (Φ p) hp.1 (mem_extChartAt_source _)
  obtain ⟨T,D,Q⟩ := hu (Φ p,θ) (Φ p,c) (by
    rw [extChartAt_prod]
    exact ⟨mem_extChartAt_source _,hp.2⟩)
  have hW : IsOpen (Prod.fst ⁻¹' W : Set (F × G)) := R.isOpen.preimage continuous_fst
  have hb : ContDiffOn ℝ ∞ (fun y : F × G => (f y.1,y.2)) (Prod.fst ⁻¹' W) :=
    (R.smooth.comp contDiff_fst.contDiffOn (mapsTo_preimage _ _)).prodMk contDiff_snd.contDiffOn
  have he : f (extChartAt I' a p) = extChartAt I (Φ p) (Φ p) := R.agrees p hp.1 R.mem
  refine ⟨fun y => T (f y.1,y.2),Prod.fst ⁻¹' W ∩ (fun y : F × G => (f y.1,y.2)) ⁻¹' D,
    hb.continuousOn.isOpen_inter_preimage hW Q.isOpen,⟨R.mem,?_⟩,
    Q.smooth.comp (hb.mono inter_subset_left) inter_subset_right,?_⟩
  · have h := Q.mem
    rw [extChartAt_prod] at h
    change (f (extChartAt I' a p),extChartAt I'' c θ) ∈ D
    rw [he]
    exact h
  · rintro ⟨z,ν⟩ hz hy
    rw [extChartAt_prod] at hz hy ⊢
    have hf : f (extChartAt I' a z) = extChartAt I (Φ p) (Φ z) := R.agrees z hz.1 hy.1
    have hD : (extChartAt I (Φ p) (Φ z),extChartAt I'' c ν) ∈ D := by
      have h : (f (extChartAt I' a z),extChartAt I'' c ν) ∈ D := hy.2
      rwa [hf] at h
    change T (f (extChartAt I' a z),extChartAt I'' c ν) = _
    rw [hf]
    have h := Q.agrees (Φ z,ν) (by
      rw [extChartAt_prod]
      exact ⟨R.mapsTo z hz.1 hy.1,hz.2⟩)
    rw [extChartAt_prod] at h
    exact h hD

end Joint

universe w

variable {M : Type w} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] {g : BilinearField A₄ M} {J : Time.Domain} {t : M → ℝ} {S : ℝ}
    {o : DivCurl.TimeOrientation A₄ g} [∀ s : J, ChartedSpace X (Leaf J t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]

/-- The points of the slab have the normal labels `Ψ(p) = (t,x)` of the product. The labels carry
the clock and the frame, hence also the metric and the normal flow, to those of the product. -/
structure NormalLabels (h : Atoms.FramedSlab g J t 0 S o) (D : Framed S)
    (Ψ : M ≃ₜ D.full.J × Space) : Prop where
  etale : Etale A₄ A Ψ
  clock : ∀ p, (Ψ p).1.val = t p
  frame : ∀ p μ, mfderiv A₄ A Ψ p (h.frame p μ) = (D.setting D.full).e μ (Ψ p)

/-- The phase `u_σ` of the product as a function on the slab and the directions. -/
def slabPhase (D : Data S) (Ψ : M → D.full.J × Space) (σ : Sign) (z : M × Sphere) : ℝ :=
  jointPhase D σ (Ψ z.1,z.2)

namespace NormalLabels

section Geometry

variable {h : Atoms.FramedSlab g J t 0 S o} {D : Framed S} {Ψ : M ≃ₜ D.full.J × Space}
  (L : NormalLabels h D Ψ)
include L

theorem clock_eq : t = cutClock D.full.J ∘ Ψ := funext fun p => (L.clock p).symm

/-- The labels are an isometry, since both frames are orthonormal. -/
theorem metric : g = inducedField A₄ A Ψ (D.metric D.full) := by
  funext p
  let b := h.frame p
  have key (i j : Fin 4) : g p (b i) (b j) =
      inducedField A₄ A Ψ (D.metric D.full) p (b i) (b j) := by
    rw [inducedField_apply,L.frame p i,L.frame p j,(D.setting D.full).gram]
    exact h.setting.gram p i j
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  rw [← b.sum_repr u,← b.sum_repr v]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,key]

variable {φ : D.full.J × Space → ℂ}

theorem partial_map (hφ : MDifferentiable A 𝓘(ℝ,ℂ) φ) (μ : Fin 4) :
    partialD h.setting (φ ∘ Ψ) μ = partialD (D.setting D.full) φ μ ∘ Ψ := by
  funext p
  have hc := ((hφ (Ψ p)).hasMFDerivAt.comp p (L.etale.mdiff p).hasMFDerivAt).mfderiv
  exact (DFunLike.congr_fun hc (h.frame p μ)).trans
    (congrArg (mfderiv A 𝓘(ℝ,ℂ) φ (Ψ p)) (L.frame p μ))

theorem spatial_map (hφ : MDifferentiable A 𝓘(ℝ,ℂ) φ) :
    spatialD h.setting (φ ∘ Ψ) = spatialD (D.setting D.full) φ ∘ Ψ :=
  funext fun p => congrArg (WithLp.toLp 2) (funext fun i =>
    congrFun (L.partial_map hφ i.succ) p)

theorem full_map (hφ : MDifferentiable A 𝓘(ℝ,ℂ) φ) :
    fullD h.setting (φ ∘ Ψ) = fullD (D.setting D.full) φ ∘ Ψ :=
  funext fun p => congrArg (WithLp.toLp 2) (funext fun i => congrFun (L.partial_map hφ i) p)

/-- The Christoffel coefficients of the frame are those of the product. -/
theorem gamma_map (i k l : Fin 3) (p : M) :
    Gamma h.setting i k l p = Gamma (D.setting D.full) i k l (Ψ p) := by
  have e₁ := L.metric
  have e₂ := L.clock_eq
  subst e₁ e₂
  exact congrFun (congrFun (L.etale.r_map (D.setting D.full) h.setting L.frame p i) l) k

theorem box_scalar {f : D.full.J × Space → ℝ} (hf : SmoothScalar A f) (p : M) :
    h.setting.box (f ∘ Ψ) p = (D.setting D.full).box f (Ψ p) := by
  have e₁ := L.metric
  have e₂ := L.clock_eq
  subst e₁ e₂
  exact L.etale.box_map (D.setting D.full) h.setting L.frame p hf

variable (hφ : SmoothParts A φ)
include hφ

theorem second_map : secondD h.setting (φ ∘ Ψ) = secondD (D.setting D.full) φ ∘ Ψ := by
  have h₁ : MDifferentiable A 𝓘(ℝ,ℂ) φ := fun p => hφ.mdifferentiable p
  refine funext fun p => congrArg (WithLp.toLp 2) (funext fun a => ?_)
  have h₂ := hφ.derivative (D.setting D.full) a.2.succ
  rw [L.partial_map h₁]
  exact congrFun (L.partial_map (fun q => h₂.mdifferentiable q) a.1.succ) p

theorem hessian_map : hessianD h.setting (φ ∘ Ψ) = hessianD (D.setting D.full) φ ∘ Ψ := by
  have h₁ : MDifferentiable A 𝓘(ℝ,ℂ) φ := fun p => hφ.mdifferentiable p
  refine funext fun p => congrArg (WithLp.toLp 2) (funext fun a => ?_)
  rw [L.second_map hφ]
  refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun l _ => ?_)
  rw [L.gamma_map,L.partial_map h₁]
  rfl

theorem box_map : boxD h.setting (φ ∘ Ψ) = boxD (D.setting D.full) φ ∘ Ψ :=
  funext fun p => Complex.ext (L.box_scalar hφ.re p) (L.box_scalar hφ.im p)

theorem spatial_time_map : spatialD h.setting (partialD h.setting (φ ∘ Ψ) 0) =
    spatialD (D.setting D.full) (partialD (D.setting D.full) φ 0) ∘ Ψ := by
  rw [L.partial_map fun q => hφ.mdifferentiable q]
  exact L.spatial_map fun q => (hφ.derivative (D.setting D.full) 0).mdifferentiable q

theorem spatial_box_map : spatialD h.setting (boxD h.setting (φ ∘ Ψ)) =
    spatialD (D.setting D.full) (boxD (D.setting D.full) φ) ∘ Ψ := by
  rw [L.box_map hφ]
  exact L.spatial_map fun q => (hφ.box (D.setting D.full)).mdifferentiable q

end Geometry

section Phase

variable {h : Atoms.FramedSlab g J t 0 S o} {D : Data S} {Ψ : M ≃ₜ D.full.J × Space}
  (L : NormalLabels h D.toFramed Ψ)
include L

/-- The phases of the wave data are phases of the parametrix on the slab. -/
theorem phase {Λ K ε m η : ℝ} (hW : WaveData D Λ K ε m η) (σ : Sign) :
    Phase A₄ g t σ.val (slabPhase D Ψ σ) := by
  have hs (θ : Sphere) := D.phase D.full σ θ
  have key (θ : Sphere) (p : M) : 0 < Coarea.slope A₄ g t (fun q => slabPhase D Ψ σ (q,θ)) p ∧
      mvfderiv A₄ (fun q => slabPhase D Ψ σ (q,θ)) p (normal A₄ g t p) =
        -σ.val * Coarea.slope A₄ g t (fun q => slabPhase D Ψ σ (q,θ)) p := by
    have e₁ := L.metric
    have e₂ := L.clock_eq
    subst e₁ e₂
    have h₁ := L.etale.slope (hs θ).metric.toSmoothMetric (hs θ).smooth_t (hs θ).smooth_u p
    have h₂ := (L.etale.deriv (hs θ).smooth_u.mdifferentiable p (normal A₄ (inducedField A₄ A Ψ
      (D.metric D.full)) (cutClock D.full.J ∘ Ψ) p)).trans (congrArg _ (L.etale.normal
        (hs θ).metric.toSmoothMetric (hs θ).smooth_t p))
    have e : (fun q => slabPhase D Ψ σ (q,θ)) = D.phi D.full σ θ ∘ Ψ := rfl
    rw [e,h₁,h₂]
    exact ⟨(hs θ).slope_pos _,(hs θ).signed _⟩
  exact Phase.of_equation h.slab.slab (joint_pullback (hW.joint σ) L.etale.extensions) σ.property
    (fun p θ => (key θ p).1) fun p θ => (key θ p).2

omit L [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M]
  [∀ s : J, ChartedSpace X (Leaf J t s)]
  [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)] in
/-- The parametrix on the slab is the parametrix on the product in the labels. -/
theorem wave_map (σ : Sign) (f : Space → ℂ) :
    wave (slabPhase D Ψ σ) f = wave (jointPhase D σ) f ∘ Ψ := rfl

end Phase

end NormalLabels
end Curvature.Strichartz.FixedFace
