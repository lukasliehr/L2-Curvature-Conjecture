import Curvature.Optical.RayChart.Estimates
import Curvature.Strategy.Provisional.Broad

/-!
# The normal product of a prefix and its normalized phases

For `st:fd152-2:angular-charts`. The slab of a uniform datum is a normal product in the sense of
`st:fd119-1:phase`, and the phases `v_σ = σu_σ` are normalized phases on it. In Cartesian
coordinates both descriptions have the same connection. Hence the null lapse, the unit normal and
the screen fields agree, and the norms of `χ, d, κ̄, ζ` in the slice metric are the screen lengths.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Chart (Form Lin)
open Dispersive.Rays (TransportedDatum)
open Optical
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event Family Sign plus)
open Optical.NormalizedPhase (Phase Product scaled)
open Optical.Slab (side)

section Cartesian
variable {J : Time.Domain} (D : NormalSlab J Space Space)

theorem slab_metricIn (x : Space) : D.metricIn (chartAt Space x) = D.metric := by
  funext z
  change ClosedData.productForm (D.n z) (Atlas.coefficients (chartAt Space x) (D.h z.1) z.2) = _
  rw [NormalSlab.coefficients_self]
  rfl

/-- The connection of a normal product on `J × ℝ³` in Cartesian coordinates. -/
theorem slab_cov (p : Event) (Y : Event → Event) : D.cov p Y =
    fderivWithin ℝ Y (side J.carrier Space) p +
      ((ContinuousLinearMap.compL ℝ Event (Lin Event ℝ) Event (D.metric p).inverse).comp
        (Chart.koszul (fderivWithin ℝ D.metric (side J.carrier Space) p))).flip (Y p) := by
  have h : rep (chartAt Space p.2) Y = Y := by
    funext z
    exact frame_preferred (E := Space) (M := Space) z (Y z)
  rw [NormalSlab.cov,h,NormalSlab.covIn,NormalSlab.ΓIn,slab_metricIn]
  rfl

theorem slab_diff (f : Event → ℝ) (p : Event) :
    diff J f p = fderivWithin ℝ f (side J.carrier Space) p := rfl

end Cartesian

variable {S Λ : ℝ} {T : TransportedDatum S}

namespace UniformDatum
variable (h : UniformDatum T Λ) (σ : Sign)

/-- The slab of a uniform datum as a normal product with the lower metric bound `Λ⁻¹`. -/
def product : Product S Λ⁻¹ (Icc 0 S) := (h.buffer plus).product

theorem product_slice (p : Event) : h.product.h p = T.slab.slice p :=
  (h.buffer plus).product_h p

theorem product_metric : h.product.metric = T.slab.metric := by
  funext p
  rw [Product.metric,product_slice]
  rfl

/-- The connections of the two normal products agree. -/
theorem product_cov (Y : Event → Event) (p : Event) : h.product.cov Y p = T.slab.cov p Y := by
  rw [slab_cov,Product.cov,Product.Γ,product_metric]
  rfl

theorem product_second (Y : Event → Event) (p : Event) (v w : Space) :
    h.product.second Y p v w = T.slab.metric p (T.slab.cov p Y (0,v)) (0,w) := by
  rw [Product.second_apply,product_cov,product_metric]

theorem product_k (p : Event) : h.product.k p = T.slab.k p := by
  ext v w
  rw [Product.k_apply,product_cov,product_metric]
  rfl

/-- The normalized phase `v_σ = σu_σ` on the product. -/
theorem normalized_phase : Phase h.product (scaled σ (T.u σ)) := by
  have hn : (h.buffer σ).neg = scaled σ (T.u σ) := h.buffer_neg σ
  exact hn ▸ (h.buffer σ).neg_phase

variable {σ} {p : Event} (hp : p.1 ∈ Icc 0 S) (θ : Sphere)

theorem scaled_eq (σ : Sign) (q : Event) (θ : Sphere) :
    scaled σ (T.u σ) (q.1,q.2,θ) = T.v σ q θ := rfl

include hp

theorem product_b : h.product.b (scaled σ (T.u σ)) p θ = T.b σ p θ := by
  have hn : (h.buffer σ).neg = scaled σ (T.u σ) := h.buffer_neg σ
  rw [← hn]
  exact ((h.buffer σ).neg_b hp θ).trans (T.phase_b hp)

theorem product_V : h.product.V (scaled σ (T.u σ)) p θ = T.V σ p θ := by
  have hn : (h.buffer σ).neg = scaled σ (T.u σ) := h.buffer_neg σ
  rw [← hn]
  exact ((h.buffer σ).neg_V hp θ).trans (congrArg Prod.snd (T.phase_N hp))

theorem product_L : h.product.L (scaled σ (T.u σ)) p θ = (T.phase σ).L p θ := by
  rw [Product.L,h.product_V hp,PositivePhase.L,T.phase_N hp]
  rfl

theorem product_proj (v : Space) :
    ((0,h.product.proj (scaled σ (T.u σ)) p θ v) : Event) = (T.phase σ).proj p θ (0,v) := by
  rw [T.phase_proj hp,Product.proj,h.product_V hp,product_slice]
  rfl

private theorem cov_congr {Y Y' : Event → Event} (hY : ∀ q ∈ h.product.slab, Y q = Y' q) :
    h.product.cov Y p = h.product.cov Y' p := by
  have hq : p ∈ h.product.slab := ⟨hp,mem_univ _⟩
  rw [Product.cov,Product.cov,fderivWithin_congr hY (hY p hq),hY p hq]

/-- The second forms `χ` agree. -/
theorem product_chi (v w : Space) : h.product.chi (scaled σ (T.u σ)) p θ v w =
    ((T.phase σ).jet p θ).chi (0,v) (0,w) := by
  have hL : ∀ q ∈ h.product.slab,
      (fun q => h.product.L (scaled σ (T.u σ)) q θ) q = (fun q => (T.phase σ).L q θ) q :=
    fun q hq => h.product_L hq.1 θ
  rw [Product.chi_apply,Product.second_apply,h.cov_congr hp hL,product_cov,product_metric,
    h.product_proj hp,h.product_proj hp]
  rfl

theorem product_kappa (v : Space) : h.product.kappa (scaled σ (T.u σ)) p θ v =
    ((T.phase σ).jet p θ).kappa (0,v) := by
  rw [Product.kappa_apply,h.product_V hp,product_k,Jet.kappa_apply]
  have h₁ : ((T.phase σ).jet p θ).N = (0,T.V σ p θ) := T.phase_N hp
  have h₂ : ((T.phase σ).jet p θ).proj (0,v) =
      (0,h.product.proj (scaled σ (T.u σ)) p θ v) := (h.product_proj hp θ v).symm
  rw [h₁,h₂]
  rfl

private theorem space_diff {f g : Event → ℝ} (hg : ∀ q ∈ h.product.slab, g q = f q) (v : Space) :
    diff (Time.Domain.closedInterval T.pos) g p (0,v) =
      fderivWithin ℝ f h.product.slab p (0,v) := by
  have hq : p ∈ h.product.slab := ⟨hp,mem_univ _⟩
  rw [slab_diff]
  exact congrArg (fun A : Event →L[ℝ] ℝ => A (0,v)) (fderivWithin_congr hg (hg p hq))

private theorem jet_proj (v : Space) : ((T.phase σ).jet p θ).proj (0,v) =
    (0,h.product.proj (scaled σ (T.u σ)) p θ v) := (h.product_proj hp θ v).symm

theorem product_zeta (v : Space) : h.product.zeta (scaled σ (T.u σ)) p θ v =
    ((T.phase σ).jet p θ).zeta (0,v) := by
  rw [Product.zeta_apply,h.product_kappa hp,Product.dlogb_apply,Jet.zeta_apply,h.jet_proj hp]
  refine congrArg (((T.phase σ).jet p θ).kappa (0,v) + ·) (Eq.symm ?_)
  refine h.space_diff hp (fun q hq => ?_) _
  exact congrArg Real.log ((T.phase_b hq.1).trans (h.product_b hq.1 θ).symm)

/-- The slice gradient of `log n` is the differential of the first order data. -/
theorem product_slope (v : Space) : h.product.h p (h.product.a p) v =
    ((T.phase σ).jet p θ).dn (0,v) := by
  have hq : p ∈ h.product.slab := ⟨hp,mem_univ _⟩
  have hs : DifferentiableWithinAt ℝ (fun q => Real.log (h.product.n q)) h.product.slab p :=
    ((h.product.smooth_n_on.differentiableOn (by simp)) p hq).log (h.product.n_pos hq).ne'
  rw [Product.a,h.product.slope_pair hq,(h.product.slice_deriv hs hq).fderiv]
  exact (h.space_diff hp (fun _ _ => rfl) v).symm

theorem product_kappaBar (v : Space) : h.product.kappaBar (scaled σ (T.u σ)) p θ v =
    ((T.phase σ).jet p θ).U (0,v) := by
  rw [Product.kappaBar_apply,h.product_kappa hp,h.product_slope hp (σ := σ) θ,Jet.U_apply,
    Jet.v_apply,h.jet_proj hp]

theorem product_d : h.product.d (scaled σ (T.u σ)) p θ = ((T.phase σ).jet p θ).d := by
  have hN : ((T.phase σ).jet p θ).N = (0,T.V σ p θ) := T.phase_N hp
  rw [Product.d,h.product_V hp,h.product_slope hp (σ := σ) θ,product_k,Jet.d,Jet.delta,Jet.qn,hN]
  rfl

/-! ### The norms -/

/-- An orthonormal pair of the screen in both descriptions. -/
theorem exists_pair (σ : Sign) : ∃ e : Fin 2 → Space,
    (T.phase σ).ScreenPair p θ (fun a => (0,e a)) ∧
      (∀ a, e a ∈ h.product.screen (scaled σ (T.u σ)) p θ) ∧
        ∀ a c, h.product.h p (e a) (e c) = if a = c then 1 else 0 := by
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  obtain ⟨f,hf⟩ := PhaseSlab.exists_frame (T.phase σ) (p := p) hp hθ
  have he (a : Fin 2) : f a = (0,(f a).2) := by
    have h₂ : ((T.phase σ).proj p θ (f a)).1 = 0 :=
      PositivePhase.proj_horizontal (P := T.phase σ) (p := p) hp hθ (f a)
    rw [PhaseSlab.proj_of_mem (P := T.phase σ) (hf.mem a)] at h₂
    exact Prod.ext h₂ rfl
  have hl := (T.phase σ).laws hp hθ
  have hs : (T.phase σ).ScreenPair p θ f :=
    ⟨fun a => ⟨(hl.symm _ _).trans (hf.mem a).1,(hl.symm _ _).trans (hf.mem a).2⟩,hf.ortho⟩
  have hg (a c : Fin 2) : h.product.h p (f a).2 (f c).2 = T.slab.metric p (f a) (f c) := by
    rw [he a,he c,NormalSlab.metric_apply,product_slice]
    simp only [mul_zero,zero_add]
    rfl
  refine ⟨fun a => (f a).2,?_,fun a => ?_,fun a c => (hg a c).trans (hf.ortho a c)⟩
  · rwa [show (fun a => ((0,(f a).2) : Event)) = f from funext fun a => (he a).symm]
  · refine (Product.mem_screen _ _ _ _ _).mpr ?_
    have h₁ : T.slab.metric p ((T.phase σ).N p θ) (f a) = 0 :=
      (hl.symm _ _).trans (hf.mem a).2
    rw [T.phase_N hp,he a,NormalSlab.metric_apply] at h₁
    simp only [mul_zero,zero_add] at h₁
    rw [h.product_V hp,product_slice]
    exact h₁

/-- The norms of `χ, d, κ̄, ζ` for the slice metric are the screen lengths. -/
theorem product_norms : h.product.chiNorm (scaled σ (T.u σ)) p θ =
      (T.phase σ).size p θ (chiField T σ θ p) ∧
    |h.product.d (scaled σ (T.u σ)) p θ| = (T.phase σ).size p θ (defectField T σ θ p) ∧
    h.product.dualNorm p θ (h.product.kappaBar (scaled σ (T.u σ))) =
      (T.phase σ).size p θ (kappaBarField T σ θ p) ∧
    h.product.dualNorm p θ (h.product.zeta (scaled σ (T.u σ))) =
      (T.phase σ).size p θ (zetaField T σ θ p) := by
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  obtain ⟨e,he,h₀,h₁⟩ := h.exists_pair hp θ σ
  have hq : p ∈ h.product.slab := ⟨hp,mem_univ _⟩
  obtain ⟨hχ,-,hκ,hζ⟩ := (h.normalized_phase σ).screen_norms hq θ h₀ h₁
  have root {a b : ℝ} (ha : 0 ≤ a) (hb : a ^ 2 = b) : a = √b := by rw [← hb,Real.sqrt_sq ha]
  refine ⟨?_,?_,?_,?_⟩
  · refine (root (NormalizedPhase.formNorm_nonneg _ _) hχ).trans ?_
    rw [he.size hp hθ]
    refine Eq.trans ?_ (frameLength_two _ _).symm
    simp only [h.product_chi hp]
  · rw [defectField,size_scalar,h.product_d hp]
  · refine (root (NormalizedPhase.covectorNorm_nonneg _ _) hκ).trans ?_
    rw [he.size hp hθ]
    refine Eq.trans ?_ (frameLength_one _ _).symm
    simp only [h.product_kappaBar hp]
  · refine (root (NormalizedPhase.covectorNorm_nonneg _ _) hζ).trans ?_
    rw [he.size hp hθ]
    refine Eq.trans ?_ (frameLength_one _ _).symm
    simp only [h.product_zeta hp]

end UniformDatum

end Curvature.Strategy.Provisional
