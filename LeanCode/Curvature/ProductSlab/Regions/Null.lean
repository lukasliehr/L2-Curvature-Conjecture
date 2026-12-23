import Curvature.Optical.PhaseSlab.Norms
import Curvature.ProductSlab.Regions.Data
import Curvature.ProductSlab.Regions.Divergence

/-!
# The null levels of an optical function

The geometric part of `st:improve1:fixed:regions`. For `ℓ = T - ∇w/|∇w|` one has
`dw(X) = -|∇w| 𝐠(X,ℓ)`. So the tangent space of the level is the orthogonal complement of the null
vector ℓ, which is future with `-𝐠(T,ℓ) = 1` and spans the normal line. The level is transverse to
the slices since `dt(ℓ) = 1/n`. The sections are regular levels of w on the slices.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.ProductSlab.NormalProduct

open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] {P : NormalProduct E M} {p : ℝ × M}

theorem lapse_ne (hp : p ∈ P.carrier) : P.slab.n p ≠ 0 := (P.slab.positive p.1 hp.1 p.2).ne'

/-- The flux density `-𝐠(X,T) = nX⁰` through the slices. -/
theorem time_flux (hp : p ∈ P.carrier) (X : ℝ × E) :
    -P.slab.metric p X (P.slab.T p) = P.slab.n p * X.1 := by
  have hn := lapse_ne hp
  have h : P.slab.metric p X (P.slab.T p) =
      -(P.slab.n p)^2 * X.1 * (P.slab.n p)⁻¹ + P.slab.slice p X.2 0 := P.slab.metric_apply p _ _
  rw [h,map_zero,add_zero]
  field_simp

/-- The metric is nondegenerate. -/
theorem metric_zero (hp : p ∈ P.carrier) {V : ℝ × E} (h : ∀ X, P.slab.metric p X V = 0) :
    V = 0 := by
  have hn := lapse_ne hp
  have h₁ : V.1 = 0 := by
    have h₂ := (Optical.PhaseSlab.T_pair P.slab hp.1 V).symm.trans (h _)
    exact (mul_eq_zero.mp (neg_eq_zero.mp h₂)).resolve_left hn
  have h₂ : P.slab.slice p V.2 V.2 = 0 := by
    have h₃ : -(P.slab.n p)^2 * 0 * V.1 + P.slab.slice p V.2 V.2 = 0 :=
      (P.slab.metric_apply p (0,V.2) V).symm.trans (h (0,V.2))
    rwa [mul_zero,zero_mul,zero_add] at h₃
  refine Prod.ext h₁ (by_contra fun hne => ?_)
  exact ((P.slab.riemannian p.1 hp.1).positive p.2 _ hne).ne' h₂

namespace OpticalFunction

variable (Q : P.OpticalFunction)

/-- The flux density `-𝐠(X,ℓ) = |∇w|⁻¹ dw(X)` through the levels. -/
theorem face_flux (hp : p ∈ P.carrier) (X : ℝ × E) : -P.slab.metric p X (Q.generator p) =
    TransportCap.lapse P.slab Q.w p * diff (Time.Domain.closedInterval P.pos) Q.w p X := by
  have hn := lapse_ne hp
  have hq := (Q.positive p hp).ne'
  let q := P.slab.length p (P.slab.grad p Q.w)
  have h₁ : P.slab.metric p X (Q.generator p) = -(P.slab.n p)^2 * X.1 * ((P.slab.n p)⁻¹ - 0) +
      P.slab.slice p X.2 (0 - q⁻¹ • P.slab.grad p Q.w) := P.slab.metric_apply p _ _
  have h₂ : P.slab.slice p X.2 (P.slab.grad p Q.w) =
      mvfderiv 𝓘(ℝ,E) (fun x => Q.w (p.1,x)) p.2 X.2 :=
    ((P.slab.riemannian p.1 hp.1).symm p.2 _ _).trans (P.slab.grad_pair hp.1 _ _)
  rw [h₁,zero_sub,map_neg,map_smul,h₂,smul_eq_mul,
    Optical.PhaseSlab.diff_split Q.smoothFunction hp.1 (D := P.slab),Q.equation p hp,
    TransportCap.lapse]
  change _ = q⁻¹ * (_ * q + _)
  have hq' : q ≠ 0 := hq
  field_simp
  ring

/-- **The levels are null.** The tangent space `ker dw` of the level is the orthogonal complement
of ℓ. The vector ℓ is null, future and normalized, and it spans the normal line. -/
theorem null_level (hp : p ∈ P.carrier) :
    (∀ X, diff (Time.Domain.closedInterval P.pos) Q.w p X =
      -(P.slab.length p (P.slab.grad p Q.w) * P.slab.metric p X (Q.generator p))) ∧
    diff (Time.Domain.closedInterval P.pos) Q.w p (Q.generator p) = 0 ∧
    P.slab.metric p (Q.generator p) (Q.generator p) = 0 ∧
    -P.slab.metric p (P.slab.T p) (Q.generator p) = 1 ∧ 0 < (Q.generator p).1 ∧
    ∀ V, (∀ X, diff (Time.Domain.closedInterval P.pos) Q.w p X = 0 → P.slab.metric p X V = 0) →
      ∃ a : ℝ, V = a • Q.generator p := by
  have hn := P.slab.positive p.1 hp.1 p.2
  have hq := Q.positive p hp
  have h₁ (X : ℝ × E) : diff (Time.Domain.closedInterval P.pos) Q.w p X =
      -(P.slab.length p (P.slab.grad p Q.w) * P.slab.metric p X (Q.generator p)) := by
    have h := Q.face_flux hp X
    rw [TransportCap.lapse,eq_inv_mul_iff_mul_eq₀ hq.ne'] at h
    rw [← h,mul_neg]
  have h₂ : -P.slab.metric p (P.slab.T p) (Q.generator p) = 1 := by
    rw [Optical.PhaseSlab.T_pair P.slab hp.1,neg_neg]
    change P.slab.n p * ((P.slab.n p)⁻¹ - 0) = 1
    rw [sub_zero,mul_inv_cancel₀ hn.ne']
  have h₃ : P.slab.metric p (Q.generator p) (Q.generator p) = 0 := by
    let q := P.slab.length p (P.slab.grad p Q.w)
    have h : P.slab.metric p (Q.generator p) (Q.generator p) =
        -(P.slab.n p)^2 * ((P.slab.n p)⁻¹ - 0) * ((P.slab.n p)⁻¹ - 0) +
          P.slab.slice p (0 - q⁻¹ • P.slab.grad p Q.w) (0 - q⁻¹ • P.slab.grad p Q.w) :=
      P.slab.metric_apply p _ _
    have hs : P.slab.slice p (P.slab.grad p Q.w) (P.slab.grad p Q.w) = q^2 :=
      (Real.sq_sqrt (Q.regular.square_pos hp.1).le).symm
    have hq' : q ≠ 0 := hq.ne'
    have hn' := hn.ne'
    rw [h,zero_sub,map_neg,map_neg,neg_apply,neg_neg,map_smul,map_smul,smul_apply,hs]
    simp only [smul_eq_mul]
    field_simp
    ring
  refine ⟨h₁,by rw [h₁,h₃,mul_zero,neg_zero],h₃,h₂,?_,fun V hV => ?_⟩
  · change 0 < (P.slab.n p)⁻¹ - 0
    rw [sub_zero]
    exact inv_pos.mpr hn
  · refine ⟨-P.slab.metric p (P.slab.T p) V,sub_eq_zero.mp (metric_zero hp fun X => ?_)⟩
    have h₄ := hV (X + P.slab.metric p X (Q.generator p) • P.slab.T p) (by
      rw [h₁,map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
      linear_combination P.slab.length p (P.slab.grad p Q.w) *
        P.slab.metric p X (Q.generator p) * h₂)
    rw [map_add,map_smul,add_apply,smul_apply,smul_eq_mul] at h₄
    rw [map_sub,map_smul,smul_eq_mul]
    linear_combination h₄

/-- The levels are transverse to the slices. -/
theorem transverse_level (hp : p ∈ P.carrier) :
    LinearMap.ker (diff (Time.Domain.closedInterval P.pos) Q.w p).toLinearMap ⊔
      LinearMap.ker (LinearMap.fst ℝ ℝ E) = ⊤ := by
  obtain ⟨-,h₁,-,-,h₂,-⟩ := Q.null_level hp
  refine top_unique fun X _ => Submodule.mem_sup.mpr
    ⟨(X.1 / (Q.generator p).1) • Q.generator p,?_,
      X - (X.1 / (Q.generator p).1) • Q.generator p,?_,add_sub_cancel _ _⟩
  · exact ((diff _ Q.w p).map_smul _ _).trans (by rw [h₁,smul_zero])
  · change X.1 - X.1 / (Q.generator p).1 * (Q.generator p).1 = 0
    rw [div_mul_cancel₀ _ h₂.ne',sub_self]

end OpticalFunction

namespace Region

variable (R : P.Region) {τ : ℝ}

/-- Each section is a smooth embedded surface or empty. -/
theorem edge_embedded (hτ : τ ∈ Icc R.r R.s) :
    IsEmbeddedSlice (V := E) ℝ (Coarea.RegularLevel.Free E) (R.edge τ) := by
  rcases h : R.level with _ | ⟨Q,c⟩
  · rw [(R.whole h).2.2.1 τ]
    refine ⟨?_,fun p hp => hp.elim⟩
    rw [finrank_euclideanSpace_fin,P.slab.dimension]
    norm_num
  · have h₁ : R.edge τ = Coarea.RegularLevel.level univ (fun x => Q.w (τ,x)) c := by
      rw [edge,h]
      exact Set.ext fun x => ⟨fun hx => ⟨mem_univ _,hx⟩,fun hx => hx.2⟩
    rw [h₁]
    exact (Q.regular.level (R.interval_subset hτ)).embedded c

end Region

end Curvature.ProductSlab.NormalProduct
