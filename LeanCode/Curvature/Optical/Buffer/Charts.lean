import Curvature.Optical.Buffer.Product
import Curvature.Optical.NormalizedPhase.CutCharts.Coordinates

/-!
# The transported optical charts of a buffer

The inverse optical maps `X(t;z,y) = Ψ_{t,ω}⁻¹(z,y)` of `st:fm093-2:buffer-input` are smooth on
`[0,S] × (ℝ ⊕ T*_ωS²)` up to the caps, and `∂_tX = nN`. Hence the labels `(u,d_ωu)` are constant
on the integral curves of `nL`. Both facts come from the slice transport of the phase `-u`.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere ChartPlane planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open NormalData (Ψ)
open NormalizedPhase (AngularBasis label label_fst label_norm)

namespace BufferSlab

variable {S Λ A : ℝ} (B : BufferSlab S Λ) (θ : Sphere)

/-- The inverse optical charts `X(t;z,y) = Ψ_{t,ω}⁻¹(z,y)`. -/
def X (p : ℝ × PhaseSpace θ) : Space := Function.invFun (Ψ B.u p.1 θ) p.2

/-- The coordinate velocity `nN` of the null generator, `nL = ∂_t + nN`. -/
def velocity (p : ℝ × Space) : Space := B.slab.n p • B.N p θ

theorem velocity_neg {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) :
    B.product.velocity B.neg θ p = B.velocity θ p := by
  rw [NormalizedPhase.Product.velocity,B.neg_V hp]
  rfl

theorem X_eq {t : ℝ} {e : Space ≃ₘ[ℝ] PhaseSpace θ} (he : ∀ x, e x = Ψ B.u t θ x)
    (y : PhaseSpace θ) : B.X θ (t,y) = e.symm y := by
  have hf : ⇑e = Ψ B.u t θ := funext he
  rw [X,← hf]
  exact e.injective ((Function.invFun_eq (e.surjective y)).trans (e.apply_symm_apply y).symm)

namespace Charts

variable {B} (h : B.Charts A) {t : ℝ} (ht : t ∈ Icc 0 S)
include h ht

theorem left (x : Space) : B.X θ (t,Ψ B.u t θ x) = x := by
  obtain ⟨e,he⟩ := h.diffeo t ht θ
  rw [B.X_eq θ he,← he,e.symm_apply_apply]

theorem right (y : PhaseSpace θ) : Ψ B.u t θ (B.X θ (t,y)) = y := by
  obtain ⟨e,he⟩ := h.diffeo t ht θ
  rw [B.X_eq θ he,← he,e.apply_symm_apply]

omit ht

/-- The charts at time t are the initial ones carried by the flow of `nN`. -/
theorem flow : ∃ F G : ℝ × Space → Space,
    PrefixFlow (Icc 0 S) (B.product.velocity B.neg θ) F G ∧
      SliceDiffeo (Icc 0 S) (fun p : ℝ × Space => Ψ B.u p.1 θ p.2) (B.X θ) ∧
      ∀ t ∈ Icc 0 S, ∀ y, B.X θ (t,y) = F (t,B.X θ (0,y)) := by
  have h0 : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr B.pos.le
  obtain ⟨F,G,hF,-⟩ := (NormalizedPhase.Phase.flow.{0} B.neg_phase θ).2
  obtain ⟨e,he⟩ := h.diffeo 0 h0 θ
  let m : PhaseSpace θ ≃ₘ[ℝ] PhaseSpace θ := (ContinuousLinearEquiv.neg ℝ).toDiffeomorph
  have he' : ⇑(e.trans m) = Ψ B.neg 0 θ := funext fun x => by
    rw [B.optical_neg,← he]
    rfl
  obtain ⟨-,-,hs⟩ := NormalizedPhase.slice_transport B.neg_phase hF he'
  have hX : ∀ t ∈ Icc 0 S, ∀ y, B.X θ (t,y) = F (t,B.X θ (0,y)) := fun t ht y => by
    have hr := hs.right t ht (-y)
    rw [B.optical_neg,neg_inj] at hr
    have hl := h.left θ ht (F (t,(e.trans m).symm (-y)))
    rw [hr] at hl
    rw [hl,B.X_eq θ he]
    refine congrArg (fun w => F (t,w)) ?_
    change e.symm (-(-y)) = _
    rw [neg_neg]
  refine ⟨F,G,hF,⟨?_,?_,fun t ht => h.left θ ht,fun t ht => h.right θ ht⟩,hX⟩
  · intro z hz
    exact ((hs.smooth z hz).postcomp hz isOpen_univ (mem_univ _)
      contDiff_neg.contDiffOn).congr (.of_forall fun q => by
        change -Ψ B.neg q.1 θ q.2 = _
        rw [B.optical_neg,neg_neg])
  · rintro ⟨t,y⟩ hz
    have hn := (hs.inverse_smooth (t,-y) ⟨hz.1,mem_univ _⟩).precomp (a := fun q => (q.1,-q.2))
      isOpen_univ (mem_univ (t,y)) (contDiff_fst.prodMk contDiff_snd.neg).contDiffOn
      fun q hq => ⟨hq.1,mem_univ _⟩
    refine hn.congr ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [show q = (q.1,q.2) from rfl,hX q.1 hq.1 q.2,B.X_eq θ he]
    change F (q.1,e.symm (-(-q.2))) = _
    rw [neg_neg]

/-- The optical maps and their inverses are smooth in time and space, up to the caps. -/
theorem slices : SliceDiffeo (Icc 0 S) (fun p : ℝ × Space => Ψ B.u p.1 θ p.2) (B.X θ) :=
  (h.flow θ).choose_spec.choose_spec.2.1

/-- `∂_tX = nN` at fixed labels, one sided at the caps. -/
theorem X_deriv (ht : t ∈ Icc 0 S) (y : PhaseSpace θ) : HasDerivWithinAt
    (fun s => B.X θ (s,y)) (B.velocity θ (t,B.X θ (t,y))) (Icc 0 S) t := by
  obtain ⟨F,G,hF,-,hX⟩ := h.flow θ
  have hd := hF.solution (B.X θ (0,y)) t ht
  rw [← hX t ht y,B.velocity_neg θ (p := (t,_)) ht] at hd
  exact hd.congr (fun s hs => hX s hs y) (hX t ht y)

/-- The inverse chart at a fixed time. -/
theorem diffeo_symm (ht : t ∈ Icc 0 S) : ∃ e : Space ≃ₘ[ℝ] PhaseSpace θ,
    (∀ x, e x = Ψ B.u t θ x) ∧ ∀ y, e.symm y = B.X θ (t,y) := (h.slices θ).slice ht

/-- The phase in the transported charts is the first label. -/
theorem u_X (ht : t ∈ Icc 0 S) (y : PhaseSpace θ) : B.u (t,B.X θ (t,y),θ) = y.fst :=
  congrArg WithLp.fst (h.right θ ht y)

end Charts
end BufferSlab
end Curvature.Optical.Buffer
