import Curvature.Elliptic.DifferenceQuotient.LocalBounds

/-!
# Local H² regularity on the entire domain

Lemma 11.30, `st:cz-b:difference-quotient`. The output is one ordered
Hessian on the original open set. Its restrictions agree with those
from every independent choice of cutoff and ellipticity constants.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Matrix.Norms.Frobenius RealInnerProductSpace ContDiff Distributions Topology ENNReal

noncomputable section

namespace Curvature.Elliptic.DifferenceQuotient
open Sobolev

variable {d : ℕ} {Ω : Opens (Domain d)} {K A : Set (Domain d)} {x : Domain d}
    {q : Domain d → Coefficient d} {G : Domain d → Domain d}

variable {u f : Domain d → ℝ} {H : Domain d → Gradient d (Domain d)}

def LocalHessian (Ω : Opens (Domain d)) (u : Domain d → ℝ)
    (H : Domain d → Gradient d (Domain d)) : Prop :=
  SquareLocal Ω H ∧ ∀ i j, HasWeakDeriv volume Ω [axis i,axis j] u (fun x => H x i j)

theorem local_hessian (hq : ContDiffOn ℝ ∞ q Ω) (hp : ∀ x ∈ Ω, (q x).PosDef)
    (hu : SquareLocal Ω u) (hw : HasWeakGradient Ω u G) (hg : SquareLocal Ω G)
    (hf : SquareLocal Ω f) (h : WeakDivergence Ω (applyField q G) f) :
    ∃ H, LocalHessian Ω u H := by
  have he (i j : Fin d) : ∃ w, SquareLocal Ω w ∧ HasWeakDeriv volume Ω [axis i,axis j] u w := by
    apply glue_derivatives hu
    intro K hs hK
    obtain ⟨η,δ,a,b,L,M,hη,hc,hk,hδ,hsub,hd,hb⟩ := compact_bounds hK hs hq hp
    have hA := hc.cthickening (r := δ)
    obtain ⟨H,ho,-,-⟩ := variable_interior hc hδ hsub hq hd hη hb hw
      (hu _ hsub hA) (hg _ hsub hA) (hf _ hsub hA) h
    have hs' : plateau η ≤ Ω := (plateau_subset hb.support).trans fun _ hx =>
      hsub (closedBall_subset_cthickening hx _ (mem_closedBall_self hδ.le))
    exact ⟨plateau η,fun x => H x i j,hk,hs',ho.hessian le_rfl i j,
      memLp_piLp_iff.mp (memLp_piLp_iff.mp ho.second i) j⟩
  choose T hT hD using he
  let H := fun x => (WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => T i j x :
    Gradient d (Domain d))
  refine ⟨H,fun K hs hK => ?_,hD⟩
  exact memLp_piLp_iff.mpr fun i => memLp_piLp_iff.mpr fun j => hT i j K hs hK

theorem LocalHessian.estimate (hH : LocalHessian Ω u H)
    {η : Domain d → ℝ} {δ a b L M : ℝ} (hK : IsCompact K) (hδ : 0 < δ)
    (hs : cthickening δ K ⊆ Ω) (hq : ContDiffOn ℝ ∞ q Ω)
    (hd : ∀ z ∈ cthickening δ K, ∀ v, ‖fderiv ℝ q z v‖ ≤ L * ‖v‖) (hη : ContDiff ℝ ∞ η)
    (hb : Bounds q η K a b L M) (hu : SquareLocal Ω u) (hw : HasWeakGradient Ω u G)
    (hg : SquareLocal Ω G) (hf : SquareLocal Ω f) (h : WeakDivergence Ω (applyField q G) f) :
    size H (volume.restrict (plateau η : Set (Domain d))) ≤
      constant d a b * (size f (volume.restrict (cthickening δ K)) +
        (L+M)*size G (volume.restrict (cthickening δ K))) := by
  have hA := hK.cthickening (r := δ)
  obtain ⟨T,ho,-,ht⟩ := variable_interior hK hδ hs hq hd hη hb hw
    (hu _ hs hA) (hg _ hs hA) (hf _ hs hA) h
  have hk : plateau η ≤ Ω := (plateau_subset hb.support).trans fun _ hx =>
    hs (closedBall_subset_cthickening hx _ (mem_closedBall_self hδ.le))
  have he (i j : Fin d) := ((hH.2 i j).restrict hk).unique (ho.hessian le_rfl i j)
  have heq : H =ᵐ[volume.restrict (plateau η : Set (Domain d))] T := by
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (he i)] with x hx
    exact PiLp.ext fun i => PiLp.ext fun j => hx i j
  exact le_trans (le_of_eq (congrArg ENNReal.toReal (eLpNorm_congr_ae heq))) ht

end Curvature.Elliptic.DifferenceQuotient
