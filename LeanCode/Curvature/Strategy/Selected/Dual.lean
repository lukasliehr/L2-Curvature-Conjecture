import Curvature.Strategy.Bootstrap.Dual
import Curvature.Strategy.Framed.Slab

/-!
# The scalar dual norms of a slab in the labels of its normal product

For the verification of `st:fd152-4:selected`. Composition with the leaf map `𝒳_t` is a bijection
of the real compact smooth test arrays. It carries the leaf measure and the squared lengths of the
scalar gradients to those of the product metric. The supremum over the gradient unit ball in (B9)
and (B10) is therefore the one over test arrays in the labels.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Strategy.Slab

open Optical
open Bel (ChartPoint)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,Harmonic.X)

universe u

/-- The length of a covector is invariant under an isometric diffeomorphism. -/
theorem covectorLength_pull {M N : Type*} [TopologicalSpace M] [ChartedSpace Harmonic.X M]
    [IsManifold S₃ ∞ M] [TopologicalSpace N] [ChartedSpace Harmonic.X N] [IsManifold S₃ ∞ N]
    (l : N ≃ₘ^∞⟮S₃,S₃⟯ M) {G : BilinearField S₃ M} (hG : SmoothMetric S₃ G)
    {h : BilinearField S₃ N} (hh : SmoothMetric S₃ h) (he : inducedField S₃ S₃ l G = h)
    {φ : M → ℝ} (hφ : ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ φ) (x : N) :
    Green.covectorLength h (mvfderiv S₃ (φ ∘ l)) x =
      Green.covectorLength G (mvfderiv S₃ φ) (l x) := by
  have hl : MDifferentiableAt S₃ S₃ l x := l.contMDiff.mdifferentiableAt (by simp)
  have hd (v : TangentSpace S₃ x) : mvfderiv S₃ (φ ∘ l) x v =
      mvfderiv S₃ φ (l x) (mfderiv S₃ S₃ l x v) :=
    DFunLike.congr_fun (mfderiv_comp x (hφ.mdifferentiableAt (by simp)) hl) v
  have hs : Function.Surjective (mfderiv S₃ S₃ l x) :=
    (l.mfderivToContinuousLinearEquiv (by simp) x).surjective
  set v := (h x).inverse (mvfderiv S₃ (φ ∘ l) x) with hv
  set w := (G (l x)).inverse (mvfderiv S₃ φ (l x)) with hw
  have h₁ : h x v = mvfderiv S₃ (φ ∘ l) x := (hh.invertible x).self_apply_inverse _
  have h₂ : G (l x) w = mvfderiv S₃ φ (l x) := (hG.invertible (l x)).self_apply_inverse _
  have h₃ : mfderiv S₃ S₃ l x v = w := by
    refine (hG.invertible (l x)).injective (ContinuousLinearMap.ext fun y => ?_)
    obtain ⟨u,rfl⟩ := hs y
    refine Eq.trans ?_ ((DFunLike.congr_fun h₁ u).trans
      ((hd u).trans (DFunLike.congr_fun h₂ _).symm))
    rw [← he]
    rfl
  rw [Green.covectorLength,Green.covectorLength,← hv,← hw,hd,h₃]

variable (S : Slab.{u}) (Ψ : Harmonic.X ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf S.zero) {ι : Type*}

/-- Real compact smooth test arrays in the labels. -/
def LabelTest (ψ : ι → Harmonic.X → ℝ) : Prop := ∀ a, ContDiff ℝ ∞ (ψ a) ∧ HasCompactSupport (ψ a)

/-- The pairing of an array on the product with a test array in the labels. -/
def labelPairing [Fintype ι] {s : ℝ} (B : Lapse.Framed s) (Z : ι → ChartPoint → ℝ) (t : ℝ)
    (ψ : ι → Harmonic.X → ℝ) : ℝ := ∫ x, ∑ a, Z a (t,x) * ψ a x ∂B.leaf t

/-- The square `‖dψ‖²_{2,t}` for the product metric. -/
def labelEnergy [Fintype ι] {s : ℝ} (B : Lapse.Framed s) (t : ℝ) (ψ : ι → Harmonic.X → ℝ) : ℝ :=
  ∑ a, ∫ x, Green.covectorLength (B.leafMetric t) (mvfderiv S₃ (ψ a)) x ^ 2 ∂B.leaf t

/-- Composition with the leaf map is a bijection of the test arrays. -/
theorem test_labels (t : S.J) {Φ : ι → S.Leaf t → ℝ} :
    S.LeafTest t Φ ↔ LabelTest fun a => Φ a ∘ S.labels Ψ t := by
  refine forall_congr' fun a => and_congr ⟨fun h => ?_,fun h => ?_⟩ ?_
  · exact contMDiff_iff_contDiff.mp (h.comp (S.labels Ψ t).contMDiff)
  · have := (contMDiff_iff_contDiff.mpr h).comp (S.labels Ψ t).symm.contMDiff
    refine this.congr fun z => ?_
    exact congrArg (Φ a) ((S.labels Ψ t).apply_symm_apply z).symm
  · let l := (S.labels Ψ t).toHomeomorph
    refine ⟨fun h => h.comp_homeomorph l,fun h => ?_⟩
    have h' : HasCompactSupport ((Φ a ∘ l) ∘ l.symm) := h.comp_homeomorph l.symm
    rwa [Function.comp_assoc,l.self_comp_symm] at h'

section Finite

variable [Fintype ι]

theorem integral_leaf (t : S.J) (F : S.Leaf t → ℝ) :
    ∫ x, F (S.labels Ψ t x) ∂(S.framed Ψ).leaf t = ∫ z, F z ∂S.μ t :=
  (S.framed_leaf Ψ t).integral_comp (S.labels Ψ t).toHomeomorph.measurableEmbedding F

theorem pairing_leaf (Z : ι → S.M → ℝ) (t : S.J) (Φ : ι → S.Leaf t → ℝ) :
    labelPairing (S.framed Ψ) (fun a z => Z a (S.coords Ψ z)) t (fun a => Φ a ∘ S.labels Ψ t) =
      S.testPairing Z t Φ :=
  S.integral_leaf Ψ t fun z => ∑ a, Z a z.val * Φ a z

theorem energy_leaf {t : S.J} {Φ : ι → S.Leaf t → ℝ} (h : S.LeafTest t Φ) :
    labelEnergy (S.framed Ψ) t (fun a => Φ a ∘ S.labels Ψ t) = S.testEnergy t Φ := by
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) (S.integral_leaf Ψ t
    fun z => Green.covectorLength (S.h t) (mvfderiv S₃ (Φ a)) z ^ 2)
  exact congrArg (· ^ 2) (covectorLength_pull (S.labels Ψ t)
    (S.maximal.slab.slice_metric t).toSmoothMetric
    ((S.framed Ψ).leaf_riemannian t.property).toSmoothMetric (S.framed_metric Ψ t) (h a).1 x)

/-- The scalar dual norm of a leaf is the supremum over the test arrays in the labels. -/
theorem dual_labels (Z : ι → S.M → ℝ) (t : S.J) : S.dual Z t =
    ⨆ (ψ : ι → Harmonic.X → ℝ) (_ : LabelTest ψ) (_ : labelEnergy (S.framed Ψ) t ψ ≤ 1),
      ENNReal.ofReal |labelPairing (S.framed Ψ) (fun a z => Z a (S.coords Ψ z)) t ψ| := by
  refine le_antisymm (iSup_le fun Φ => iSup₂_le fun h he => ?_)
    (iSup_le fun ψ => iSup₂_le fun h he => ?_)
  · rw [← S.pairing_leaf Ψ Z t Φ]
    exact le_iSup_of_le _ (le_iSup₂_of_le ((S.test_labels Ψ t).mp h)
      ((S.energy_leaf Ψ h).trans_le he) le_rfl)
  · let Φ : ι → S.Leaf t → ℝ := fun a => ψ a ∘ (S.labels Ψ t).symm
    have hψ : (fun a => Φ a ∘ S.labels Ψ t) = ψ := funext fun a => funext fun x =>
      congrArg (ψ a) ((S.labels Ψ t).symm_apply_apply x)
    have hΦ : S.LeafTest t Φ := (S.test_labels Ψ t).mpr (hψ ▸ h)
    have h₁ := S.energy_leaf Ψ hΦ
    have h₂ := S.pairing_leaf Ψ Z t Φ
    rw [hψ] at h₁ h₂
    rw [h₂]
    exact le_iSup_of_le Φ (le_iSup₂_of_le hΦ (h₁.symm.trans_le he) le_rfl)

end Finite
end Curvature.Strategy.Slab
