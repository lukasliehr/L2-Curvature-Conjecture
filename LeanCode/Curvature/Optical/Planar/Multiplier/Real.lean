import Curvature.Optical.Planar.Multiplier.Lists
import Curvature.Sobolev.VectorDistribution.Real

/-!
# Real list multiplication at either order

For `st:fm096-2:leaf-multiplier` the real compact core is preserved
by ordinary multiplication. Its density at every real order and the
closedness of the real subspace give the restriction, also for
negative-order distributions.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions SchwartzMap
noncomputable section

namespace Curvature.Optical.Planar.Multiplier

open Sharp (X)
open Sobolev (Hs Complexified)
open Sobolev.Complexified (embed)
open Sobolev.VectorDistribution (Test embedTest realInjection)
open Initial.ForcedStrip.Norms (testProduct)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m : X → ℝ} {a L : ℝ} {hm : ContDiff ℝ ∞ m}

def realProduct (hm : ContDiff ℝ ∞ m) (φ : Test 2 ℝ) : Test 2 ℝ :=
  ⟨fun x => m x * φ x,hm.mul φ.contDiff,φ.hasCompactSupport.mul_left,subset_univ _⟩

theorem embed_product (hm : ContDiff ℝ ∞ m) (φ : Test 2 ℝ) :
    embedTest (realProduct hm φ) = testProduct (coeff m) (smooth hm) (embedTest φ) := by
  ext x
  exact Complex.ofReal_mul _ _

namespace ComplexAction

variable (A : ComplexAction (Complexified E) hm a L)

theorem preserves (u : Hs.realSpace a 2 E) : A.op u.val ∈ Hs.realSpace a 2 E := by
  let B := (A.op.restrictScalars ℝ).comp (Hs.realSpace a 2 E).subtypeL
  have hc : IsClosed {v | B v ∈ Hs.realSpace a 2 E} :=
    Hs.isClosed_realSpace.preimage B.continuous
  refine closure_minimal ?_ hc (Hs.dense_real_compact (E := E) (d := 2) a u)
  rintro _ ⟨φ,hφ,rfl⟩
  let ψ : Core (Complexified E) :=
    ⟨fun x => embed (φ x),embed.toContinuousLinearMap.contDiff.comp (φ.smooth ⊤),
      hφ.comp_left (map_zero embed),subset_univ _⟩
  let ξ : 𝓢(X,E) := (show HasCompactSupport (fun x => m x • φ x) from hφ.smul_left).toSchwartzMap
    (hm.smul (φ.smooth ⊤))
  have he : readTest a ψ = Hs.ofSchwartz a (Hs.complexify φ) := by
    exact congrArg (Hs.ofSchwartz a) (by ext; rfl)
  have he' : readTest a (multiplyTest hm ψ) = Hs.ofSchwartz a (Hs.complexify ξ) := by
    change Hs.ofSchwartz a (coreSchwartz _) = _
    apply congrArg (Hs.ofSchwartz a)
    ext x : 1
    change (m x : ℂ) • embed (φ x) = embed (m x • φ x)
    rw [Complex.coe_smul,map_smul]
  change A.op (Hs.ofSchwartz a (Hs.complexify φ)) ∈ Hs.realSpace a 2 E
  rw [← he,A.core,he']
  exact Hs.complexify_fixed a ξ

def realOp : Hs.realSpace a 2 E →L[ℝ] Hs.realSpace a 2 E :=
  ((A.op.restrictScalars ℝ).comp (Hs.realSpace a 2 E).subtypeL).codRestrict _
    (fun u => A.preserves u)

theorem real_bound : ‖A.realOp‖ ≤ L :=
  A.realOp.opNorm_le_bound ((norm_nonneg _).trans A.bound)
    (fun u => A.op.le_of_opNorm_le A.bound u.val)

theorem real_distribution (u : Hs.realSpace a 2 E) (φ : Test 2 ℝ) :
    (realInjection a (A.realOp u)).val φ = (realInjection a u).val (realProduct hm φ) := by
  apply embed.injective
  rw [Sobolev.VectorDistribution.realInjection_apply,
    Sobolev.VectorDistribution.realInjection_apply,embed_product]
  exact A.distribution u.val (embedTest φ)

end ComplexAction
end Curvature.Optical.Planar.Multiplier
