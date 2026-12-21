import Curvature.Registration.SignedReference
import Curvature.Green.LogLapse.Bochner.Trace
import Curvature.Green.Laplacian

/-!
# Compact scalar tests on an actual reference leaf

Definition `st:fm195-1:signed-inputs` asks for the weak equation
for each matrix entry. Compute the trace in the given Coulomb frame
and integrate by parts on the complete spatial fibre. No extension
of the scalar test to the spacetime is needed.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.UnitSlab

open Harmonic (X laplacian)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "L" => 𝓘(ℝ,ℝ)

variable {terminal : Bool} (R : UnitSlab terminal) (s : R.J)
    (l : Spatial) (a b : Slot)

def potentialEntry (x : R.Slice s) : ℝ := R.potential.B l x.val a b

def potentialPair (ψ : R.Slice s → ℝ) : R.Slice s → ℝ :=
  Green.pair (R.γ s) (mvfderiv S (R.potentialEntry s l a b)) (mvfderiv S ψ)

def curlTest (ψ : R.Slice s → ℝ) (x : R.Slice s) := R.curlA l x.val a b * ψ x

theorem potentialEntry_smooth : ContMDiff S L ∞ (R.potentialEntry s l a b) :=
  (Coarea.scalar_contMDiff (R.potential.smooth l a b)).comp (R.slab.level s).smooth

theorem laplacian_frame (f : R.Slice s → ℝ) (x : R.Slice s) :
    laplacian (R.slab.level s).spatial f x = R.C.laplacian (R.cartan.level s) f x := by
  let e := R.C.leafFrame (R.cartan.level s) x
  have he := R.C.leafFrame_orthonormal (R.cartan.level s) x
  letI := tangent_finite S x
  rw [laplacian,SmoothMetric.divergence,LinearMap.trace_eq_matrix_trace ℝ e]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,Connection.Setting.laplacian]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← he.coord,R.C.leafFrame_apply]
  rfl

theorem potentialPair_frame (ψ : R.Slice s → ℝ) (x : R.Slice s) :
    R.potentialPair s l a b ψ x =
      ∑ i : Spatial, R.C.d (fun p => R.potential.B l p a b) x.val i *
        mvfderiv S ψ x (R.C.leafE S (R.j s) i x) := by
  let e : DivCurl.Frame (R.slab.level s).spatial x :=
    ⟨R.C.leafFrame (R.cartan.level s) x,R.C.leafFrame_orthonormal _ _⟩
  refine (Green.LogLapse.gradient_sum (R.slab.level s).spatial e
    (R.potentialEntry s l a b) ψ).symm.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  have he : e.val i = R.C.leafE S (R.j s) i x :=
    R.C.leafFrame_apply (R.cartan.level s) x i
  rw [he]
  have hd := mfderiv_comp_apply x ((R.potential.smooth l a b).mdifferentiable x.val)
    ((R.cartan.level s).smooth.mdifferentiable (by simp) x)
    (R.C.leafE S (R.j s) i x)
  erw [R.C.push_leafE (R.cartan.level s)] at hd
  exact congrArg (· * mvfderiv S ψ x (R.C.leafE S (R.j s) i x)) hd

theorem entry_equation (h : R.potentialEquation) (x : R.Slice s) :
    -laplacian (R.slab.level s).spatial (R.potentialEntry s l a b) x = R.curlA l x.val a b := by
  rw [R.laplacian_frame]
  exact h s x l a b

/-- Both sides of the weak identity are finite signed integrals. -/
def PotentialTests : Prop :=
  ∀ s : R.J, ∀ l a b, ∀ ψ : R.Slice s → ℝ, ContMDiff S L ∞ ψ → HasCompactSupport ψ →
    Integrable (R.potentialPair s l a b ψ) (R.μ s) ∧
    Integrable (R.curlTest s l a b ψ) (R.μ s) ∧
    (∫ x, R.potentialPair s l a b ψ x ∂R.μ s) = ∫ x, R.curlTest s l a b ψ x ∂R.μ s

theorem potential_tests (h : R.potentialEquation) : R.PotentialTests := by
  intro s l a b ψ hψ hK
  letI : SecondCountableTopology (R.Slice s) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let f := R.potentialEntry s l a b
  let γ := (R.slab.level s).spatial
  have hf : ContMDiffOn S L 2 f univ :=
    (R.potentialEntry_smooth s l a b).contMDiffOn.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have ht : Green.Test univ 1 ψ :=
    ⟨hψ.contMDiffOn.of_le (by simp), hK.comp_homeomorph (Homeomorph.Set.univ (R.Slice s))⟩
  have hp := Green.laplacian_parts γ isOpen_univ hf ht
  rw [integrableOn_univ,integrableOn_univ,setIntegral_univ,setIntegral_univ] at hp
  have he : R.curlTest s l a b ψ = -(fun x => ψ x * laplacian γ f x) := by
    funext x
    rw [curlTest,← R.entry_equation s l a b h,Pi.neg_apply,neg_mul,mul_comm]
  refine ⟨hp.2.1,he.symm ▸ hp.1.neg,?_⟩
  simp only [he,Pi.neg_apply,integral_neg]
  exact ((congrArg Neg.neg hp.2.2).trans (neg_neg _)).symm

end Curvature.Registration.UnitSlab
