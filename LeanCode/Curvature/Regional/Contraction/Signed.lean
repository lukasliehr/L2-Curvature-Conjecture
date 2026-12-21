import Curvature.Regional.Contraction
import Curvature.Regional.Contraction.Full
import Curvature.Registration.UnitAtoms

/-!
# Entry estimates on a signed reference slab

For `st:fm195-2:strip-energy`, keep the supplied labels, coefficients,
birth times and two full phases. The smallness condition puts the
phase coefficient between 1/2 and 2, yielding the factor 4π in the
restricted contraction estimate.
-/

open Filter MeasureTheory Set Module IsManifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Regional.Contraction

open Registration (SignedWitness)
open ScalarRegion (energy SmoothNear)
local notation "b₄" => (EuclideanSpace.basisFun (Fin 4) ℝ)

variable {terminal : Bool} {M η : ℝ} (W : SignedWitness terminal M η)
    {K : Type*} [Fintype K] {D : Set W.R.M} {z : K → W.R.M → ℝ} {E₁ F : ℝ≥0∞}

theorem entry_budget (u v : Slot) :
    (∑ k, (W.atoms.coeff k u v).c.budget) ≤ ENNReal.ofReal (M * η) := by
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) W.atoms.budget
  exact (Finset.single_le_sum (f := fun b => (W.atoms.coeff k u b).c.budget)
    (fun _ _ => zero_le) (Finset.mem_univ v)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, (W.atoms.coeff k a b).c.budget)
        (fun _ _ => zero_le) (Finset.mem_univ u))

theorem signed_entry (hM : 1 ≤ M) (_hη : 0 < η) (hsmall : 2*M*η ≤ 1/2)
    (u v : Slot) (hD : IsCompact D) (hz : SmoothNear (𝓡∂ 4) D z)
    (hE : energy W.R.cartan D z ≤ E₁)
    (hF : ∀ i θ r, fullFace (W.phases i) D z θ r ≤ F) :
    eLpNorm (entryField W.R.C u v z) 2 (W.R.dV.restrict D) ≤
      ENNReal.ofReal M * (ENNReal.ofReal (4*π*η) * F + ENNReal.ofReal (η^2) * E₁) := by
  have hc : (1:ℝ) ≤ 2 := by norm_num
  have hb (i : Fin 2) θ p : (W.phases i).b θ p ∈ Icc (2:ℝ)⁻¹ 2 :=
    ((W.bounds.phase i).small hsmall θ p).1
  let P := W.sources.family hc hb
  have hf : projectedFlux P D z ≤ F := retained_projected
    (W.sources.retains hc hb) hD.measurableSet hF
  have hh : mixedError W.R.cartan W.R.potential ≤ ENNReal.ofReal (M * η ^ 2) :=
    W.bounds.remainder
  have he := (spatial_le W.R.cartan D z).trans hE
  have h := entry (Γ := fun _ => W.sources.Γ) (ν := fun _ => W.sources.ν)
    b₄ W.R.potential (fun _ => P) (fun k => (W.atoms.coeff k u v).c) u v
    (fun k => (W.atoms.coeff k u v).represented hc hb (W.atoms.represents k u v))
    hD hz (entry_budget W u v) hh he (fun _ => hf)
  refine h.trans_eq ?_
  have h₀ := zero_le_one.trans hM
  have hπ : 2*√2*π*√2 = 4*π := by
    calc
      _ = 2*π*(√2)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring
  rw [← ENNReal.ofReal_mul (by positivity),hπ,ENNReal.ofReal_mul h₀,
    ENNReal.ofReal_mul h₀,ENNReal.ofReal_mul (by positivity : 0 ≤ 4*π),mul_add]
  exact congrArg₂ (· + ·) (by ac_rfl) (by ac_rfl)

theorem signed_second (hM : 1 ≤ M) (hη : 0 < η) (hsmall : 2*M*η ≤ 1/2)
    (j : Spatial) (hD : IsCompact D) (hz : SmoothNear (𝓡∂ 4) D z)
    (hE : energy W.R.cartan D z ≤ E₁)
    (hF : ∀ i θ r, fullFace (W.phases i) D z θ r ≤ F) :
    eLpNorm (secondField W.R.C j z) 2 (W.R.dV.restrict D) ≤
      ENNReal.ofReal M * (ENNReal.ofReal (4*π*η) * F + ENNReal.ofReal (η^2) * E₁) := by
  rw [second_eq,eLpNorm_neg]
  exact signed_entry W hM hη hsmall 0 j.succ hD hz hE hF

end Curvature.Regional.Contraction
