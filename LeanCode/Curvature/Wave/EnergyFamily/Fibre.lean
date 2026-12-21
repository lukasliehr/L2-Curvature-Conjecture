import Curvature.Wave.EnergyFamily.Cost
import Curvature.Wave.EnergyFamily.Transfer

/-!
# Change of orthonormal coordinates in the system

For `st:fd029-1:energy-family`, conjugation preserves the fibre operator
norm exactly. The change of coordinates is linear on the coefficient
fields and carries the given weak equation to one on the coordinate
Sobolev completion.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace BoundedContinuousFunction
noncomputable section

namespace Curvature.Wave.Fibre

open Sobolev

variable {d q : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : E ≃ₗᵢ[ℝ] Eucl q)

def operator : (E →L[ℝ] E) →L[ℝ] Operator q :=
  (e.toContinuousLinearEquiv.arrowCongr e.toContinuousLinearEquiv).toContinuousLinearMap

theorem operator_apply (A : E →L[ℝ] E) (x : Eucl q) :
    operator e A x = e (A (e.symm x)) := rfl

theorem operator_map (A : E →L[ℝ] E) (x : E) : operator e A (e x) = e (A x) := by
  rw [operator_apply,e.symm_apply_apply]

theorem operator_norm (A : E →L[ℝ] E) : ‖operator e A‖ = ‖A‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_)
  · rw [operator_apply,e.norm_map]
    exact (A.le_opNorm _).trans_eq (congrArg (‖A‖ * ·) (e.symm.norm_map x))
  · simpa only [operator_map,e.norm_map] using (operator e A).le_opNorm (e y)

theorem operator_symmetric {A : E →L[ℝ] E} (hs : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫) :
    IsSelfAdjoint (operator e A) := by
  apply LinearMap.IsSymmetric.isSelfAdjoint
  intro u v
  obtain ⟨x,rfl⟩ := e.surjective u
  obtain ⟨y,rfl⟩ := e.surjective v
  change ⟪operator e A (e x),e y⟫ = ⟪e x,operator e A (e y)⟫
  rw [operator_map,operator_map,e.inner_map_map,e.inner_map_map,hs]

theorem operator_bounds {lam Λ : ℝ} {A : E →L[ℝ] E}
    (h : ∀ x, lam * ‖x‖^2 ≤ ⟪x,A x⟫ ∧ ⟪x,A x⟫ ≤ Λ * ‖x‖^2) (v : Eucl q) :
    lam * ‖v‖^2 ≤ ⟪v,operator e A v⟫ ∧ ⟪v,operator e A v⟫ ≤ Λ * ‖v‖^2 := by
  obtain ⟨x,rfl⟩ := e.surjective v
  rw [operator_map,e.inner_map_map,e.norm_map]
  exact h x

abbrev Field (d : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Eucl d →ᵇ (E →L[ℝ] E)

def coeff : Field d E →L[ℝ] Coeff d q :=
  (operator e).compLeftContinuousBounded (Eucl d)

theorem coeff_apply (a : Field d E) (x : Eucl d) : coeff e a x = operator e (a x) := rfl

theorem cost_eq (T : ℝ) (a : ℝ → Field d E) (b : Fin d → ℝ → Field d E) :
    familyCost T (coeff e ∘ a) (fun j => coeff e ∘ b j) = familyCost T a b := by
  have he (t : ℝ) :
      familyCorrection (coeff e ∘ a) (fun j => coeff e ∘ b j) t =
        coeff e (familyCorrection a b t) := by
    rw [familyCorrection,familyCorrection,map_smul,map_add,map_sum]
    rfl
  unfold familyCost
  simp only [he,coeff_apply,operator_norm]

theorem l2_familyNorm {ι : Type*} (S : Finset ι) (u : ι → L2Class d E) :
    familyNorm S (fun i => l2 e (u i)) = familyNorm S u := by
  simp only [familyNorm,l2_norm]

variable [FiniteDimensional ℝ E]

/-- At each time the equation of L² classes is the equality of their
representatives almost everywhere. The spatial terms use the actual
weak derivatives. -/
theorem equation (A : Field d E) (B : Fin d → Field d E)
    (u : Hs.realSpace 1 d E) (v g : L2Class d E) (w : Fin d → L2Class d E)
    (hw : ∀ j, HasWeakDeriv volume ⊤ [axis j] (Hs.realPhysical zero_le_one u) (w j))
    (he : ∀ᵐ x ∂volume, A x (v x) + ∑ j, B j x (w j x) = g x) :
    multiply (coeff e A) (l2 e v) + ∑ j, multiply (coeff e (B j)) (weakD j (h1 e u)) =
      l2 e g := by
  let L := fun j => multiply (coeff e (B j)) (weakD j (h1 e u))
  have hl (j) : (L j : Domain d → Eucl q) =ᵐ[volume] fun x => e (B j x (w j x)) := by
    unfold L
    rw [h1_weak e (hw j)]
    filter_upwards [multiply_ae (coeff e (B j)) (l2 e (w j)),l2_ae e (w j)] with x hx hx'
    rw [hx,hx',coeff_apply,operator_map]
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (multiply (coeff e A) (l2 e v)) (∑ j, L j),
    multiply_ae (coeff e A) (l2 e v),l2_ae e v,Lp.coeFn_finsetSum Finset.univ L,
    ae_all_iff.mpr hl,l2_ae e g,he] with x hx ha hv hsum hL hg h
  change (multiply (coeff e A) (l2 e v) + ∑ j, L j) x = _
  rw [hx,Pi.add_apply,ha,hv,coeff_apply,operator_map,hsum,Finset.sum_apply,hg,← h,
    map_add,map_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => hL j)

end Curvature.Wave.Fibre
