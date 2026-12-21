import Curvature.Sobolev.Compatibility
import Curvature.Sobolev.RealEmbedding
import Curvature.Sobolev.RealSobolev

/-!
# Real Sobolev differentiation and evaluation as continuous linear maps

The same real operators work for arbitrary finite Euclidean fibres,
including the symmetric subspace with its entry norm.

See `st:fd029-3:state`.
-/

open Filter MeasureTheory FourierTransform
open scoped BoundedContinuousFunction
noncomputable section

namespace Curvature.Sobolev.Hs

variable {d : ℕ} {s : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem frequency_real_smul (c : ℝ) (u : Hs.realSpace s d E) :
    (c • u : Hs.realSpace s d E).val.frequency =ᵐ[volume] c • u.val.frequency := by
  filter_upwards [Lp.coeFn_smul c u.val.stored] with ξ hξ
  change weight ξ ^ (-s) • (c • u.val.stored) ξ = _
  rw [hξ, Pi.smul_apply, smul_comm]
  rfl

/-- The order-shifting symbol as a bounded real-linear map. -/
def derivativeOp (s : ℝ) (α : MultiIndex d) :
    Hs.realSpace s d E →L[ℝ] Hs.realSpace (s - ((∑ i, α i : ℕ) : ℝ)) d E := by
  let D : Hs.realSpace s d E →ₗ[ℝ] Hs.realSpace (s - ((∑ i, α i : ℕ) : ℝ)) d E :=
    { toFun := Hs.realPartialClass α
      map_add' := by
        intro u v
        apply Subtype.ext
        apply Hs.frequency_ext
        refine (Hs.frequency_partialClass α (u.val + v.val)).trans
          (EventuallyEq.trans ?_ (Hs.frequency_add (Hs.partialClass α u.val)
            (Hs.partialClass α v.val)).symm)
        filter_upwards [Hs.frequency_add u.val v.val, Hs.frequency_partialClass α u.val,
          Hs.frequency_partialClass α v.val] with ξ hξ hu hv
        rw [Pi.add_apply, hu, hv, Hs.derivativeFrequency, hξ, Pi.add_apply, smul_add]
        rfl
      map_smul' := by
        intro c u
        apply Subtype.ext
        apply Hs.frequency_ext
        refine (Hs.frequency_partialClass α (c • u : Hs.realSpace s d E).val).trans
          (EventuallyEq.trans ?_ (frequency_real_smul c (Hs.realPartialClass α u)).symm)
        filter_upwards [frequency_real_smul c u, Hs.frequency_partialClass α u.val] with ξ hξ hu
        change Hs.derivativeFrequency α (c • u : Hs.realSpace s d E).val ξ =
          c • (Hs.partialClass α u.val).frequency ξ
        rw [hu, Hs.derivativeFrequency, Hs.derivativeFrequency, hξ, Pi.smul_apply, smul_comm] }
  exact D.mkContinuous 1 fun u => by rw [one_mul]; exact Hs.norm_partialClass_le α u.val

omit [FiniteDimensional ℝ E] in
theorem derivativeOp_bound (α : MultiIndex d) (u : Hs.realSpace s d E) :
    ‖derivativeOp s α u‖ ≤ ‖u‖ := Hs.norm_partialClass_le α u.val

theorem derivativeOp_weak (hs : 0 ≤ s) (α : MultiIndex d) (h : 0 ≤ s - ((∑ i, α i : ℕ) : ℝ))
    (u : Hs.realSpace s d E) :
    HasWeakPartial ⊤ α (Hs.realPhysical hs u) (Hs.realPhysical h (derivativeOp s α u)) := by
  rw [real_weakPartial_fourier,Hs.embedL2_realPhysical,Hs.embedL2_realPhysical]
  refine ((Hs.fourier_physical h (derivativeOp s α u).val).trans
    (Hs.frequency_partialClass α u.val)).trans ?_
  filter_upwards [Hs.fourier_physical hs u.val] with ξ hξ
  rw [hξ]
  rfl

variable [NeZero d]

/-- Evaluation with the supremum topology on the spatial representative. -/
def representativeMap (hs : (d : ℝ)/2 < s) :
    Hs.realSpace s d E →L[ℝ] (Domain d →ᵇ E) := by
  have hs₀ : 0 ≤ s := (by positivity : 0 ≤ (d : ℝ)/2).trans hs.le
  let R : Hs.realSpace s d E →ₗ[ℝ] (Domain d →ᵇ E) :=
    { toFun := fun u => BoundedContinuousFunction.ofNormedAddCommGroup
        (Hs.realRepresentative u) (Hs.realRepresentative_continuous hs u)
        _ (Hs.realRepresentative_bound hs u)
      map_add' := by
        intro u v
        have h : Hs.realRepresentative u + Hs.realRepresentative v =
            Hs.realRepresentative (u+v : Hs.realSpace s d E) := by
          apply Hs.realRepresentative_unique hs _ (hs₀ := hs₀)
            ((Hs.realRepresentative_continuous hs u).add (Hs.realRepresentative_continuous hs v))
          rw [map_add]
          exact ((Hs.realRepresentative_ae hs u hs₀).add
            (Hs.realRepresentative_ae hs v hs₀)).trans (Lp.coeFn_add _ _).symm
        exact BoundedContinuousFunction.ext fun x => congrFun h.symm x
      map_smul' := by
        intro c u
        have h : c • Hs.realRepresentative u = Hs.realRepresentative (c • u : Hs.realSpace s d E) := by
          apply Hs.realRepresentative_unique hs _ (hs₀ := hs₀)
            ((Hs.realRepresentative_continuous hs u).const_smul c)
          rw [map_smul]
          exact ((Hs.realRepresentative_ae hs u hs₀).const_smul c).trans (Lp.coeFn_smul c _).symm
        exact BoundedContinuousFunction.ext fun x => congrFun h.symm x }
  refine LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := Hs.realSpace s d E) (F := Domain d →ᵇ E) R (embeddingConstant d s).toReal fun u => ?_
  exact BoundedContinuousFunction.norm_le_of_nonempty.mpr (Hs.realRepresentative_bound hs u)

end Curvature.Sobolev.Hs
