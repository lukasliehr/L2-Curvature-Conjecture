import Curvature.Weighted.Elliptic.Conjugation.Estimate

/-!
# Multiplication as a continuous linear map

`st:weighted-elliptic-b:conjugation` (1). The inverse weight map is
multiplication by the opposite power, with the same atlas-only
dependence of its norm.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
namespace CoreAtlas
variable [MeasurableSpace M] [BorelSpace M]
    (A : CoreAtlas M) (hg : IsRiemannian I g) {s : ℕ} {p δ γ : ℝ} (P : Profile p)
    (hs : s ≤ 2) (hγ : γ = δ + p)

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

def actProfile (hs : s ≤ 2) (hγ : γ = δ + p) (x : A.Space s δ) : A.Space s γ :=
  ((A.exists_repr hg hs).mp (A.profile_mem P hs hγ (A.mem_repr hs x))).choose

theorem actProfile_repr (x : A.Space s δ) : A.repr (A.actProfile hg P hs hγ x) =ᵐ[Harmonic.volumeMeasure hg]
    A.factorFn P * A.repr x :=
  ((A.exists_repr hg hs).mp (A.profile_mem P hs hγ (A.mem_repr hs x))).choose_spec

def actLinear (hs : s ≤ 2) (hγ : γ = δ + p) : A.Space s δ →ₗ[ℝ] A.Space s γ where
  toFun := A.actProfile hg P hs hγ
  map_add' x y := by
    refine A.space_ext ((A.actProfile_repr hg P hs hγ _).trans
      (EventuallyEq.trans ?_ (A.repr_add hg _ _).symm))
    filter_upwards [A.repr_add hg x y,A.actProfile_repr hg P hs hγ x,
      A.actProfile_repr hg P hs hγ y] with p hp hx hy
    simp only [Pi.mul_apply,Pi.add_apply,hp,hx,hy,mul_add]
  map_smul' t x := by
    refine A.space_ext ((A.actProfile_repr hg P hs hγ _).trans
      (EventuallyEq.trans ?_ (A.repr_smul hg _ _).symm))
    filter_upwards [A.repr_smul hg t x,A.actProfile_repr hg P hs hγ x] with p hp hx
    simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,hp,hx,RingHom.id_apply,mul_left_comm]

theorem act_bound (x : A.Space s δ) :
    ‖A.actLinear hg P hs hγ x‖ ≤ (A.profileCost P s).toReal * ‖x‖ := by
  have hb := A.profile_bound P hs hγ (A.mem_repr hs x).1
  rw [← A.norm_eq_of_ae hg _ (A.actProfile_repr hg P hs hγ x),← A.norm_eq x] at hb
  simpa only [ENNReal.toReal_mul,toReal_enorm] using!
    ENNReal.toReal_mono (ENNReal.mul_ne_top (A.profileCost_finite P s).ne enorm_lt_top.ne) hb

def multiplier (hs : s ≤ 2) (hγ : γ = δ + p) : A.Space s δ →L[ℝ] A.Space s γ :=
  (A.actLinear hg P hs hγ).mkContinuous _ (A.act_bound hg P hs hγ)

theorem multiplier_repr (x : A.Space s δ) :
    A.repr (A.multiplier hg P hs hγ x) =ᵐ[Harmonic.volumeMeasure hg] A.factorFn P * A.repr x :=
  A.actProfile_repr hg P hs hγ x

theorem multiplier_bound :
    ‖A.multiplier hg P hs hγ‖ₑ ≤ A.profileCost P s := by
  rw [← ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal ((A.multiplier hg P hs hγ).opNorm_le_bound
    ENNReal.toReal_nonneg (A.act_bound hg P hs hγ))).trans_eq
      (ENNReal.ofReal_toReal (A.profileCost_finite P _).ne)

def power (p : ℝ) (u : M → ℝ) := fun x => A.w x ^ p * u x

theorem power_repr (x : A.Space s δ) :
    A.repr (A.multiplier hg (Profile.exponential p) hs hγ x) =ᵐ[Harmonic.volumeMeasure hg]
      A.power p (A.repr x) :=
  (A.multiplier_repr hg _ hs hγ x).trans (.of_forall fun x => by
    rw [Pi.mul_apply,A.factorFn_exp]
    rfl)

theorem power_inverse {q : ℝ} (hδ : δ = γ + q) (he : p + q = 0) (x : A.Space s δ) :
    A.multiplier hg (Profile.exponential q) hs hδ
      (A.multiplier hg (Profile.exponential p) hs hγ x) = x := by
  refine A.space_ext ((A.power_repr hg hs hδ _).trans ?_)
  filter_upwards [A.power_repr hg hs hγ x] with y hy
  rw [power,hy,power,← mul_assoc,← Real.rpow_add (A.w_pos y),add_comm q p,he,
    Real.rpow_zero,one_mul]

def weightIso (A : CoreAtlas M) (hg : IsRiemannian I g) (hs : s ≤ 2) (hγ : γ = δ + p) : A.Space s δ ≃L[ℝ] A.Space s γ :=
  ContinuousLinearEquiv.equivOfInverse (A.multiplier hg (Profile.exponential p) hs hγ)
    (A.multiplier hg (Profile.exponential (-p)) hs (by rw [hγ,add_neg_cancel_right] : δ = γ + -p))
    (A.power_inverse hg hs hγ _ (add_neg_cancel _))
    (A.power_inverse hg hs _ hγ (neg_add_cancel _))

theorem weightIso_repr (x : A.Space s δ) :
    A.repr (A.weightIso hg hs hγ x) =ᵐ[Harmonic.volumeMeasure hg] A.power p (A.repr x) :=
  A.power_repr hg hs hγ x

theorem weightIso_inverse (x : A.Space s γ) :
    A.repr ((A.weightIso hg hs hγ).symm x) =ᵐ[Harmonic.volumeMeasure hg] A.power (-p) (A.repr x) :=
  A.power_repr hg hs (by rw [hγ,add_neg_cancel_right] : δ = γ + -p) x

theorem weightIso_bounds :
    ‖(A.weightIso hg hs hγ).toContinuousLinearMap‖ₑ ≤ A.profileCost (Profile.exponential p) s ∧
    ‖(A.weightIso hg hs hγ).symm.toContinuousLinearMap‖ₑ ≤
      A.profileCost (Profile.exponential (-p)) s :=
  ⟨A.multiplier_bound hg _ hs hγ,
    A.multiplier_bound hg _ hs (by rw [hγ,add_neg_cancel_right] : δ = γ + -p)⟩

end CoreAtlas
end Curvature.Weighted.Elliptic
