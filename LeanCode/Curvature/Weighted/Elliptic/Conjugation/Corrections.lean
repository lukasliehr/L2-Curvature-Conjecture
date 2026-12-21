import Curvature.Weighted.Elliptic.Conjugation.Identity
import Curvature.Weighted.Elliptic.Conjugation.Algebra

/-!
# Recovering the correction terms from bounded real multipliers

For `st:weighted-elliptic-b:conjugation` (3), apply the scalar rule
to cosine and sine of the logarithmic weight. The resulting two
identities isolate the correction terms using the central Laplacian.
This calculation uses no potential.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
open Conjugation

set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

namespace CoreAtlas
variable (A : CoreAtlas M)

abbrev CentralOperator := A.Space 2 (-1/2) →L[ℝ] A.Space 0 (-5/2)

def entryCost (B : ℝ≥0∞) (P Q : Profile 0) :=
  A.profileCost P 0 * (B * A.profileCost Q 2)

def cost₁ (B : ℝ≥0∞) :=
  A.entryCost B Profile.cosine Profile.sine + A.entryCost B Profile.sine Profile.cosine

def cost₂ (B : ℝ≥0∞) := B +
  A.entryCost B Profile.cosine Profile.cosine + A.entryCost B Profile.sine Profile.sine

theorem entryCost_finite {B : ℝ≥0∞} (hB : B < ⊤) (P Q : Profile 0) :
    A.entryCost B P Q < ⊤ :=
  ENNReal.mul_lt_top (A.profileCost_finite P _) (ENNReal.mul_lt_top hB (A.profileCost_finite Q _))

theorem costs_finite {B : ℝ≥0∞} (hB : B < ⊤) : A.cost₁ B < ⊤ ∧ A.cost₂ B < ⊤ :=
  ⟨ENNReal.add_lt_top.mpr ⟨A.entryCost_finite hB _ _,A.entryCost_finite hB _ _⟩,
    ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hB,A.entryCost_finite hB _ _⟩,
      A.entryCost_finite hB _ _⟩⟩

variable [MeasurableSpace M] [BorelSpace M]

theorem repr_sub (hg : IsRiemannian I g) {s : ℕ} {δ : ℝ} (u v : A.Space s δ) :
    A.repr (u-v) =ᵐ[Harmonic.volumeMeasure hg] A.repr u - A.repr v := by
  have he := A.repr_add hg (u-v) v
  rw [sub_add_cancel] at he
  filter_upwards [he] with p hp
  exact (eq_sub_iff_add_eq.mpr hp.symm)

end CoreAtlas

namespace AtlasData
variable [MeasurableSpace M] [BorelSpace M] (A : AtlasData hg) (L : A.CentralOperator)

def entry (L : A.CentralOperator) (P Q : Profile 0) : A.CentralOperator :=
  Conjugation.entry L
    (A.multiplier hg P (by decide : 0 ≤ 2) (add_zero _).symm)
    (A.multiplier hg Q (le_refl 2) (add_zero _).symm)

def correction₁ (L : A.CentralOperator) : A.CentralOperator :=
  A.entry L Profile.cosine Profile.sine - A.entry L Profile.sine Profile.cosine

def correction₂ (L : A.CentralOperator) : A.CentralOperator :=
  L - A.entry L Profile.cosine Profile.cosine - A.entry L Profile.sine Profile.sine

theorem entry_estimate {B : ℝ≥0∞} (hb : ‖L‖ₑ ≤ B) (P Q : Profile 0) :
    ‖A.entry L P Q‖ₑ ≤ A.entryCost B P Q :=
  entry_bound hb (A.multiplier_bound hg P _ _) (A.multiplier_bound hg Q _ _)

theorem correction_bound {B : ℝ≥0∞} (hb : ‖L‖ₑ ≤ B) :
    ‖A.correction₁ L‖ₑ ≤ A.cost₁ B ∧ ‖A.correction₂ L‖ₑ ≤ A.cost₂ B :=
  ⟨sub_bound (A.entry_estimate L hb _ _) (A.entry_estimate L hb _ _),
    sub_bound (sub_bound hb (A.entry_estimate L hb _ _)) (A.entry_estimate L hb _ _)⟩

def Represents (V : M → ℝ) (L : A.CentralOperator) : Prop :=
  ∀ x, A.repr (L x) =ᵐ[A.μ] operator hg V (A.repr x)

theorem entry_repr (hL : A.Represents 0 L) (P Q : Profile 0) (x : A.Space 2 (-1/2)) :
    A.repr (A.entry L P Q x) =ᵐ[A.μ] fun y => A.factorFn P y *
      (A.factorFn Q y * operator hg 0 (A.repr x) y +
        Q.d (A.logWeight y) * A.B₁ (A.repr x) y + Q.dd (A.logWeight y) * A.B₂ (A.repr x) y) := by
  let z := A.multiplier hg Q (le_refl 2) (show (-1/2:ℝ) = -1/2 + 0 from (add_zero _).symm) x
  have hz : A.repr z =ᵐ[A.μ] A.factorFn Q * A.repr x := A.multiplier_repr hg Q _ _ x
  have ho := operator_congr hg (V := (0 : M → ℝ)) (fun _ _ _ => MemLp.zero)
    (A.mem_repr le_rfl z).1 EventuallyEq.rfl hz
  have hr := A.profile_rule Q 0 (A.mem_repr le_rfl x).1
  refine (A.multiplier_repr hg P (by decide : 0 ≤ 2) (add_zero _).symm (L z)).trans ?_
  exact ((hL z).trans (ho.trans hr)).mono fun _ h => congrArg (_ * ·) h

theorem correction₁_repr (hL : A.Represents 0 L) (x : A.Space 2 (-1/2)) :
    A.repr (A.correction₁ L x) =ᵐ[A.μ] A.B₁ (A.repr x) := by
  refine (A.repr_sub hg (A.entry L Profile.cosine Profile.sine x)
    (A.entry L Profile.sine Profile.cosine x)).trans ?_
  filter_upwards [A.entry_repr L hL Profile.cosine Profile.sine x,
    A.entry_repr L hL Profile.sine Profile.cosine x] with y hs hc
  rw [Pi.sub_apply,hs,hc]
  exact sine_identity _ _ _ _

theorem correction₂_repr (hL : A.Represents 0 L) (x : A.Space 2 (-1/2)) :
    A.repr (A.correction₂ L x) =ᵐ[A.μ] A.B₂ (A.repr x) := by
  refine (A.repr_sub hg (L x - A.entry L Profile.cosine Profile.cosine x)
    (A.entry L Profile.sine Profile.sine x)).trans ?_
  filter_upwards [A.repr_sub hg (L x) (A.entry L Profile.cosine Profile.cosine x),hL x,
    A.entry_repr L hL Profile.cosine Profile.cosine x,
    A.entry_repr L hL Profile.sine Profile.sine x] with y he h hc hs
  rw [Pi.sub_apply,he,Pi.sub_apply,h,hs,hc]
  exact cosine_identity _ _ _ _

end AtlasData
end Curvature.Weighted.Elliptic
