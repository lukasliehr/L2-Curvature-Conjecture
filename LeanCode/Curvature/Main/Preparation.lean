import Curvature.Registration.Global.Improvement.Constants
import Curvature.Registration.Prefix.Parameters

/-!
# Common preparation for the main estimates

Definition 137.29 (`st:xt-208:preparation`). The output fields of the
classical extension are fixed before the signed input. Both downstream
comparisons use this input, its terminal estimates and a single family
witness, including its whole radius function. The low and higher
comparison radii are computed separately.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Main

open Registration
open Extension.Classical (Choices Setup ReferenceData)
open Extension.Classical.Final (Conclusion extensionConstant extensionConstant_ge)

universe u v w z a b

/-- All orders refer to the same selection. The stated low constant
can be any positive one realizing the extension theorem. -/
structure ExtensionData where
  choices : Choices
  setup : Setup choices
  C₀ : ℝ
  positive : 0 < C₀
  estimates : ∀ D : ReferenceData setup, Conclusion D.fields C₀ setup.Ctame setup.Cann

namespace ExtensionData
variable (E : ExtensionData)

def ofSetup {c : Choices} (s : Setup c) : ExtensionData where
  choices := c
  setup := s
  C₀ := extensionConstant s.C_low
  positive := lt_of_lt_of_le (by norm_num) (extensionConstant_ge s.C_low_ge)
  estimates := fun D => D.conclusion

abbrev Cext := max 1 E.C₀
theorem one_le : 1 ≤ E.Cext := le_max_left _ _
theorem low (D : ReferenceData E.setup) :
    (joined D).size ≤ ENNReal.ofReal E.Cext * D.input.δ :=
  (E.estimates D).2.1.1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)

end ExtensionData

set_option linter.checkUnivs false in
structure Preparation where
  extension : ExtensionData
  cStar : ℝ
  cap : cStar ∈ Ioc (0:ℝ) (1/2)
  M : ℝ
  η : ℝ
  signed : NormalizedInput.{a,b} extension.setup cStar extension.Cext M η
  terminal : Terminal.Bounds.{a,b,z,z,v,w} signed
  windows : Family.Witness.{u,v,w,z,a,b} extension.setup cStar extension.Cext M
  higher : Prefix.Parameters windows signed terminal

namespace Preparation
variable (P : Preparation.{u,v,w,z,a,b})

abbrev S : Global.Scales.{u,v,w,z,a,b} P.extension.setup P.cStar P.extension.Cext P.M P.η :=
  Global.Scales.ofWitness P.windows P.signed.toSignedReference
    P.higher.registered_size.2 P.higher.small P.higher.bulk

theorem signed_eq : P.S.signed = P.signed.toSignedReference := rfl
theorem witness_eq : P.S.W = P.higher.witness := rfl
theorem input_eq : P.higher.input = P.signed := rfl
theorem bounds_eq : P.higher.bounds = P.terminal := rfl
theorem constants_eq : P.S.F = P.higher.F := rfl
theorem size : P.η ∈ Ioc (0:ℝ) 1 := P.signed.size
theorem multiplier : 1 ≤ P.M := P.signed.comparison
theorem time_factor : P.S.cΩ = P.higher.c₁ := rfl

variable {K v₀ : ℝ} (hK : 0 ≤ K) (hv : 0 < v₀)

theorem radius_eq :
    P.S.W.r₁ hK hv P.S.size = P.higher.witness.r₁ hK hv P.higher.registered_size := rfl

theorem radii : P.S.r hK hv ∈ Ioc (0:ℝ) 1 ∧ P.higher.r hK hv ∈ Ioc (0:ℝ) 1 :=
  ⟨⟨P.S.r_pos hK hv,P.S.r_le_one hK hv⟩,
    P.higher.r_pos hK hv,P.higher.r_le_one hK hv⟩

theorem time_pos : 0 < P.S.T hK hv := P.S.T_pos hK hv

end Preparation
end Curvature.Main
