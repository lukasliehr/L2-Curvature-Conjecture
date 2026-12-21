import Curvature.Registration.Prefix.Jets.Norms
import Curvature.Registration.Prefix.Parameters

/-!
# Full covariant curvature derivatives on a registered window

Definition `jet:setting`. The common geometry and energy witness are
separate from the product, coefficient and atom hypotheses. The latter
are instantiated with the actual uniform bounds only when those data
are supplied. The energies use each member's own graph, all its optical
faces and the unchanged terminal potential.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Prefix.Jets

open Extension.Classical (Choices Setup)
universe u v w z a b r
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow.{u,v,w,z} K v₀} {A : NormalizedInput.{a,b} s cStar Cext M η}
    {ι : Type*}

structure Setting (A : NormalizedInput.{a,b} s cStar Cext M η)
    (_P : Family.Registered W F A.toSignedReference ι) (j : ℕ) (ηE ME : ℝ) : Prop where
  positive : 1 ≤ j
  energy : Family.EnergyWitness.{u,v,w,z,a,b,0} F.Λ F.C' M ηE ME
  size : η ∈ Ioc (0:ℝ) ηE
  small : 2*M*η ≤ 1/2
  bulk : 36 * Regional.bulkConstant (2*M) * η ≤ 1

namespace Setting

variable {P : Family.Registered W F A.toSignedReference ι}
    {j : ℕ} {ηE ME : ℝ} (h : Setting A P j ηE ME) (i : ι)

theorem geometry :
    let I := P.I i
    let R := I.cap.R
    (I.G.capParameters I.size).η = F.C' * η ∧
    (I.G.capParameters I.size).ℓ = F.C * W.d ∧
    0 < (F.R₁ + F.Rin)/2 ∧ (F.R₁ + F.Rin)/2 ≤ F.radius W.d 0 ∧
    (P.comparison i).setting.region.Ω = I.G.Ω ∧
    (∀ p, R.n p ∈ Icc (1/2) 1) ∧ R.PotentialTests := by
  intro I R
  exact ⟨rfl,rfl,half_pos (add_pos F.R₁_pos F.pos),I.G.terminal_radius,
    P.cylinder_region i,fun p => ⟨I.cap.B.bounds.lapse p,R.cartan.lapse_le p⟩,
    I.cap.B.weak_potential⟩

include h in
theorem strip (q : ℕ) : (P.I i).EnergyBounds ((P.I i).cap.R.w q) ME :=
  h.energy.strip rfl rfl h.size.2 (P.I i) _ ((P.I i).jet_smooth q)

end Setting

section Parameters

variable {V : Family.Witness.{u,v,w,z,a,b} s cStar Cext M}
    {B : Terminal.Bounds.{a,b,z,z,v,w} A}
    {P : Parameters V A B} {hK : 0 ≤ K} {hv : 0 < v₀}
    {Tlow : ℝ} {m : ℕ} {X : PhysicalPrefix.{u,v,w,z} K v₀ Tlow η (P.r hK hv) m}
    {l t : X.W.J} {hlt : l < t} (Z : P.Registered hK hv X l t hlt ι)

theorem setting {j : ℕ} (hj : 1 ≤ j) :
    Setting A Z.family j P.ηE P.ME :=
  ⟨hj,P.energy,⟨P.size.1,P.le_energy⟩,P.small,P.bulk⟩

end Parameters
end Curvature.Registration.Prefix.Jets
