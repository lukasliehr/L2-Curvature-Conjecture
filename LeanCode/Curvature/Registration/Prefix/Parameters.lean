import Curvature.Registration.Prefix.Parameters.Scales
import Curvature.Registration.Family.Energy

/-!
# Uniform choices for the physical prefix

Definition `st:fd195-2:parameters`. For each physical prefix the
registration theorem supplies a family on every permitted interval.
The estimates apply to *every* such family. The construction simply
forgets the additional weak tests when using the signed input in
registration, so its assignment on the entire domain is unchanged.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Prefix.Parameters

open Extension.Classical (Choices Setup)
universe u v w z a b
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ Tlow : ℝ} {m : ℕ}
    (W : Family.Witness.{u,v,w,z,a,b} s cStar Cext M)
    (A : NormalizedInput.{a,b} s cStar Cext M η) (B : Terminal.Bounds.{a,b,z,z,v,w} A)

/-- Use the explicit energy constants when numerical values are wanted.
The more general constructor `ofEnergy` keeps arbitrary valid choices. -/
def ofWitness (ηf : ℝ) (hflux : ηf ∈ Ioc (0:ℝ) W.η₀)
    (hs : 2*M*ηf ≤ 1/2) (hb : 36 * Regional.bulkConstant (2*M) * ηf ≤ 1)
    (hηf : η ≤ ηf) (hηE : η ≤ Family.Energy.threshold W.F.C' M) (hc : η ≤ 1/W.F.C') :
    Parameters W A B :=
  ofEnergy W A B ηf hflux hs hb
    (Family.energyWitness W.F.Λ W.F.C' M W.F.one_le W.F.C'_ge A.comparison) hηf hηE hc

variable {W A B} (P : Parameters W A B) (hK : 0 ≤ K) (hv : 0 < v₀)

/-- The time bound and order are external numerical inputs. There is
no additional condition on the physical record. -/
abbrev Input (_hT : 0 < Tlow) (_hm : 1 ≤ m) :=
  PhysicalPrefix.{u,v,w,z} K v₀ Tlow η (P.r hK hv) m

variable (X : PhysicalPrefix.{u,v,w,z} K v₀ Tlow η (P.r hK hv) m)
    (l t : X.W.J) (hlt : l < t)

def Short := t.val - l.val ≤ P.c₁ * P.r hK hv

include hlt in
theorem length_bounds (hh : P.Short hK hv X l t) :
    t.val - l.val ≤ W.c * P.r hK hv ∧
      W.F.C * ((t.val - l.val) / P.r hK hv) ∈ Ioc (0:ℝ) (1/4) :=
  P.length hK hv ⟨sub_pos.mpr hlt,hh⟩

theorem window_scale : (X.intervalWindow l t hlt).r ≤ W.r₁ hK hv P.registered_size :=
  (X.intervalWindow_scale l t hlt).trans_le (P.r_registered hK hv)

theorem window_length (hh : P.Short hK hv X l t) :
    W.F.ℓ (X.intervalWindow l t hlt).d ∈ Ioc (0:ℝ) (1/4) := by
  rw [X.intervalWindow_length]
  exact (P.length_bounds hK hv X l t hlt hh).2

/-- All short-window families with the original scale and witnesses,
including families indexed by arbitrary countable types. -/
structure Registered (ι : Type*) where
  short : P.Short hK hv X l t
  family : Family.Registered (X.intervalWindow l t hlt) W.F A.toSignedReference ι

theorem family (hh : P.Short hK hv X l t) :
    ∃ Q : Set (X.W.Original t), Nonempty (P.Registered hK hv X l t hlt Q) := by
  have hw : (X.intervalWindow l t hlt).b.val - (X.intervalWindow l t hlt).a.val ≤
      W.c * (X.intervalWindow l t hlt).r := by
    rw [X.intervalWindow_scale]
    exact (P.length_bounds hK hv X l t hlt hh).1
  obtain ⟨Q,⟨I⟩⟩ := W.families hK hv P.registered_size (X.intervalWindow l t hlt)
    A.toSignedReference (P.window_scale hK hv X l t hlt) hw
  exact ⟨Q,⟨⟨hh,I⟩⟩⟩

namespace Registered

variable {P hK hv X l t hlt} {ι : Type*} (Z : P.Registered hK hv X l t hlt ι)

include Z in
theorem length : W.F.ℓ (X.intervalWindow l t hlt).d ∈ Ioc (0:ℝ) (1/4) :=
  P.window_length hK hv X l t hlt Z.short

theorem strip (i : ι) {κ : Type} [Fintype κ]
    (f : κ → (Z.family.I i).cap.R.M → ℝ) (hf : (Z.family.I i).Smooth f) :
    (Z.family.I i).EnergyBounds f P.ME :=
  P.energy.strip rfl rfl P.le_energy (Z.family.I i) f hf

end Registered
end Curvature.Registration.Prefix.Parameters
