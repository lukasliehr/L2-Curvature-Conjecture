import Curvature.Optical.ClosedData.Coordinates
import Curvature.Optical.SectionCurl

/-!
# Transported coordinates on an optical face

For `st:fm113-1:transported-connection` a relatively open parameter
patch suffices. Section coordinates are immersed and have constant
optical value. The space component of the time vector is prescribed
in smooth charts, including the two ends of the time interval.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical

open Sharp (X)
open ClosedData

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ}

local notation "S" => 𝓘(ℝ,E)

structure Transported (d : ClosedData a c E M) (W : Set (ℝ × X)) (x : ℝ × X → M)
    (u : ℝ) : Prop where
  isOpen : IsOpen W
  continuous : ContinuousOn x (cylinder a c X ∩ W)
  image : ∀ z ∈ cylinder a c X ∩ W, (z.1,x z) ∈ d.Ω
  level : ∀ z ∈ cylinder a c X ∩ W, d.U (z.1,x z) = u
  smooth : ∀ ρ ∈ maximalAtlas S ∞ M, ∀ z ∈ cylinder a c X ∩ W, x z ∈ ρ.source →
    Coarea.ExtendsAt ∞ (cylinder a c X) z (ρ ∘ x)
  immersion : ∀ z ∈ cylinder a c X ∩ W,
    Function.Injective (mfderiv 𝓘(ℝ,X) S (fun y => x (z.1,y)) z.2)
  velocity : ∀ ρ ∈ maximalAtlas S ∞ M, ∀ z ∈ cylinder a c X ∩ W, x z ∈ ρ.source →
    fderivWithin ℝ (ρ ∘ x) (cylinder a c X) z (1,0) =
      d.ambient.n (z.1,x z) • mfderiv S S ρ (x z) (d.V (z.1,x z)).2

namespace Transported

variable {d : ClosedData a c E M} {W : Set (ℝ × X)} {x : ℝ × X → M}
    {u : ℝ} (P : Transported d W x u) {z : ℝ × X}

def domain (_P : Transported d W x u) := cylinder a c X ∩ W

def Φ (_P : Transported d W x u) (z : ℝ × X) : ℝ × M := (z.1,x z)

def ΦIn (ρ : OpenPartialHomeomorph M E) (z : ℝ × X) := coords ρ (P.Φ z)

def n (z : ℝ × X) := d.ambient.n (P.Φ z)

def Z (_P : Transported d W x u) (z : ℝ × X) : X →L[ℝ] TangentSpace S (x z) :=
  mfderiv 𝓘(ℝ,X) S (fun y => x (z.1,y)) z.2

def γ (z : ℝ × X) : Chart.Form X :=
  pullForm (P.Z z) (d.ambient.h z.1 (x z))

theorem γ_apply (z : ℝ × X) (v w : X) :
    P.γ z v w = d.ambient.h z.1 (x z) (P.Z z v) (P.Z z w) := rfl

theorem mem (hz : z ∈ P.domain) : P.Φ z ∈ d.domain := ⟨ClosedData.mem hz.1.1,P.image z hz⟩

theorem n_pos (hz : z ∈ P.domain) : 0 < P.n z := d.positive _ hz.1.1 (x z)

theorem γ_symm (hz : z ∈ P.domain) (v w : X) : P.γ z v w = P.γ z w v :=
  (d.riemannian _ hz.1.1).symm _ (P.Z z v) (P.Z z w)

theorem γ_pos (hz : z ∈ P.domain) (v : X) (hv : v ≠ 0) : 0 < P.γ z v v := by
  apply (d.riemannian _ hz.1.1).positive (x z) (P.Z z v)
  intro h
  exact hv (P.immersion z hz (h.trans (map_zero (P.Z z)).symm))

theorem γ_invertible (hz : z ∈ P.domain) : (P.γ z).IsInvertible := by
  apply Chart.Form.invertible_of_injective
  intro v w he
  by_contra hn
  have hp := P.γ_pos hz (v-w) (sub_ne_zero.mpr hn)
  rw [map_sub (P.γ z),he,sub_self,zero_apply] at hp
  exact lt_irrefl _ hp

end Transported
end Curvature.Optical
