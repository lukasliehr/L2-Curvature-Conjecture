import Curvature.Heat.Plane.ScalarDomain.Chart
import Curvature.Heat.Setting.Conjugation.Sections

/-!
# Scalar conjugation on the closed energy graph

Part 2 of `st:heat-a:scalar-domain`. Use the real structure of the
actual scalar connection. In the fixed chart its action on the
graph is ordinary complex conjugation on every component.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace ComplexConjugate
noncomputable section

namespace Curvature.Heat.PlaneScalar

open Plane (Comparable X Rows)
open Sobolev (L2Class Gradient)

attribute [local instance] InnerProductSpace.complexToReal
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

variable {c : ℝ} (P : Comparable c)

/-- This is the conjugation defining the real subspace of the heat form. -/
def reflection : Conjugation (V₀ P) := (scalar.reflectionData P).conjugation

theorem reflection_form : reflection P = (scalar.realForm P).form := rfl

theorem reflect_identify (z : ℂ) :
    (Plane.Fibre.reflection ℝ).J (identify z) = identify (conj z) :=
  Plane.Fibre.reflection_pair ℝ z.re z.im

theorem encode_conj (x : X) (z : ℂ) :
    scalar.conjugation.J (encode x z) = encode x (conj z) :=
  (scalar.encode_reflect (sectionOf (fun _ => z)) x).trans
    (congrArg (scalar.iso x) (reflect_identify z))

theorem encodeD_conj (x : X) (v : Gradient 2 ℂ) :
    scalar.formConjugation.J (encodeD P x v) =
      encodeD P x (WithLp.toLp 2 fun i => conj (v i)) := by
  let z : scalar.Form := fun _ i => identify (v i)
  refine (scalar.encode_reflectForm P z x).trans ?_
  exact congrArg ((scalar.formCoords P).iso x) (funext fun i => reflect_identify (v i))

theorem value_conj (u : V₀ P) :
    ⇑(value P ((reflection P).J u)) =ᵐ[volume] fun x => conj (value P u x) := by
  have he : ⇑((scalar.testGraph P).iota ((reflection P).J u)) =ᵐ[P.μ]
      fun x => scalar.conjugation.J ((scalar.testGraph P).iota u x) :=
    scalar.conjugation.onLp_ae _
  filter_upwards [value_ae P ((reflection P).J u),P.ae_iff.mp he,value_ae P u] with x hx hy hz
  exact (encode x).injective (hx.symm.trans (hy.trans
    ((congrArg scalar.conjugation.J hz).trans (encode_conj _ _))))

theorem differential_conj (u : V₀ P) :
    ∀ᵐ x ∂volume, ∀ i, differential P ((reflection P).J u) x i = conj (differential P u x i) := by
  have he : ⇑((scalar.testGraph P).gradient ((reflection P).J u)) =ᵐ[P.μ]
      fun x => scalar.formConjugation.J ((scalar.testGraph P).gradient u x) :=
    scalar.formConjugation.onLp_ae _
  filter_upwards [differential_ae P ((reflection P).J u),P.ae_iff.mp he,differential_ae P u]
    with x hx hy hz i
  have hh := hx.symm.trans (hy.trans ((congrArg scalar.formConjugation.J hz).trans
    (encodeD_conj P x _)))
  exact (encode x).injective (congrFun ((P.orthogonal x scalar.ModelC).injective hh) i)

theorem q₀_conj (u v : V₀ P) :
    q₀ P ((reflection P).J u) ((reflection P).J v) = conj (q₀ P u v) :=
  (scalar.covectorConj P).inner ((scalar.testGraph P).gradient v) ((scalar.testGraph P).gradient u)

theorem value_real (u : V₀ P) :
    ⇑(value P ((reflection P).realPart u)) =ᵐ[volume] fun x => ((value P u x).re : ℂ) := by
  let v := (reflection P).J u
  have he : value P ((reflection P).realPart u) = (1/2:ℝ) • (value P u + value P v) := by
    change (value P).restrictScalars ℝ ((1/2:ℝ) • (u + v)) = _
    rw [map_smul,map_add]
    rfl
  rw [he]
  filter_upwards [Lp.coeFn_smul (1/2:ℝ) (value P u + value P v),
    Lp.coeFn_add (value P u) (value P v),value_conj P u] with x hx hy hz
  rw [hx,Pi.smul_apply,hy,Pi.add_apply,show value P v x = _ from hz]
  apply Complex.ext <;> simp [Complex.real_smul]
  ring

theorem fixed_iff_real (u : V₀ P) :
    u ∈ (reflection P).fixed ↔ ∀ᵐ x ∂volume, (value P u x).im = 0 := by
  rw [Conjugation.mem_fixed,← (value_injective P).eq_iff]
  constructor
  · intro h
    have hh := value_conj P u
    rw [h] at hh
    exact hh.mono fun _ hx => Complex.conj_eq_iff_im.mp hx.symm
  · intro h
    exact Lp.ext ((value_conj P u).trans (h.mono fun _ hx => Complex.conj_eq_iff_im.mpr hx))

end Curvature.Heat.PlaneScalar
