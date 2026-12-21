import Curvature.Initial.ForcedStrip.Forcing.Velocity.Basic

/-!
# Normal product rules up to either face

Lemma 49.16 (`st:initial-angular:r-forcing`), part 4. Keep spatial
differentiability together with the value of the directional
derivative when forming the products in the normal velocity.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing.Velocity
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)

variable (F : Phase) (g : Field) (w : Sphere) (x : Ambient)

def Scalar (f : Ambient → ℝ) (b : ℝ) : Prop :=
  DifferentiableWithinAt ℝ f (F.S w) x ∧ F.nScalar g w f x = b

def Vector (V : Ambient → Ambient) (B : Ambient) : Prop :=
  DifferentiableWithinAt ℝ V (F.S w) x ∧ F.vectorN g w V x = B

variable {F g w x} {τ : Types} {CL ε : ℝ} {k : Field}
    {f l : Ambient → ℝ} {c b : ℝ} {V Z : Ambient → Ambient} {Y B : Ambient}
    (H : Datum τ CL ε g k F) (hx : x ∈ F.S w)
local notation "S" => F.S w

include hx

theorem scalar (hf : Regular S f) : Scalar F g w x f (F.nScalar g w f x) :=
  ⟨hf.smooth.differentiableOn (by simp) _ hx,rfl⟩

theorem vector (hv : Regular S V) : Vector F g w x V (F.vectorN g w V x) :=
  ⟨hv.smooth.differentiableOn (by simp) _ hx,rfl⟩

theorem Vector.neg (hv : Vector F g w x V Y) : Vector F g w x (fun y => -V y) (-Y) := by
  refine ⟨hv.1.neg,?_⟩
  rw [← hv.2,Phase.vectorN,Phase.vectorN,Phase.vectorD,Phase.vectorD,
    fderivWithin_fun_neg (F.unique w x hx),neg_apply,map_neg,neg_add]

theorem Vector.add (hv : Vector F g w x V Y) (hz : Vector F g w x Z B) :
    Vector F g w x (fun y => V y + Z y) (Y + B) := by
  refine ⟨hv.1.add hz.1,?_⟩
  rw [← hv.2,← hz.2]
  simp only [Phase.vectorN,Phase.vectorD,fderivWithin_fun_add (F.unique w x hx) hv.1 hz.1,
    add_apply,map_add]
  abel

theorem Vector.sub (hv : Vector F g w x V Y) (hz : Vector F g w x Z B) :
    Vector F g w x (fun y => V y - Z y) (Y - B) := by
  simpa only [sub_eq_add_neg] using hv.add hx (hz.neg hx)

theorem Vector.congr (hv : Vector F g w x V Y) (he : EqOn Z V S) :
    F.vectorN g w Z x = Y := by
  rw [← hv.2,Phase.vectorN,Phase.vectorN,Phase.vectorD,Phase.vectorD,
    fderivWithin_congr he (he hx),he hx]

include H

theorem Scalar.mul (hf : Scalar F g w x f c) (hl : Scalar F g w x l b) :
    Scalar F g w x (fun y => f y * l y) (c * l x + f x * b) := by
  refine ⟨hf.1.mul hl.1,?_⟩
  rw [← hf.2,← hl.2]
  simp only [F.nScalar_eq H.ambient.data.positive,
    fderivWithin_fun_mul (F.unique w x hx) hf.1 hl.1,add_apply,smul_apply,smul_eq_mul]
  ring

theorem Scalar.smul (hf : Scalar F g w x f c) (hv : Vector F g w x V Y) :
    Vector F g w x (fun y => f y • V y) (c • V x + f x • Y) := by
  refine ⟨hf.1.smul hv.1,?_⟩
  rw [← hf.2,← hv.2,F.nScalar_eq H.ambient.data.positive]
  simp only [Phase.vectorN,Phase.vectorD,fderivWithin_fun_smul (F.unique w x hx) hf.1 hv.1,
    add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,map_smul,smul_add]
  abel

theorem inverse : Scalar F g w x (fun z => (F.a g w z)⁻¹) (-((F.a g w x)⁻¹)^2 * F.q g w x) := by
  have ha := H.inverse.a_pos H.ambient.data.positive w hx
  have hd := (((H.inverse.joint_a H.ambient).restrict w).smooth.differentiableOn
    (by simp) _ hx).hasFDerivWithinAt
  have he := (hasDerivAt_inv ha.ne').comp_hasFDerivWithinAt x hd
  refine ⟨he.differentiableWithinAt,?_⟩
  rw [Phase.q,F.nScalar_eq H.ambient.data.positive,F.nScalar_eq H.ambient.data.positive]
  change fderivWithin ℝ (Inv.inv ∘ F.a g w) S x _ = _
  rw [he.fderivWithin (F.unique w x hx),smul_apply,smul_eq_mul,inv_pow]

end Curvature.Initial.ForcedStrip.Forcing.Velocity
