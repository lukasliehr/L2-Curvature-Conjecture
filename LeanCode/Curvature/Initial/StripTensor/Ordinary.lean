import Curvature.Initial.StripTensor.Basic
import Curvature.Initial.ForcedStrip.Cap.Regular

/-!
# Smooth rotated components and their ordinary derivatives

A component of a rotated tensor is a fixed linear functional
of the original array. Restrict its pullback by the linear
change of axes to the region of the incoming graph. Unique
differentiability on that closed region includes both caps.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.StripTensor
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Continuity (times box region)
open Local (rotate)
open ForcedStrip (Phase Regular AmbientTensor entries)
open RicciCoordinates (Mat form field)
open FirstOrder.Tensor (TField Smooth entry gamma ordinary)
open Curvature.Tensor (Entries covar)
open Sobolev (axis)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

open FirstOrder.Tensor (Word Slot)
variable {r t : ℕ}

def extract (Q : Mat 3) (I : Word r) (J : Word t) : AmbientTensor r t →L[ℝ] ℝ :=
  ∑ K : Word r, ∑ L : Word t,
    ((∏ i, Qᵀ (I i) (K i)) * ∏ j, Q (L j) (J j)) • EuclideanSpace.proj (𝕜 := ℝ) (K,L)

theorem extract_apply (Q : Mat 3) (I : Word r) (J : Word t) (A : AmbientTensor r t) :
    extract Q I J A = Tensor.act Qᵀ Q (entries A) I J := by
  simp only [extract,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,
    Tensor.act_apply,entries,Matrix.of_apply]
  rfl

theorem entry_eq (Q : Mat 3) (T : Ambient → AmbientTensor r t) (i : Slot 1 r t) :
    entry (rotateField Q T) i = (extract Q i.2.1 i.2.2) ∘ (T ∘ euclideanOperator Q) := by
  funext x
  rw [Function.comp_apply,Function.comp_apply,extract_apply]
  rfl

theorem maps {F : Phase} {w : Sphere} {f : Label → ℝ} (he : EqOn (F.f w) f (box 2)) :
    MapsTo (euclideanOperator (F.Q w)) (region 2 f) (F.S w) := by
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨z,hz,by rw [Phase.X,Φ,Φ,he hz]⟩

variable {C ε d : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate (F.Q w) g) (rotate (F.Q w) k) S}
    {T : Ambient → AmbientTensor r t}
    (H : TrialPrefix C ε g k (F.Q w) u 2 d)
    (he : EqOn (F.f w) u.solution.f (box 2)) (hT : Regular (F.S w) T)
local notation "Q" => F.Q w
local notation "U" => euclideanOperator (F.Q w)
local notation "f'" => u.solution.f
local notation "g'" => rotate (F.Q w) g


theorem smooth (_H : TrialPrefix C ε g k (F.Q w) u 2 d)
    (he : EqOn (F.f w) u.solution.f (box 2)) (hT : Regular (F.S w) T) :
    Smooth 2 f' (rotateField Q T) := by
  intro i x hx
  obtain ⟨O,V,ho,hxO,hv,hvT⟩ := hT _ (maps he hx)
  let L := extract Q i.2.1 i.2.2
  rw [entry_eq]
  refine ⟨L ∘ (V ∘ U),L.contDiff.contDiffAt.comp x
    ((hv.contDiffAt (ho.mem_nhds hxO)).comp x (U).contDiff.contDiffAt),?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((U).continuous.continuousAt (ho.mem_nhds hxO))] with y hy hy'
  exact congrArg L (hvT ⟨hy',maps he hy⟩).symm

include H he hT

theorem ordinary_eq {x : Ambient} (hx : x ∈ region 2 f') (v : Ambient) :
    ordinary 2 f' (rotateField Q T) x v 0 =
      Tensor.act Qᵀ Q (entries (fderivWithin ℝ T (F.S w) (U x) (U v))) := by
  have ht := (hT.smooth.differentiableOn (by simp) _ (maps he hx)).hasFDerivWithinAt
  have h := ht.comp x (U).hasFDerivAt.hasFDerivWithinAt (maps he)
  ext I J
  have hl := (extract Q I J).hasFDerivAt.comp_hasFDerivWithinAt x h
  rw [ordinary,Matrix.of_apply,entry_eq,← extract_apply]
  exact DFunLike.congr_fun (hl.fderivWithin (FirstOrder.Tensor.unique H.measures x hx)) v

end Curvature.Initial.StripTensor
