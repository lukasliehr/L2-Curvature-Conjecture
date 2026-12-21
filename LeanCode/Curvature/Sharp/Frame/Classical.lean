import Curvature.Sharp.Frame.Field

/-!
# Smooth fields of finite geometric energy

All spatial derivative slots are those of the Levi-Civita
tensor derivative. The field itself requires no support cutoff.
-/

open Filter MeasureTheory Set Module Bundle Manifold
open scoped ENNReal ContDiff Topology InnerProductSpace Real Bundle Manifold
noncomputable section

namespace Curvature.Sharp.Frame
open Sobolev (L2Class axis)
open Heat.Plane (Comparable)

attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 750000
namespace Leaf
variable {K : ℝ} (L : Leaf K)
variable {r : ℕ}
open Sobolev (Complexified)
open Sobolev.Complexified (embed ofPair)

variable {p q : ℕ}

theorem finite_gradient {F : X → Tensor X p q} (hf : Regular F)
    (hw : L.size (spatialGradient L.P F) < ⊤) :
    MemLp (L.gradLength (L.list F)) 2 L.P.μ := by
  let B := L.bundle (p+q)
  let W := spatialGradient L.P F
  have hb : B.FormBorel (L.formRows W) := by
    rw [show W = spatialGradient L.P F from rfl,L.formRows_cov hf]
    intro i
    exact B.borel_of_smooth (B.smooth_cov isOpen_univ
      ((L.pure_smooth _).mpr ((L.smooth_iff _).mp hf)) i)
  have he : (fun x => ‖(B.formCoords L.P).encode (L.formRows W) x‖) = L.gradLength (L.list F) :=
    funext fun x => (B.form_encode_norm L.P _ x).trans
      ((L.formRows_norm W x).trans (L.gradLength_eq hf x).symm)
  refine ⟨?_,?_⟩
  · rw [← he]
    exact ((B.form_measurable_iff L.P _).mpr hb).norm.aestronglyMeasurable
  · rw [show L.gradLength (L.list F) =
        (fun x => Tensor.metricNorm (L.flat x) (spatialGradient L.P F x)) from
          funext (L.gradLength_eq hf)]
    exact hw

theorem smooth_tensor {F : X → Tensor X p q} (hf : Regular F)
    (hn : L.size F < ⊤) (hw : L.size (spatialGradient L.P F) < ⊤) :
    ∃ v : L.Space (p+q), ⇑(L.include₁ (p+q) v) =ᵐ[L.P.μ] L.list F ∧
      (∀ᵐ x ∂L.P.μ, (L.bundle (p+q)).covectorRep L.P (L.gradient₁ (p+q) v).val x =
        L.formRows (spatialGradient L.P F) x) ∧
      ‖v‖ ^ 2 = (L.size F).toReal ^ 2 + (L.size (spatialGradient L.P F)).toReal ^ 2 := by
  have hs := (L.smooth_iff _).mp hf
  have hu : MemLp (L.list F) 2 L.P.μ :=
    ⟨hs.continuous.aestronglyMeasurable,(L.size_list F).symm.trans_lt hn⟩
  have hm := L.finite_gradient hf hw
  refine (L.smooth_graph hs hu hm).elim fun v hv => ⟨v,hv.1,?_,?_⟩
  · let C := (L.bundle (p+q)).formCoords L.P
    rw [L.formRows_cov hf]
    exact (C.classOf_eq_iff (C.mem_representative _) (L.derivative_mem hs hm)).mp
      ((C.classOf_representative _).trans hv.2.1)
  · have he : L.gradLength (L.list F) =
        (fun x => Tensor.metricNorm (L.flat x) (spatialGradient L.P F x)) :=
      funext (L.gradLength_eq hf)
    rw [hv.2.2,testNorm,L.size_list F,he,Real.sq_sqrt (by positivity)]
    rfl

end Leaf
end Curvature.Sharp.Frame
