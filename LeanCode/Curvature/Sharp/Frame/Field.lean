import Curvature.Sharp.Frame.Contraction
import Curvature.Sharp.Frame.Measurable
import Curvature.Sharp.Frame.Smooth

/-!
# Weak and classical finite-energy mixed tensors

Represent both fields by their Borel tensor entries. The
geometric adjoint test then identifies their pair in the real
closed graph and gives the exact squared norm.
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

def size (F : X → Tensor X p q) :=
  eLpNorm (fun x => Tensor.metricNorm (L.flat x) (F x)) 2 L.P.μ

theorem size_list (F : X → Tensor X p q) : L.size F = eLpNorm (L.list F) 2 L.P.μ :=
  (congrArg (fun f : X → ℝ => eLpNorm f 2 L.P.μ)
    (show (fun x => Tensor.metricNorm (L.flat x) (F x)) = (fun x => ‖L.list F x‖) from
      funext fun x => L.length_eq x (F x))).trans (eLpNorm_norm _)

theorem formRows_norm (W : X → Tensor X p (q+1)) (x : X) :
    ‖L.P.orthogonal x ((L.bundle (p+q)).Fibre x) (L.formRows W x)‖ =
      Tensor.metricNorm (L.flat x) (W x) := by
  rw [Tensor.metricNorm,← L.formRows_pair x W W,← L.P.orthogonal_length,
    Real.sqrt_sq (norm_nonneg _)]

private theorem pure_borel {f : X → ListSpace r} (hf : Measurable f) :
    (L.bundle r).Borel (L.pureSection f) := by
  let e := Trivial.homeomorphProd X (ListSpace r)
  letI : MeasurableSpace (TotalSpace (ListSpace r) (Fibres r)) := borel _
  letI : BorelSpace (TotalSpace (ListSpace r) (Fibres r)) := ⟨rfl⟩
  have hh (g : X → ListSpace r) (hg : Measurable g) :
      Hilbert.Sections.MeasurableSection (ListSpace r) (V := Fibres r) g :=
    e.symm.continuous.measurable.comp (measurable_id.prodMk hg)
  rw [pureSection,Heat.Plane.BundleData.Borel,Heat.Plane.BundleData.re_complex,
    Heat.Plane.BundleData.im_complex]
  exact ⟨hh f hf,hh 0 measurable_const⟩

theorem covector_tensor {W : X → Tensor X p (q+1)} (hw : Borel W) (hn : L.size W < ⊤) :
    ∃ w : L.Covectors (p+q),
      (∀ᵐ x ∂L.P.μ, (L.bundle (p+q)).covectorRep L.P w.val x = L.formRows W x) ∧
      ‖w‖ = (L.size W).toReal := by
  let B := L.bundle (p+q)
  let C := B.formCoords L.P
  have hb : B.FormBorel (L.formRows W) := by
    intro i
    apply L.pure_borel (f := L.list (slot W i))
    apply (L.borel_iff _).mp
    intro I J
    simp only [Spatial.slot_entry]
    exact hw _ _
  have hm := (B.form_measurable_iff L.P _).mpr hb
  have hC : C.Mem 2 L.P.μ (L.formRows W) := by
    refine ⟨hm,hm.aestronglyMeasurable,?_⟩
    rw [← eLpNorm_norm]
    have he (x) : ‖C.encode (L.formRows W) x‖ = Tensor.metricNorm (L.flat x) (W x) :=
      (B.form_encode_norm L.P _ x).trans (L.formRows_norm W x)
    simp only [he]
    exact hn
  have hf : C.classOf hC ∈ (B.covectorConj L.P).fixed := by
    apply (B.fixed_form_class L.P hC).mpr
    exact .of_forall fun x i => Heat.Plane.Fibre.imag_ofPair (L.list (slot W i) x) 0
  refine ⟨⟨_,hf⟩,(C.classOf_eq_iff (C.mem_representative _) hC).mp (C.classOf_representative _),?_⟩
  refine (B.covector_norm L.P hC).trans ?_
  exact congrArg (fun f : X → ℝ => (eLpNorm f 2 L.P.μ).toReal) (funext (L.formRows_norm W))

set_option maxHeartbeats 1650000 in
theorem tensor_domain {F : X → Tensor X p q} {W : X → Tensor X p (q+1)}
    (hf : Borel F) (hn : L.size F < ⊤) (hw : Borel W) (hm : L.size W < ⊤)
    (h : ∀ Z : X → Tensor X p (q+1), Regular Z → HasCompactSupport Z →
      (∫ x, Tensor.metricPair (L.flat x) p (q+1) (W x) (Z x) ∂L.P.μ) =
      ∫ x, Tensor.metricPair (L.flat x) p q (F x) (adjoint L.P Z x) ∂L.P.μ) :
    ∃ v : L.Space (p+q), ⇑(L.include₁ (p+q) v) =ᵐ[L.P.μ] L.list F ∧
      (∀ᵐ x ∂L.P.μ, (L.bundle (p+q)).covectorRep L.P (L.gradient₁ (p+q) v).val x =
        L.formRows W x) ∧ ‖v‖ ^ 2 = (L.size F).toReal ^ 2 + (L.size W).toReal ^ 2 := by
  refine (L.covector_tensor (W := W) hw hm).elim fun w H => ?_
  have he := H.1
  have hw' := H.2
  rw [L.size_list] at hn
  have hu : MemLp (L.list F) 2 L.P.μ := ⟨((L.borel_iff F).mp hf).aestronglyMeasurable,hn⟩
  have ht : L.Weak (hu.toLp (L.list F)) w := by
    apply L.tensor_weak p q
    intro Z hZ hk
    refine Eq.trans ?_ ((h Z hZ hk).trans ?_)
    · apply integral_congr_ae
      filter_upwards [he] with x hx
      rw [hx,L.formRows_pair]
    · apply integral_congr_ae
      filter_upwards [hu.coeFn_toLp] with x hx
      rw [hx,L.pairing,real_inner_comm]
      rfl
  refine (L.weak_domain ht).elim fun v hv => ?_
  refine ⟨v,by rw [hv.1]; exact hu.coeFn_toLp,by rw [hv.2.1]; exact he,?_⟩
  rw [hv.2.2,Lp.norm_toLp,hw',L.size_list F]

end Leaf
end Curvature.Sharp.Frame
