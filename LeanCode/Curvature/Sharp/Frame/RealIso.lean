import Curvature.Sharp.Frame.Connection
import Curvature.Sharp.Frame.Pivot

/-!
# Real frame-coordinate pivot

The fixed real part of the heat bundle space is isometric to the
list L² space for the metric measure. The isometry uses the
original real sections, with no smoothness assumption on the
Borel frame used internally by the heat construction.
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
variable {K : ℝ} {M : ℝ≥0∞} (L : Leaf K M)
variable {r : ℕ}
open Sobolev (Complexified)
open Sobolev.Complexified (embed ofPair)

private theorem real_borel (f : X → ListSpace r) :
    Hilbert.Sections.MeasurableSection (ListSpace r) (V := Fibres r) f ↔ Measurable f := by
  let e := Trivial.homeomorphProd X (ListSpace r)
  letI : MeasurableSpace (TotalSpace (ListSpace r) (Fibres r)) := borel _
  letI : BorelSpace (TotalSpace (ListSpace r) (Fibres r)) := ⟨rfl⟩
  constructor
  · intro hm
    exact (continuous_snd.comp e.continuous).measurable.comp hm
  · intro hm
    exact e.symm.continuous.measurable.comp (measurable_id.prodMk hm)

def pureSection (f : X → ListSpace r) : (L.bundle r).Section := (L.bundle r).complex f 0

theorem pureSection_apply (f : X → ListSpace r) (x : X) :
    L.pureSection f x = embed (f x) := by
  change ofPair (f x) 0 = _
  simp [Complexified.ofPair]

theorem pure_mem (f : X → ListSpace r) :
    (L.bundle r).coords.Mem 2 L.P.μ (L.pureSection f) ↔ Measurable f ∧ MemLp f 2 L.P.μ := by
  rw [(L.bundle r).mem_iff]
  have he : (fun x => ‖L.pureSection f x‖) = fun x => ‖f x‖ :=
    funext fun x => (congrArg norm (L.pureSection_apply f x)).trans (embed.norm_map _)
  rw [he,pureSection,Heat.Plane.BundleData.Borel,Heat.Plane.BundleData.re_complex,
    Heat.Plane.BundleData.im_complex]
  change (Hilbert.Sections.MeasurableSection (ListSpace r) (V := Fibres r) f ∧
    Hilbert.Sections.MeasurableSection (ListSpace r) (V := Fibres r) 0) ∧ _ ↔ _
  rw [real_borel,real_borel,and_iff_left (show Measurable (0 : X → ListSpace r) from measurable_const)]
  exact ⟨fun h => ⟨h.1,h.1.aestronglyMeasurable,(eLpNorm_norm _).symm.trans_lt h.2.2⟩,
    fun h => ⟨h.1,h.2.norm⟩⟩

def complexClass (f : L.Pivot r) : (L.bundle r).H L.P :=
  (L.bundle r).coords.classOf ((L.pure_mem f).mpr
    ⟨(Lp.stronglyMeasurable f).measurable,Lp.memLp f⟩)

theorem complexClass_ae (f : L.Pivot r) :
    ⇑(L.complexClass f) =ᵐ[L.P.μ] fun x => (L.bundle r).iso x (embed (f x)) := by
  refine ((L.bundle r).coords.classOf_ae ((L.pure_mem f).mpr
    ⟨(Lp.stronglyMeasurable f).measurable,Lp.memLp f⟩)).trans ?_
  exact .of_forall fun x => congrArg ((L.bundle r).iso x) (L.pureSection_apply f x)

theorem complexClass_fixed (f : L.Pivot r) :
    L.complexClass f ∈ ((L.bundle r).sectionConj L.P).fixed := by
  apply ((L.bundle r).fixed_class L.P ((L.pure_mem f).mpr
    ⟨(Lp.stronglyMeasurable f).measurable,Lp.memLp f⟩)).mpr
  rw [pureSection,Heat.Plane.BundleData.im_complex]
  exact .of_forall fun _ => rfl

theorem complexClass_norm (f : L.Pivot r) : ‖L.complexClass f‖ = ‖f‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae ?_)
  filter_upwards [L.complexClass_ae f] with x hx
  rw [hx,LinearIsometryEquiv.norm_map,embed.norm_map]
  rfl

def intoReal (r : ℕ) : L.Pivot r →ₗᵢ[ℝ] (L.bundle r).realH L.P where
  toFun f := ⟨L.complexClass f,L.complexClass_fixed f⟩
  map_add' f g := by
    refine Subtype.ext (Lp.ext ?_)
    change ⇑(L.complexClass (f+g)) =ᵐ[L.P.μ] ⇑(L.complexClass f + L.complexClass g)
    filter_upwards [L.complexClass_ae (f+g),Lp.coeFn_add f g,L.complexClass_ae f,
      L.complexClass_ae g,Lp.coeFn_add (L.complexClass f) (L.complexClass g)] with x he hh hf hg ha
    rw [he,ha,Pi.add_apply,hh,Pi.add_apply,hf,hg]
    let a : (L.bundle r).V x := f x
    let b : (L.bundle r).V x := g x
    exact (congrArg ((L.bundle r).iso x) (map_add embed a b)).trans (map_add _ _ _)
  map_smul' t f := by
    refine Subtype.ext (Lp.ext ?_)
    change ⇑(L.complexClass (t • f)) =ᵐ[L.P.μ] ⇑(t • L.complexClass f)
    filter_upwards [L.complexClass_ae (t • f),Lp.coeFn_smul t f,L.complexClass_ae f,
      Lp.coeFn_smul t (L.complexClass f)] with x he hh hf ha
    rw [he,ha,Pi.smul_apply,hh,Pi.smul_apply,hf]
    let a : (L.bundle r).V x := f x
    refine (congrArg ((L.bundle r).iso x) (map_smul embed t a)).trans ?_
    rw [← Complex.coe_smul,← Complex.coe_smul,map_smul]
  norm_map' := L.complexClass_norm

theorem onto_real (r : ℕ) : Function.Surjective (L.intoReal r) := by
  intro u
  obtain ⟨s,hs,he⟩ := (L.bundle r).real_representative L.P (p := 2) u
  let f : X → ListSpace r := s
  have hm := ((L.pure_mem f).mp hs).2
  refine ⟨hm.toLp f,Subtype.ext ?_⟩
  refine Eq.trans ?_ he
  refine ((L.bundle r).coords.classOf_eq_iff ((L.pure_mem (hm.toLp f)).mpr
    ⟨(Lp.stronglyMeasurable _).measurable,Lp.memLp _⟩) hs).mpr ?_
  filter_upwards [hm.coeFn_toLp] with x hx
  exact congrArg (fun v => ofPair v 0) hx

def realIso (r : ℕ) : L.Pivot r ≃ₗᵢ[ℝ] (L.bundle r).realH L.P :=
  LinearIsometryEquiv.ofSurjective (L.intoReal r) (L.onto_real r)

end Leaf
end Curvature.Sharp.Frame
