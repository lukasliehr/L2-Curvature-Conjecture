import Curvature.Optical.Bootstrap.Resolvent.Summands.Gradient
import Curvature.Optical.Massive.Besov.Models
import Curvature.Optical.Massive.Graph.Uniqueness

/-!
# Recovering the smooth gradient from a single shifted datum

For `st:fd112-2:resolvent`, only the input and the classical shifted
expression are assumed in L². First apply uniqueness on the maximal
distributional domain. The resulting order-one representative then
identifies the area graph gradient with the classical derivative.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.Resolvent

open Sharp (X)
open Sharp.Frame (ListSpace)
open Sobolev (L2Class Hs)
open Sobolev.VectorDistribution (L1Loc)
open Massive (Small localClass localClass_ae)
open Massive.Graph (Models read read_ae unread_ae zero zero_injection)
open Massive.Besov (areaR)

attribute [local instance] InnerProductSpace.complexToReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] {D : Massive.Block W} {C₀ h η B : ℝ}
    {P : Small C₀ h η} (M : Models D P B) (hd : D.Clifford)
    {v : L2Class 2 W}

include hd in
theorem recover_value {f : X → W} (hf : ContDiff ℝ ∞ f) (hm : MemLp f 2 volume)
    (he : ⇑v =ᵐ[volume] fun x => D.expr P.toPlane f x + Complex.I • f x) :
    ⇑(Hs.physical zero_le_one (M.plus.area.symm ((read P).symm v))) =ᵐ[volume] f := by
  let w := (read P).symm v
  let u := hm.toLp f
  let z := L1Loc.ofFunction ℂ ((Lp.memLp u).locallyIntegrable (by norm_num))
  have hz : z = L1Loc.ofFunction ℂ hf.continuous.locallyIntegrable :=
    L1Loc.ext ((L1Loc.repr_ofFunction ℂ _).trans
      (hm.coeFn_toLp.trans (L1Loc.repr_ofFunction ℂ _).symm))
  have hi : u = Hs.physical zero_le_one (M.plus.e.symm (zero P w)) := by
    refine M.unique_L2 hd M.plus (.inl rfl) (zero P w) u ?_
    change D.weakExpr P.toPlane z + Complex.I • L1Loc.injection z = _
    rw [hz,D.weakExpr_smooth P.toPlane hf,zero_injection,← map_smul,← map_add]
    apply congrArg L1Loc.injection
    apply L1Loc.ext
    have hw : (localClass P.leaf w).repr =ᵐ[volume] v :=
      (localClass_ae P.leaf w).trans (P.plane.ae_iff.mp (unread_ae P v))
    refine (L1Loc.repr_add _ _).trans ?_
    exact ((L1Loc.repr_ofFunction ℂ _).add ((L1Loc.repr_smul _ _).trans
      ((L1Loc.repr_ofFunction ℂ _).const_smul _))).trans (hw.trans he).symm
  exact (EventuallyEq.of_eq (congrArg (fun q : L2Class 2 W => ⇑q) hi.symm)).trans hm.coeFn_toLp

include hd in
theorem recover_gradient {f : X → W} (hf : ContDiff ℝ ∞ f) (hm : MemLp f 2 volume)
    (he : ⇑v =ᵐ[volume] fun x => D.expr P.toPlane f x + Complex.I • f x) :
    ⇑(areaR M v) =ᵐ[volume] D.grad P.toPlane f := by
  let z := M.plus.area.symm ((read P).symm v)
  have hg := M.gradient.assemble_smooth z hf (recover_value M hd hf hm he)
  exact (read_ae P (M.gradient.assemble z)).trans (P.plane.ae_iff.mp hg)

variable {r : ℕ} {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (S : Summand r Z D)

include hd in
theorem recover_slice {f : X → ListSpace r} (hf : ContDiff ℝ ∞ f) (hv : ∀ x, f x ∈ S.valid)
    (hm : MemLp f 2 volume)
    (he : ⇑v =ᵐ[volume] fun x => S.jmath (S.contract (rows P.leaf f x)) +
      Complex.I • S.iota (f x)) :
    S.pi ∘ areaR M v =ᵐ[volume] rows P.leaf f := by
  have he' : ⇑v =ᵐ[volume] fun x =>
      D.expr P.toPlane (S.iota ∘ f) x + Complex.I • (S.iota ∘ f) x :=
    he.trans (.of_forall fun x => congrArg (· + Complex.I • S.iota (f x))
      (S.expr P.leaf hf hv x).symm)
  exact ((recover_gradient M hd (S.iota.contDiff.comp hf) (S.iota.comp_memLp' hm) he').fun_comp
    S.pi).trans (.of_forall (S.pi_grad P.leaf hf hv))

end Curvature.Optical.Bootstrap.Resolvent
