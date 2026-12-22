import Curvature.Optical.Bootstrap.Face
import Curvature.Optical.Bootstrap.Resolvent.Recovery.Slice
import Curvature.Optical.Bootstrap.Resolvent.Bulk.Operator
import Curvature.Optical.Massive.FaceTraces.Inputs.Smooth

/-!
# Recovering the real differentiated summand on the slab

For `st:fd112-2:resolvent`, use the Borel representative of the bulk
operator and the smooth classical gradient on the closed interval.
This gives a measurable equality set for the reverse direction of
Fubini after identifying the spatial classes on almost every slice.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.Resolvent

open Sharp (X Cutoff slab)
open Sharp.Frame (ListSpace)
open Sobolev (Gradient)
open Heat (Profiles)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open Massive.FaceTraces.Inputs (grad grad_smooth)
open Massive.EnergyProduct (restrict)
open Massive.Besov (Bulk Conclusion mem_admissible)
open Fourier.ProductL2 (slice)

attribute [local instance] InnerProductSpace.complexToReal
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 550000

variable {s K₀ h η : ℝ} {C : Cutoff} {p : Profiles} (A : SmallFace C p K₀ h η s) {r : ℕ}

theorem grad_rows (F : PlaneEvent → ListSpace r) (t : Time s) (x : X) :
    grad A.setting F (t,x) = rows (A.family.leaf t) (fun y => F (t,y)) x := rfl

private theorem slice_representative {V : Type*} [NormedAddCommGroup V]
    {u : PlaneEvent → V} (hu : MemLp u 2 (slab s)) :
    ∀ᵐ t : Time s ∂intervalMeasure s, ⇑(slice volume u t.val) =ᵐ[volume] fun x => u (t,x) := by
  have hm : MemLp (restrict s u) 2 ((intervalMeasure s).prod volume) :=
    hu.comp_measurePreserving (Planar.Bands.restrict_measure s)
  exact (mem_admissible hm).two rfl

private theorem real_gradient_eq {F : PlaneEvent → ListSpace r}
    (hF : ContDiffOn ℝ ∞ F (Planar.strip s)) {g : PlaneEvent → Gradient 2 (ListSpace r)}
    (hg : StronglyMeasurable g)
    (he : ∀ᵐ t : Time s ∂intervalMeasure s,
      (fun x => g (t,x)) =ᵐ[volume] rows (A.family.leaf t) (fun x => F (t,x))) :
    g =ᵐ[slab s] grad A.setting F := by
  have hm : StronglyMeasurable (restrict s g) :=
    hg.comp_measurable (Planar.Bands.restrict_measure s).measurable
  have hc : Continuous (restrict s (grad A.setting F)) :=
    (grad_smooth A.setting hF).continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun z => ⟨z.1.property,trivial⟩)
  apply restrict_ae_iff.mp
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm.measurable hc.measurable)).mpr ?_
  filter_upwards [he] with t ht
  exact ht.trans (.of_forall fun x => (grad_rows A F t x).symm)

variable {Z W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {B L : ℝ} {D : Massive.Block W} (S : Summand r Z D) (hd : D.Clifford)
    {M : ∀ t, Massive.Graph.Models D (A.family.slice t) B} {J : W →ₗᵢ[ℝ] Y}
    {R : Bulk s W →L[ℂ] Bulk s (Gradient 2 W)} (hR : Conclusion C A.family M L J R)
    {F : PlaneEvent → ListSpace r} {v : Slab s W}
    (hF : ContDiffOn ℝ ∞ F (Planar.strip s)) (hvalid : ∀ z ∈ Planar.strip s, F z ∈ S.valid)
    (hmem : MemLp F 2 (slab s))
    (he : ⇑v =ᵐ[slab s] fun z => S.jmath (S.contract (grad A.setting F z)) +
      Complex.I • S.iota (F z))

include hd hR hF hvalid hmem he

theorem recover : S.pi ∘ slabR R v =ᵐ[slab s] grad A.setting F := by
  refine real_gradient_eq A hF (S.pi.continuous.comp_stronglyMeasurable
    (Lp.stronglyMeasurable (slabR R v))) ?_
  filter_upwards [slice_representative hmem,slice_representative (Lp.memLp v),
    slice_representative (Lp.memLp (slabR R v)),slabR_slice hR v,
    Measure.ae_ae_eq_curry_of_prod (restrict_ae_iff.mpr he)]
    with t hf hv hg ht he'
  let f (x : X) := F (t,x)
  have hc : ContDiff ℝ ∞ f := contDiffOn_univ.mp
    (hF.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨t.property,hx⟩)
  have hm : MemLp f 2 volume := (Lp.memLp _).ae_eq hf
  have he'' : ⇑(slice volume v t.val) =ᵐ[volume] fun x =>
      S.jmath (S.contract (rows (A.family.leaf t) f x)) + Complex.I • S.iota (f x) :=
    hv.trans he'
  rw [ht] at hg
  exact (hg.symm.fun_comp S.pi).trans
    (recover_slice (M t) hd S hc (fun x => hvalid (t,x) ⟨t.property,trivial⟩) hm he'')

theorem recover_class :
    ⇑(S.pi.compLpL 2 _ (slabR R v)) =ᵐ[slab s] grad A.setting F :=
  (S.pi.coeFn_compLpL _).trans (recover A S hd hR hF hvalid hmem he)

end Curvature.Optical.Bootstrap.Resolvent
